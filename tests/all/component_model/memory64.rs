//! Tests for components whose core modules use 64-bit linear memories.
//!
//! The guest used by most tests here has a linear memory that is just over
//! 4GiB large and a `realloc` which only ever returns addresses above 4GiB.
//! That means that all pointers flowing through the canonical ABI in these
//! tests do not fit in 32 bits, and all data the host reads or writes lives
//! above 4GiB. Linear memory is sparse so this doesn't actually require 4GiB
//! of physical memory, only the address space.

#![cfg(all(not(miri), target_pointer_width = "64"))]

use std::pin::Pin;
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll};
use wasmtime::component::{
    Component, ComponentType, Lift, Linker, Lower, Source, StreamConsumer, StreamReader,
    StreamResult, Val, WasmList, WasmStr,
};
use wasmtime::{Config, Engine, Result, Store, StoreContextMut};

/// The lowest address `realloc` returns in the guest below.
const HEAP_BASE: u64 = 0x1_0001_0000;

/// The byte size of the guest's linear memory.
const MEMORY_SIZE: u64 = 65600 * 65536;

fn engine() -> Engine {
    let mut config = Config::new();
    config.wasm_memory64(true);
    config.wasm_multi_memory(true);
    config.wasm_component_model_memory64(true);
    config.wasm_component_model_fixed_length_lists(true);
    Engine::new(&config).unwrap()
}

/// Core modules shared by the components in this file.
///
/// * `$libc` - provides a 64-bit memory and a bump-allocating `realloc` which
///   starts above 4GiB.
/// * `$m` - a number of small functions that work with raw pointers and
///   lengths, which are lifted below at various component-level types.
const CORE: &str = r#"
    (core module $libc
        (memory (export "memory") i64 65600)
        (global $next (mut i64) (i64.const 0x1_0001_0000))
        (global $last_align (mut i64) (i64.const 0))
        (func (export "last-align") (result i64) (global.get $last_align))
        (func (export "realloc")
            (param $old i64) (param $old_size i64) (param $align i64) (param $new_size i64)
            (result i64)
            (local $ret i64)
            (local $mask i64)
            (global.set $last_align (local.get $align))
            (local.set $mask (i64.sub (local.get $align) (i64.const 1)))
            (local.set $ret
                (i64.and
                    (i64.add (global.get $next) (local.get $mask))
                    (i64.xor (local.get $mask) (i64.const -1))))
            (global.set $next (i64.add (local.get $ret) (local.get $new_size)))
            (if (i64.gt_u (global.get $next) (i64.mul (memory.size) (i64.const 65536)))
                (then unreachable))
            (if (i64.ne (local.get $old) (i64.const 0))
                (then
                    (memory.copy
                        (local.get $ret)
                        (local.get $old)
                        (select
                            (local.get $old_size)
                            (local.get $new_size)
                            (i64.lt_u (local.get $old_size) (local.get $new_size))))))
            (local.get $ret))
    )
    (core module $m
        (import "libc" "memory" (memory i64 65600))
        (import "libc" "realloc" (func $realloc (param i64 i64 i64 i64) (result i64)))
        (import "host" "echo-bytes" (func $host_echo_bytes (param i64 i64 i64)))
        (import "host" "echo-string" (func $host_echo_string (param i64 i64 i64)))
        (import "host" "echo-strings" (func $host_echo_strings (param i64 i64 i64)))
        (import "host" "echo-val" (func $host_echo_val (param i64 i64 i64)))
        (import "host" "concat" (func $host_concat (param i64 i64)))
        (import "host" "pair" (func $host_pair (param i64)))

        (global $last_post (mut i64) (i64.const 0))

        (func $assert_high (param i64)
            (if (i64.lt_u (local.get 0) (i64.const 0x1_0000_0000)) (then unreachable)))

        (func $alloc (param $align i64) (param $size i64) (result i64)
            (call $realloc (i64.const 0) (i64.const 0) (local.get $align) (local.get $size)))

        ;; Allocates a pointer/length pair in memory, returning its address.
        (func $pair (export "pair-raw") (param $ptr i64) (param $len i64) (result i64)
            (local $ret i64)
            (local.set $ret (call $alloc (i64.const 8) (i64.const 16)))
            (i64.store (local.get $ret) (local.get $ptr))
            (i64.store offset=8 (local.get $ret) (local.get $len))
            (local.get $ret))

        ;; Echoes a list or a string back to the caller, asserting that it was
        ;; passed above 4GiB.
        (func (export "echo-pair") (param $ptr i64) (param $len i64) (result i64)
            (call $assert_high (local.get $ptr))
            (call $pair (local.get $ptr) (local.get $len)))

        (func (export "ptr-of") (param $ptr i64) (param $len i64) (result i64)
            (local.get $ptr))
        (func (export "len-of") (param $ptr i64) (param $len i64) (result i64)
            (local.get $len))
        (func (export "identity") (param i64) (result i64)
            (local.get 0))

        (func (export "post-return") (param i64)
            (global.set $last_post (local.get 0)))
        (func (export "last-post-return") (result i64)
            (global.get $last_post))

        ;; Forwards a list or a string to a host import and returns what the
        ;; host returned.
        (func (export "call-echo-bytes") (param $ptr i64) (param $len i64) (result i64)
            (local $ret i64)
            (local.set $ret (call $alloc (i64.const 8) (i64.const 16)))
            (call $host_echo_bytes (local.get $ptr) (local.get $len) (local.get $ret))
            (call $assert_high (i64.load (local.get $ret)))
            (local.get $ret))
        (func (export "call-echo-string") (param $ptr i64) (param $len i64) (result i64)
            (local $ret i64)
            (local.set $ret (call $alloc (i64.const 8) (i64.const 16)))
            (call $host_echo_string (local.get $ptr) (local.get $len) (local.get $ret))
            (call $assert_high (i64.load (local.get $ret)))
            (local.get $ret))
        (func (export "call-echo-strings") (param $ptr i64) (param $len i64) (result i64)
            (local $ret i64)
            (local.set $ret (call $alloc (i64.const 8) (i64.const 16)))
            (call $host_echo_strings (local.get $ptr) (local.get $len) (local.get $ret))
            (call $assert_high (i64.load (local.get $ret)))
            (local.get $ret))
        (func (export "call-echo-val") (param $ptr i64) (param $len i64) (result i64)
            (local $ret i64)
            (local.set $ret (call $alloc (i64.const 8) (i64.const 16)))
            (call $host_echo_val (local.get $ptr) (local.get $len) (local.get $ret))
            (call $assert_high (i64.load (local.get $ret)))
            (local.get $ret))

        ;; Same as above, but with a caller-provided return pointer.
        (func (export "call-echo-bytes-raw")
            (param $ptr i64) (param $len i64) (param $ret i64)
            (call $host_echo_bytes (local.get $ptr) (local.get $len) (local.get $ret)))

        ;; The "concat" import takes too many flat parameters so both its
        ;; arguments and its results are passed through memory.
        (func (export "call-concat") (param $args i64) (result i64)
            (local $ret i64)
            (call $assert_high (local.get $args))
            (local.set $ret (call $alloc (i64.const 8) (i64.const 16)))
            (call $host_concat (local.get $args) (local.get $ret))
            (local.get $ret))
        (func (export "call-concat-raw") (param $args i64) (param $ret i64)
            (call $host_concat (local.get $args) (local.get $ret)))
        (func (export "call-pair-raw") (param $ret i64)
            (call $host_pair (local.get $ret)))

        ;; Builds the 64-bit memory representation of:
        ;;
        ;;  (record
        ;;      (field "a" u8)                  ;; offset 0
        ;;      (field "s" string)              ;; offset 8
        ;;      (field "b" u32)                 ;; offset 24
        ;;      (field "l" (list u16))          ;; offset 32
        ;;      (field "o" (option string)))    ;; offset 48, payload at 56
        ;;
        ;; from its flat representation. The size is 72 and the alignment is 8.
        (func (export "make-record")
            (param $a i32)
            (param $s_ptr i64) (param $s_len i64)
            (param $b i32)
            (param $l_ptr i64) (param $l_len i64)
            (param $o i32) (param $o_ptr i64) (param $o_len i64)
            (result i64)
            (local $ret i64)
            (local.set $ret (call $alloc (i64.const 8) (i64.const 72)))
            (i32.store8 (local.get $ret) (local.get $a))
            (i64.store offset=8 (local.get $ret) (local.get $s_ptr))
            (i64.store offset=16 (local.get $ret) (local.get $s_len))
            (i32.store offset=24 (local.get $ret) (local.get $b))
            (i64.store offset=32 (local.get $ret) (local.get $l_ptr))
            (i64.store offset=40 (local.get $ret) (local.get $l_len))
            (i32.store8 offset=48 (local.get $ret) (local.get $o))
            (i64.store offset=56 (local.get $ret) (local.get $o_ptr))
            (i64.store offset=64 (local.get $ret) (local.get $o_len))
            (local.get $ret))

        ;; Receives two of the records above through memory, as there are too
        ;; many flat parameters, and returns a pointer to the second one after
        ;; checking the fields of the first one.
        (func (export "second-record") (param $args i64) (result i64)
            (call $assert_high (local.get $args))
            ;; a == 7
            (if (i32.ne (i32.load8_u (local.get $args)) (i32.const 7))
                (then unreachable))
            ;; s.len == 5 and the pointer is above 4GiB
            (call $assert_high (i64.load offset=8 (local.get $args)))
            (if (i64.ne (i64.load offset=16 (local.get $args)) (i64.const 5))
                (then unreachable))
            ;; b == 0xdeadbeef
            (if (i32.ne (i32.load offset=24 (local.get $args)) (i32.const 0xdeadbeef))
                (then unreachable))
            ;; l.len == 3 and l[2] == 300
            (if (i64.ne (i64.load offset=40 (local.get $args)) (i64.const 3))
                (then unreachable))
            (if (i32.ne
                    (i32.load16_u offset=4 (i64.load offset=32 (local.get $args)))
                    (i32.const 300))
                (then unreachable))
            ;; o == some(_) with a 2-byte string
            (if (i32.ne (i32.load8_u offset=48 (local.get $args)) (i32.const 1))
                (then unreachable))
            (if (i64.ne (i64.load offset=64 (local.get $args)) (i64.const 2))
                (then unreachable))
            (i64.add (local.get $args) (i64.const 72)))

        ;; Checks the layout of `list<option<string>>` where each element is
        ;; 24 bytes large, returning the list as-is.
        (func (export "check-options") (param $ptr i64) (param $len i64) (result i64)
            (call $assert_high (local.get $ptr))
            (if (i64.ne (local.get $len) (i64.const 3)) (then unreachable))
            ;; [0] == some("a")
            (if (i32.ne (i32.load8_u (local.get $ptr)) (i32.const 1)) (then unreachable))
            (if (i64.ne (i64.load offset=16 (local.get $ptr)) (i64.const 1)) (then unreachable))
            (if (i32.ne (i32.load8_u (i64.load offset=8 (local.get $ptr))) (i32.const 97))
                (then unreachable))
            ;; [1] == none
            (if (i32.ne (i32.load8_u offset=24 (local.get $ptr)) (i32.const 0))
                (then unreachable))
            ;; [2] == some("xyz")
            (if (i32.ne (i32.load8_u offset=48 (local.get $ptr)) (i32.const 1))
                (then unreachable))
            (if (i64.ne (i64.load offset=64 (local.get $ptr)) (i64.const 3)) (then unreachable))
            (call $pair (local.get $ptr) (local.get $len)))
    )
"#;

/// The component used by most tests in this file.
fn component(engine: &Engine) -> Result<Component> {
    let lift = "(memory $memory) (realloc $realloc)";
    let wat = format!(
        r#"
(component
    (type $record' (record
        (field "a" u8)
        (field "s" string)
        (field "b" u32)
        (field "l" (list u16))
        (field "o" (option string))))
    (export $record "record" (type $record'))
    (type $strings9 (func
        (param "a1" string) (param "a2" string) (param "a3" string)
        (param "a4" string) (param "a5" string) (param "a6" string)
        (param "a7" string) (param "a8" string) (param "a9" string)
        (result string)))
    (import "host" (instance $host
        (export "echo-bytes" (func (param "a" (list u8)) (result (list u8))))
        (export "echo-string" (func (param "a" string) (result string)))
        (export "echo-strings" (func (param "a" (list string)) (result (list string))))
        (export "echo-val" (func (param "a" (list (option string))) (result (list (option string)))))
        (export "concat" (func (type $strings9)))
        (export "pair" (func (result (tuple u32 u32))))
    ))

    {CORE}

    (core instance $libc (instantiate $libc))
    (alias core export $libc "memory" (core memory $memory))
    (alias core export $libc "realloc" (core func $realloc))

    (core func $echo_bytes (canon lower (func $host "echo-bytes") {lift}))
    (core func $echo_string (canon lower (func $host "echo-string") {lift}))
    (core func $echo_strings (canon lower (func $host "echo-strings") {lift}))
    (core func $echo_val (canon lower (func $host "echo-val") {lift}))
    (core func $concat (canon lower (func $host "concat") {lift}))
    (core func $pair (canon lower (func $host "pair") {lift}))

    (core instance $i (instantiate $m
        (with "libc" (instance $libc))
        (with "host" (instance
            (export "echo-bytes" (func $echo_bytes))
            (export "echo-string" (func $echo_string))
            (export "echo-strings" (func $echo_strings))
            (export "echo-val" (func $echo_val))
            (export "concat" (func $concat))
            (export "pair" (func $pair))
        ))
    ))

    (func (export "last-align") (result u64)
        (canon lift (core func $libc "last-align")))

    ;; echo of various types, all a pointer/length pair
    (func (export "echo-bytes") (param "a" (list u8)) (result (list u8))
        (canon lift (core func $i "echo-pair") {lift}))
    (func (export "echo-u64s") (param "a" (list u64)) (result (list u64))
        (canon lift (core func $i "echo-pair") {lift}))
    (func (export "echo-strings") (param "a" (list string)) (result (list string))
        (canon lift (core func $i "echo-pair") {lift}))
    (func (export "echo-string") (param "a" string) (result string)
        (canon lift (core func $i "echo-pair") {lift}))
    (func (export "echo-string-utf16") (param "a" string) (result string)
        (canon lift (core func $i "echo-pair") {lift} string-encoding=utf16))
    (func (export "echo-string-latin1-utf16") (param "a" string) (result string)
        (canon lift (core func $i "echo-pair") {lift} string-encoding=latin1+utf16))
    (func (export "echo-bytes-post-return") (param "a" (list u8)) (result (list u8))
        (canon lift (core func $i "echo-pair") {lift} (post-return (core func $i "post-return"))))
    (func (export "last-post-return") (result u64)
        (canon lift (core func $i "last-post-return")))

    ;; raw views of what the host lowered
    (func (export "bytes-ptr") (param "a" (list u8)) (result u64)
        (canon lift (core func $i "ptr-of") {lift}))
    (func (export "string-len") (param "a" string) (result u64)
        (canon lift (core func $i "len-of") {lift}))
    (func (export "string-len-utf16") (param "a" string) (result u64)
        (canon lift (core func $i "len-of") {lift} string-encoding=utf16))
    (func (export "string-len-latin1-utf16") (param "a" string) (result u64)
        (canon lift (core func $i "len-of") {lift} string-encoding=latin1+utf16))

    ;; guest-controlled pointers and lengths
    (func (export "raw-bytes") (param "ptr" u64) (param "len" u64) (result (list u8))
        (canon lift (core func $i "pair-raw") {lift}))
    (func (export "raw-u64s") (param "ptr" u64) (param "len" u64) (result (list u64))
        (canon lift (core func $i "pair-raw") {lift}))
    (func (export "raw-strings") (param "ptr" u64) (param "len" u64) (result (list string))
        (canon lift (core func $i "pair-raw") {lift}))
    (func (export "raw-string") (param "ptr" u64) (param "len" u64) (result string)
        (canon lift (core func $i "pair-raw") {lift}))
    (func (export "raw-string-utf16") (param "ptr" u64) (param "len" u64) (result string)
        (canon lift (core func $i "pair-raw") {lift} string-encoding=utf16))
    (func (export "raw-string-latin1-utf16") (param "ptr" u64) (param "len" u64) (result string)
        (canon lift (core func $i "pair-raw") {lift} string-encoding=latin1+utf16))
    (func (export "raw-retptr") (param "ptr" u64) (result (tuple u64 u64))
        (canon lift (core func $i "identity") {lift}))
    (func (export "raw-retptr-list") (param "ptr" u64) (result (list u8))
        (canon lift (core func $i "identity") {lift}))

    ;; calls to host imports
    (func (export "call-echo-bytes") (param "a" (list u8)) (result (list u8))
        (canon lift (core func $i "call-echo-bytes") {lift}))
    (func (export "call-echo-string") (param "a" string) (result string)
        (canon lift (core func $i "call-echo-string") {lift}))
    (func (export "call-echo-strings") (param "a" (list string)) (result (list string))
        (canon lift (core func $i "call-echo-strings") {lift}))
    (func (export "call-echo-val")
        (param "a" (list (option string))) (result (list (option string)))
        (canon lift (core func $i "call-echo-val") {lift}))
    (func (export "call-echo-bytes-raw") (param "ptr" u64) (param "len" u64) (param "ret" u64)
        (canon lift (core func $i "call-echo-bytes-raw")))
    (func (export "call-concat") (type $strings9)
        (canon lift (core func $i "call-concat") {lift}))
    (func (export "call-concat-raw") (param "args" u64) (param "ret" u64)
        (canon lift (core func $i "call-concat-raw")))
    (func (export "call-pair-raw") (param "ret" u64)
        (canon lift (core func $i "call-pair-raw")))

    ;; memory layouts
    (func (export "make-record")
        (param "a" u8) (param "s" string) (param "b" u32) (param "l" (list u16))
        (param "o" (option string))
        (result $record)
        (canon lift (core func $i "make-record") {lift}))
    (func (export "second-record") (param "a" $record) (param "b" $record) (result $record)
        (canon lift (core func $i "second-record") {lift}))
    (func (export "check-options")
        (param "a" (list (option string))) (result (list (option string)))
        (canon lift (core func $i "check-options") {lift}))
)
"#
    );
    Component::new(engine, wat)
}

#[derive(ComponentType, Lift, Lower, Clone, Debug, PartialEq)]
#[component(record)]
struct Record {
    a: u8,
    s: String,
    b: u32,
    l: Vec<u16>,
    o: Option<String>,
}

fn linker(engine: &Engine) -> Result<Linker<()>> {
    let mut linker = Linker::new(engine);
    let mut host = linker.instance("host")?;
    host.func_wrap("echo-bytes", |_, (a,): (Vec<u8>,)| Ok((a,)))?;
    host.func_wrap("echo-string", |_, (a,): (String,)| Ok((a,)))?;
    host.func_wrap(
        "echo-strings",
        |mut cx: StoreContextMut<'_, ()>, (list,): (WasmList<WasmStr>,)| {
            // Exercise the borrowed views of linear memory in addition to
            // owned values.
            let mut ret = Vec::new();
            for i in 0..list.len() {
                let s = list.get(&mut cx, i).unwrap()?;
                ret.push(s.to_str(&cx)?.to_string());
            }
            Ok((ret,))
        },
    )?;
    host.func_new("echo-val", |_, _, args, results| {
        results[0] = args[0].clone();
        Ok(())
    })?;
    host.func_wrap(
        "concat",
        |_,
         (a1, a2, a3, a4, a5, a6, a7, a8, a9): (
            String,
            String,
            String,
            String,
            String,
            String,
            String,
            String,
            String,
        )| { Ok(([a1, a2, a3, a4, a5, a6, a7, a8, a9].concat(),)) },
    )?;
    host.func_wrap("pair", |_, ()| Ok(((1u32, 2u32),)))?;
    Ok(linker)
}

/// Instantiates the test component, returning `None` if the platform can't
/// reserve a linear memory that's larger than 4GiB.
fn instantiate() -> Result<Option<(Store<()>, wasmtime::component::Instance)>> {
    let engine = engine();
    let component = component(&engine)?;
    let linker = linker(&engine)?;
    let mut store = Store::new(&engine, ());
    match linker.instantiate(&mut store, &component) {
        Ok(instance) => Ok(Some((store, instance))),
        Err(e) => {
            // Creation of the 4GiB+ linear memory is the only thing that can
            // reasonably fail here.
            eprintln!("skipping test, failed to instantiate: {e:?}");
            Ok(None)
        }
    }
}

macro_rules! instantiate {
    () => {
        match instantiate()? {
            Some(pair) => pair,
            None => return Ok(()),
        }
    };
}

#[test]
fn typed_lists_above_4gb() -> Result<()> {
    let (mut store, instance) = instantiate!();

    let ptr = instance.get_typed_func::<(&[u8],), (u64,)>(&mut store, "bytes-ptr")?;
    let (addr,) = ptr.call(&mut store, (b"hello",))?;
    assert!(addr >= HEAP_BASE, "{addr:#x}");

    let echo = instance.get_typed_func::<(&[u8],), (Vec<u8>,)>(&mut store, "echo-bytes")?;
    assert_eq!(echo.call(&mut store, (b"",))?.0, b"");
    assert_eq!(echo.call(&mut store, (b"hello",))?.0, b"hello");
    let big = (0..1 << 20).map(|i| i as u8).collect::<Vec<_>>();
    assert_eq!(echo.call(&mut store, (&big,))?.0, big);

    // `WasmList` is a view into memory above 4GiB.
    let echo = instance.get_typed_func::<(&[u8],), (WasmList<u8>,)>(&mut store, "echo-bytes")?;
    let (list,) = echo.call(&mut store, (b"hello",))?;
    assert_eq!(list.as_le_slice(&store), b"hello");
    assert_eq!(list.len(), 5);

    let echo = instance.get_typed_func::<(&[u64],), (Vec<u64>,)>(&mut store, "echo-u64s")?;
    let list = [1, u64::MAX, 3];
    assert_eq!(echo.call(&mut store, (&list,))?.0, list);
    let last_align = instance.get_typed_func::<(), (u64,)>(&mut store, "last-align")?;
    assert_eq!(last_align.call(&mut store, ())?.0, 8);

    // Elements of `list<string>` are 16 bytes large in a 64-bit memory.
    let echo = instance.get_typed_func::<(&[&str],), (Vec<String>,)>(&mut store, "echo-strings")?;
    let list = ["a", "", "hello world", "λ"];
    assert_eq!(echo.call(&mut store, (&list,))?.0, list);

    Ok(())
}

#[test]
fn typed_strings_above_4gb() -> Result<()> {
    let (mut store, instance) = instantiate!();

    for encoding in ["", "-utf16", "-latin1-utf16"] {
        let echo = instance
            .get_typed_func::<(&str,), (String,)>(&mut store, &format!("echo-string{encoding}"))?;
        for s in ["", "hello", "héllo", "λ is not latin1", "🎉 astral"] {
            assert_eq!(echo.call(&mut store, (s,))?.0, s, "encoding {encoding:?}");
        }
        let echo = instance
            .get_typed_func::<(&str,), (WasmStr,)>(&mut store, &format!("echo-string{encoding}"))?;
        let (s,) = echo.call(&mut store, ("λ and é",))?;
        assert_eq!(s.to_str(&store)?, "λ and é");
    }

    // The length of a string is its number of code units, and for
    // `latin1+utf16` the utf16 tag is the upper bit of the 64-bit length.
    let len = instance.get_typed_func::<(&str,), (u64,)>(&mut store, "string-len")?;
    assert_eq!(len.call(&mut store, ("héllo",))?.0, 6);
    let len = instance.get_typed_func::<(&str,), (u64,)>(&mut store, "string-len-utf16")?;
    assert_eq!(len.call(&mut store, ("héllo",))?.0, 5);
    let len = instance.get_typed_func::<(&str,), (u64,)>(&mut store, "string-len-latin1-utf16")?;
    assert_eq!(len.call(&mut store, ("héllo",))?.0, 5);
    assert_eq!(len.call(&mut store, ("λ",))?.0, 1 | (1 << 63));

    Ok(())
}

#[test]
fn typed_host_functions() -> Result<()> {
    let (mut store, instance) = instantiate!();

    let echo = instance.get_typed_func::<(&[u8],), (Vec<u8>,)>(&mut store, "call-echo-bytes")?;
    assert_eq!(echo.call(&mut store, (b"hello",))?.0, b"hello");
    let big = (0..1 << 20).map(|i| i as u8).collect::<Vec<_>>();
    assert_eq!(echo.call(&mut store, (&big,))?.0, big);

    let echo = instance.get_typed_func::<(&str,), (String,)>(&mut store, "call-echo-string")?;
    assert_eq!(echo.call(&mut store, ("hello λ",))?.0, "hello λ");

    let echo =
        instance.get_typed_func::<(&[&str],), (Vec<String>,)>(&mut store, "call-echo-strings")?;
    let list = ["a", "", "hello world", "λ"];
    assert_eq!(echo.call(&mut store, (&list,))?.0, list);

    // Parameters and results both go through linear memory here.
    let concat = instance
        .get_typed_func::<(&str, &str, &str, &str, &str, &str, &str, &str, &str), (String,)>(
            &mut store,
            "call-concat",
        )?;
    let (s,) = concat.call(&mut store, ("a", "b", "c", "d", "e", "f", "g", "h", "i"))?;
    assert_eq!(s, "abcdefghi");

    Ok(())
}

#[test]
fn memory_layouts() -> Result<()> {
    let (mut store, instance) = instantiate!();

    // The guest builds the 64-bit layout of this record by hand, so this
    // checks that the host agrees on where all fields are located.
    let make = instance.get_typed_func::<(u8, &str, u32, &[u16], Option<&str>), (Record,)>(
        &mut store,
        "make-record",
    )?;
    let (record,) = make.call(
        &mut store,
        (7, "hello", 0xdeadbeef, &[1, 2, 300], Some("hi")),
    )?;
    let expected = Record {
        a: 7,
        s: "hello".to_string(),
        b: 0xdeadbeef,
        l: vec![1, 2, 300],
        o: Some("hi".to_string()),
    };
    assert_eq!(record, expected);
    let (record,) = make.call(&mut store, (0, "", 0, &[], None))?;
    assert_eq!(
        record,
        Record {
            a: 0,
            s: String::new(),
            b: 0,
            l: Vec::new(),
            o: None,
        }
    );

    // The other direction: the host lowers two records into memory and the
    // guest checks the first one by hand before returning the second.
    let second =
        instance.get_typed_func::<(&Record, &Record), (Record,)>(&mut store, "second-record")?;
    let other = Record {
        a: 1,
        s: "other".to_string(),
        b: 2,
        l: vec![3],
        o: None,
    };
    assert_eq!(second.call(&mut store, (&expected, &other))?.0, other);
    assert_eq!(second.call(&mut store, (&expected, &expected))?.0, expected);
    assert!(second.call(&mut store, (&other, &expected)).is_err());

    let (mut store, instance) = instantiate!();
    let check = instance.get_typed_func::<(&[Option<&str>],), (Vec<Option<String>>,)>(
        &mut store,
        "check-options",
    )?;
    let (list,) = check.call(&mut store, (&[Some("a"), None, Some("xyz")],))?;
    assert_eq!(list, [Some("a".to_string()), None, Some("xyz".to_string())]);

    Ok(())
}

#[test]
fn dynamic_values() -> Result<()> {
    let (mut store, instance) = instantiate!();

    let call = |store: &mut Store<()>, name: &str, args: &[Val]| -> Result<Val> {
        let func = instance.get_func(&mut *store, name).unwrap();
        let mut results = [Val::Bool(false)];
        func.call(&mut *store, args, &mut results)?;
        Ok(results[0].clone())
    };
    let string = |s: &str| Val::String(s.to_string());
    let some = |s: &str| Val::Option(Some(Box::new(Val::String(s.to_string()))));

    let bytes = Val::List(vec![Val::U8(1), Val::U8(2), Val::U8(3)]);
    assert_eq!(call(&mut store, "echo-bytes", &[bytes.clone()])?, bytes);
    assert_eq!(
        call(&mut store, "call-echo-bytes", &[bytes.clone()])?,
        bytes
    );

    for name in [
        "echo-string",
        "echo-string-utf16",
        "echo-string-latin1-utf16",
        "call-echo-string",
    ] {
        assert_eq!(call(&mut store, name, &[string("hi λ")])?, string("hi λ"));
    }

    let strings = Val::List(vec![string("a"), string(""), string("λ")]);
    assert_eq!(
        call(&mut store, "echo-strings", &[strings.clone()])?,
        strings
    );
    assert_eq!(
        call(&mut store, "call-echo-strings", &[strings.clone()])?,
        strings
    );

    // The host import here is defined with `Val` as well.
    let options = Val::List(vec![some("a"), Val::Option(None), some("xyz")]);
    assert_eq!(
        call(&mut store, "check-options", &[options.clone()])?,
        options
    );
    assert_eq!(
        call(&mut store, "call-echo-val", &[options.clone()])?,
        options
    );

    let record = |a: u8, s: &str, b: u32, l: &[u16], o: Option<&str>| {
        Val::Record(vec![
            ("a".to_string(), Val::U8(a)),
            ("s".to_string(), string(s)),
            ("b".to_string(), Val::U32(b)),
            (
                "l".to_string(),
                Val::List(l.iter().map(|i| Val::U16(*i)).collect()),
            ),
            ("o".to_string(), Val::Option(o.map(|s| Box::new(string(s))))),
        ])
    };
    let expected = record(7, "hello", 0xdeadbeef, &[1, 2, 300], Some("hi"));
    let made = call(
        &mut store,
        "make-record",
        &[
            Val::U8(7),
            string("hello"),
            Val::U32(0xdeadbeef),
            Val::List(vec![Val::U16(1), Val::U16(2), Val::U16(300)]),
            some("hi"),
        ],
    )?;
    assert_eq!(made, expected);
    let other = record(1, "other", 2, &[3], None);
    assert_eq!(
        call(
            &mut store,
            "second-record",
            &[expected.clone(), other.clone()]
        )?,
        other
    );

    let args = "abcdefghi"
        .chars()
        .map(|c| string(&c.to_string()))
        .collect::<Vec<_>>();
    assert_eq!(call(&mut store, "call-concat", &args)?, string("abcdefghi"));

    Ok(())
}

#[test]
fn post_return_receives_64bit_pointer() -> Result<()> {
    let (mut store, instance) = instantiate!();
    let echo =
        instance.get_typed_func::<(&[u8],), (Vec<u8>,)>(&mut store, "echo-bytes-post-return")?;
    assert_eq!(echo.call(&mut store, (b"hello",))?.0, b"hello");
    let last = instance.get_typed_func::<(), (u64,)>(&mut store, "last-post-return")?;
    let (ptr,) = last.call(&mut store, ())?;
    assert!(ptr >= HEAP_BASE, "{ptr:#x}");
    Ok(())
}

/// Tests that pointers and lengths provided by the guest are never truncated
/// to 32 bits and that all bounds checks handle overflow.
#[test]
fn guest_pointers_are_bounds_checked() -> Result<()> {
    // Each failure traps the instance, so use a fresh one each time.
    fn assert_fails<R>(
        name: &str,
        args: (u64, u64),
        check: impl FnOnce(&mut Store<()>, R),
    ) -> Result<()>
    where
        R: Lift + ComponentType + 'static,
    {
        let Some((mut store, instance)) = instantiate()? else {
            return Ok(());
        };
        let func = instance.get_typed_func::<(u64, u64), (R,)>(&mut store, name)?;
        match func.call(&mut store, args) {
            Ok((ret,)) => {
                check(&mut store, ret);
                Ok(())
            }
            Err(_) => Ok(()),
        }
    }
    fn fail<R>(_: &mut Store<()>, _: R) {
        panic!("call should have failed");
    }

    // Sanity-check that these functions work with in-bounds values.
    let (mut store, instance) = instantiate!();
    let bytes = instance.get_typed_func::<(u64, u64), (Vec<u8>,)>(&mut store, "raw-bytes")?;
    assert_eq!(bytes.call(&mut store, (HEAP_BASE, 4))?.0.len(), 4);
    assert_eq!(bytes.call(&mut store, (MEMORY_SIZE, 0))?.0.len(), 0);
    assert_eq!(bytes.call(&mut store, (MEMORY_SIZE - 4, 4))?.0.len(), 4);
    // Address 16 is valid, and it's also what addresses below would truncate
    // to if only the low 32 bits were considered.
    assert_eq!(bytes.call(&mut store, (16, 4))?.0.len(), 4);

    let cases = [
        // One past the end of memory.
        (MEMORY_SIZE - 3, 4),
        (MEMORY_SIZE + 1, 0),
        // The low 32 bits are in-bounds, but the pointer is not.
        ((1 << 40) | 16, 4),
        ((1 << 63) | 16, 4),
        (u64::MAX - 7, 4),
        // The low 32 bits of the length are in-bounds, but the length is not.
        (16, (1 << 32) | 4),
        (16, (1 << 63) | 4),
        (16, u64::MAX),
        // Overflow when computing the end.
        (u64::MAX - 7, 8),
        (HEAP_BASE, u64::MAX - HEAP_BASE + 1),
    ];
    for (ptr, len) in cases {
        assert_fails::<Vec<u8>>("raw-bytes", (ptr, len), fail)?;
        assert_fails::<WasmList<u8>>("raw-bytes", (ptr, len), fail)?;
        assert_fails::<String>("raw-string", (ptr, len), fail)?;
        assert_fails::<WasmStr>("raw-string", (ptr, len), fail)?;
        assert_fails::<String>("raw-string-utf16", (ptr, len), fail)?;
        assert_fails::<Vec<String>>("raw-strings", (ptr, len), fail)?;
    }

    // Overflow when multiplying the length by the element size.
    for (ptr, len) in [
        (16, 1 << 61),
        (16, (1 << 61) | 1),
        (16, 1 << 60),
        (16, u64::MAX / 8 + 1),
        (HEAP_BASE, MEMORY_SIZE / 8),
    ] {
        assert_fails::<Vec<u64>>("raw-u64s", (ptr, len), fail)?;
        assert_fails::<WasmList<u64>>("raw-u64s", (ptr, len), fail)?;
        assert_fails::<Vec<String>>("raw-strings", (ptr, len), fail)?;
        assert_fails::<String>("raw-string-utf16", (ptr, len), fail)?;
        // The utf16 tag bit is set so this is a utf16 string that's too long.
        assert_fails::<String>("raw-string-latin1-utf16", (ptr, len | (1 << 63)), fail)?;
    }

    // Bit 31 isn't a tag bit in a 64-bit memory, it's part of the length, and
    // this is consequently too long for memory.
    assert_fails::<String>("raw-string-latin1-utf16", (16, 1 << 31), fail)?;
    assert_fails::<String>("raw-string-latin1-utf16", (16, (1 << 31) | 4), fail)?;

    // Misaligned pointers.
    assert_fails::<Vec<u64>>("raw-u64s", (HEAP_BASE + 4, 1), fail)?;
    assert_fails::<Vec<String>>("raw-strings", (HEAP_BASE + 4, 1), fail)?;
    assert_fails::<String>("raw-string-utf16", (HEAP_BASE + 1, 1), fail)?;

    // Dynamic values go through the same checks.
    for (ptr, len) in cases {
        for name in ["raw-bytes", "raw-string", "raw-strings", "raw-u64s"] {
            let (mut store, instance) = instantiate!();
            let func = instance.get_func(&mut store, name).unwrap();
            let mut results = [Val::Bool(false)];
            let result = func.call(&mut store, &[Val::U64(ptr), Val::U64(len)], &mut results);
            assert!(result.is_err(), "{name} {ptr:#x} {len:#x}");
        }
    }

    Ok(())
}

/// Same as above, but for the return pointer that the guest provides when
/// results are returned indirectly.
#[test]
fn guest_return_pointers_are_bounds_checked() -> Result<()> {
    let (mut store, instance) = instantiate!();
    let func = instance.get_typed_func::<(u64,), ((u64, u64),)>(&mut store, "raw-retptr")?;
    assert_eq!(func.call(&mut store, (16,))?.0, (0, 0));
    func.call(&mut store, (MEMORY_SIZE - 16,))?;

    let ptrs = [
        MEMORY_SIZE - 8,
        MEMORY_SIZE,
        (1 << 32) | 4,
        (1 << 40) | 16,
        (1 << 63) | 16,
        u64::MAX - 15,
        u64::MAX - 7,
        u64::MAX,
    ];
    for ptr in ptrs {
        let (mut store, instance) = instantiate!();
        let func = instance.get_typed_func::<(u64,), ((u64, u64),)>(&mut store, "raw-retptr")?;
        assert!(func.call(&mut store, (ptr,)).is_err(), "{ptr:#x}");

        let (mut store, instance) = instantiate!();
        let func = instance.get_typed_func::<(u64,), (Vec<u8>,)>(&mut store, "raw-retptr-list")?;
        assert!(func.call(&mut store, (ptr,)).is_err(), "{ptr:#x}");

        let (mut store, instance) = instantiate!();
        let func = instance.get_func(&mut store, "raw-retptr").unwrap();
        let mut results = [Val::Bool(false)];
        assert!(
            func.call(&mut store, &[Val::U64(ptr)], &mut results)
                .is_err(),
            "{ptr:#x}"
        );
    }
    Ok(())
}

/// Same as above, but for pointers that the guest passes to host imports.
#[test]
fn host_import_pointers_are_bounds_checked() -> Result<()> {
    let (mut store, instance) = instantiate!();
    let echo = instance.get_typed_func::<(u64, u64, u64), ()>(&mut store, "call-echo-bytes-raw")?;
    echo.call(&mut store, (16, 4, 64))?;
    echo.call(&mut store, (HEAP_BASE, 4, HEAP_BASE + 64))?;
    let pair = instance.get_typed_func::<(u64,), ()>(&mut store, "call-pair-raw")?;
    pair.call(&mut store, (HEAP_BASE,))?;
    pair.call(&mut store, (MEMORY_SIZE - 8,))?;

    let bad = [
        MEMORY_SIZE - 4,
        MEMORY_SIZE,
        (1 << 40) | 16,
        (1 << 63) | 16,
        u64::MAX - 15,
        u64::MAX - 7,
    ];
    for ptr in bad {
        // bad list pointer
        let (mut store, instance) = instantiate!();
        let echo =
            instance.get_typed_func::<(u64, u64, u64), ()>(&mut store, "call-echo-bytes-raw")?;
        assert!(echo.call(&mut store, (ptr, 8, 64)).is_err(), "{ptr:#x}");

        // bad list length
        let (mut store, instance) = instantiate!();
        let echo =
            instance.get_typed_func::<(u64, u64, u64), ()>(&mut store, "call-echo-bytes-raw")?;
        assert!(echo.call(&mut store, (16, ptr, 64)).is_err(), "{ptr:#x}");

        // bad return pointer
        let (mut store, instance) = instantiate!();
        let echo =
            instance.get_typed_func::<(u64, u64, u64), ()>(&mut store, "call-echo-bytes-raw")?;
        assert!(echo.call(&mut store, (16, 4, ptr)).is_err(), "{ptr:#x}");

        let (mut store, instance) = instantiate!();
        let pair = instance.get_typed_func::<(u64,), ()>(&mut store, "call-pair-raw")?;
        assert!(pair.call(&mut store, (ptr,)).is_err(), "{ptr:#x}");

        // bad pointer to arguments spilled to memory, and its return pointer
        let (mut store, instance) = instantiate!();
        let concat = instance.get_typed_func::<(u64, u64), ()>(&mut store, "call-concat-raw")?;
        assert!(concat.call(&mut store, (ptr, 64)).is_err(), "{ptr:#x}");
        let (mut store, instance) = instantiate!();
        let concat = instance.get_typed_func::<(u64, u64), ()>(&mut store, "call-concat-raw")?;
        assert!(concat.call(&mut store, (16, ptr)).is_err(), "{ptr:#x}");
    }
    Ok(())
}

/// A `realloc` that returns an out-of-bounds or misaligned pointer is caught.
#[test]
fn bad_realloc_results() -> Result<()> {
    let engine = engine();
    for (ret, ok) in [
        ("(i64.const 65536)", false),
        ("(i64.const 0x1_0000_0010)", false),
        ("(i64.const 0x8000_0000_0000_0010)", false),
        ("(i64.const -8)", false),
        ("(i64.const 12)", false),
        ("(i64.const 16)", true),
    ] {
        let component = Component::new(
            &engine,
            format!(
                r#"
(component
    (core module $m
        (memory (export "memory") i64 1)
        (func (export "realloc") (param i64 i64 i64 i64) (result i64) {ret})
        (func (export "take") (param i64 i64))
    )
    (core instance $i (instantiate $m))
    (func (export "take") (param "a" (list u64))
        (canon lift (core func $i "take")
            (memory (core memory $i "memory"))
            (realloc (core func $i "realloc"))))
)
"#
            ),
        )?;
        let mut store = Store::new(&engine, ());
        let instance = Linker::new(&engine).instantiate(&mut store, &component)?;
        let take = instance.get_typed_func::<(&[u64],), ()>(&mut store, "take")?;
        assert_eq!(take.call(&mut store, (&[1, 2],)).is_ok(), ok, "{ret}");
    }
    Ok(())
}

/// Components with 32-bit memories and 64-bit memories can be used in the
/// same store, and options are tracked per-function.
#[test]
fn mixed_32_and_64_bit_memories() -> Result<()> {
    let engine = engine();
    let component = Component::new(
        &engine,
        r#"
(component
    (core module $m32
        (memory (export "memory") 1)
        (global $next (mut i32) (i32.const 1024))
        (func $realloc (export "realloc") (param i32 i32 i32 i32) (result i32)
            (local $ret i32)
            (local.set $ret
                (i32.and (i32.add (global.get $next) (i32.const 7)) (i32.const -8)))
            (global.set $next (i32.add (local.get $ret) (local.get 3)))
            (local.get $ret))
        (func (export "echo") (param i32 i32) (result i32)
            (local $ret i32)
            (local.set $ret
                (call $realloc (i32.const 0) (i32.const 0) (i32.const 4) (i32.const 8)))
            (i32.store (local.get $ret) (local.get 0))
            (i32.store offset=4 (local.get $ret) (local.get 1))
            (local.get $ret))
    )
    (core module $m64
        (memory (export "memory") i64 1)
        (global $next (mut i64) (i64.const 1024))
        (func $realloc (export "realloc") (param i64 i64 i64 i64) (result i64)
            (local $ret i64)
            (local.set $ret
                (i64.and (i64.add (global.get $next) (i64.const 7)) (i64.const -8)))
            (global.set $next (i64.add (local.get $ret) (local.get 3)))
            (local.get $ret))
        (func (export "echo") (param i64 i64) (result i64)
            (local $ret i64)
            (local.set $ret
                (call $realloc (i64.const 0) (i64.const 0) (i64.const 8) (i64.const 16)))
            (i64.store (local.get $ret) (local.get 0))
            (i64.store offset=8 (local.get $ret) (local.get 1))
            (local.get $ret))
    )
    (core instance $i32 (instantiate $m32))
    (core instance $i64 (instantiate $m64))
    (func (export "echo32") (param "a" (list string)) (result (list string))
        (canon lift (core func $i32 "echo")
            (memory (core memory $i32 "memory"))
            (realloc (core func $i32 "realloc"))))
    (func (export "echo64") (param "a" (list string)) (result (list string))
        (canon lift (core func $i64 "echo")
            (memory (core memory $i64 "memory"))
            (realloc (core func $i64 "realloc"))))
)
"#,
    )?;
    let mut store = Store::new(&engine, ());
    let instance = Linker::new(&engine).instantiate(&mut store, &component)?;
    let list = ["a", "bc", "", "λ"];
    for name in ["echo32", "echo64", "echo32", "echo64"] {
        let echo = instance.get_typed_func::<(&[&str],), (Vec<String>,)>(&mut store, name)?;
        assert_eq!(echo.call(&mut store, (&list,))?.0, list);
    }
    Ok(())
}

/// Returns a core module exporting a memory and a `realloc` function using
/// either 32-bit or 64-bit addresses.
///
/// The 64-bit version only allocates above 4GiB.
fn libc(memory64: bool) -> String {
    let (ty, pages, base) = if memory64 {
        ("i64", "i64 65600", "0x1_0001_0000")
    } else {
        ("i32", "10", "0x1000")
    };
    format!(
        r#"
(core module $libc
    (memory (export "memory") {pages})
    (global $next (mut {ty}) ({ty}.const {base}))
    (func (export "realloc")
        (param $old {ty}) (param $old_size {ty}) (param $align {ty}) (param $new_size {ty})
        (result {ty})
        (local $ret {ty})
        (local $mask {ty})
        (local.set $mask ({ty}.sub (local.get $align) ({ty}.const 1)))
        (local.set $ret
            ({ty}.and
                ({ty}.add (global.get $next) (local.get $mask))
                ({ty}.xor (local.get $mask) ({ty}.const -1))))
        (global.set $next ({ty}.add (local.get $ret) (local.get $new_size)))
        (if ({ty}.gt_u (global.get $next) ({ty}.mul (memory.size) ({ty}.const 65536)))
            (then unreachable))
        (if ({ty}.ne (local.get $old) ({ty}.const 0))
            (then
                (memory.copy
                    (local.get $ret)
                    (local.get $old)
                    (select
                        (local.get $old_size)
                        (local.get $new_size)
                        ({ty}.lt_u (local.get $old_size) (local.get $new_size))))))
        (local.get $ret))
)
(core instance $libc (instantiate $libc))
(alias core export $libc "memory" (core memory $memory))
(alias core export $libc "realloc" (core func $realloc))
"#
    )
}

/// How a component-level type is represented in a core wasm signature.
#[derive(Copy, Clone)]
enum Abi {
    /// A string or a list which is a pointer/length pair when flattened.
    Pair,
    /// A type with more than 16 flat values which is passed as a pointer.
    Indirect,
}

/// Creates a component exporting `echo: func(a: T) -> T` where `echo` is
/// implemented by a component with a memory of one width, which forwards to a
/// component with a memory of a possibly different width. This means that
/// arguments and results are both copied by fused adapters between the two
/// memories.
fn nested_echo_component(ty: &str, abi: Abi, outer64: bool, inner64: bool) -> String {
    let outer = if outer64 { "i64" } else { "i32" };
    let inner = if inner64 { "i64" } else { "i32" };
    let outer_libc = libc(outer64);
    let inner_libc = libc(inner64);
    let opts = "(memory $memory) (realloc $realloc)";

    // The innermost `echo` returns its argument as-is, without copying it,
    // after checking that 64-bit pointers are indeed above 4GiB.
    let check = |ty: &str| {
        if ty == "i64" {
            "(if (i64.lt_u (local.get 0) (i64.const 0x1_0000_0000)) (then unreachable))"
        } else {
            ""
        }
    };
    let (inner_echo, outer_echo) = match abi {
        Abi::Pair => (
            format!(
                r#"
(func (export "echo") (param {inner} {inner}) (result {inner})
    (local $ret {inner})
    {check}
    (local.set $ret
        (call $realloc ({inner}.const 0) ({inner}.const 0) ({inner}.const 8) ({inner}.const 16)))
    ({inner}.store (local.get $ret) (local.get 0))
    ({inner}.store offset={offset} (local.get $ret) (local.get 1))
    (local.get $ret))
"#,
                check = check(inner),
                offset = if inner64 { 8 } else { 4 },
            ),
            format!(
                r#"
(import "" "echo" (func $echo (param {outer} {outer} {outer})))
(func (export "echo") (param {outer} {outer}) (result {outer})
    (local $ret {outer})
    {check}
    (local.set $ret
        (call $realloc ({outer}.const 0) ({outer}.const 0) ({outer}.const 8) ({outer}.const 16)))
    (call $echo (local.get 0) (local.get 1) (local.get $ret))
    (local.get $ret))
"#,
                check = check(outer),
            ),
        ),
        Abi::Indirect => (
            format!(
                r#"
(func (export "echo") (param {inner}) (result {inner})
    {check}
    (local.get 0))
"#,
                check = check(inner),
            ),
            format!(
                r#"
(import "" "echo" (func $echo (param {outer} {outer})))
(func (export "echo") (param {outer}) (result {outer})
    (local $ret {outer})
    {check}
    (local.set $ret
        (call $realloc ({outer}.const 0) ({outer}.const 0) ({outer}.const 8) ({outer}.const 512)))
    (call $echo (local.get 0) (local.get $ret))
    (local.get $ret))
"#,
                check = check(outer),
            ),
        ),
    };

    format!(
        r#"
(component
    (component $inner
        {inner_libc}
        (core module $m
            (import "" "memory" (memory {inner_mem}))
            (import "" "realloc" (func $realloc (param {inner} {inner} {inner} {inner}) (result {inner})))
            {inner_echo}
        )
        (core instance $i (instantiate $m
            (with "" (instance
                (export "memory" (memory $memory))
                (export "realloc" (func $realloc))))))
        (func (export "echo") (param "a" {ty}) (result {ty})
            (canon lift (core func $i "echo") {opts}))
    )
    (component $outer
        (import "echo" (func $echo (param "a" {ty}) (result {ty})))
        {outer_libc}
        (core func $echo (canon lower (func $echo) {opts}))
        (core module $m
            (import "" "memory" (memory {outer_mem}))
            (import "" "realloc" (func $realloc (param {outer} {outer} {outer} {outer}) (result {outer})))
            {outer_echo}
        )
        (core instance $i (instantiate $m
            (with "" (instance
                (export "memory" (memory $memory))
                (export "realloc" (func $realloc))
                (export "echo" (func $echo))))))
        (func (export "echo") (param "a" {ty}) (result {ty})
            (canon lift (core func $i "echo") {opts}))
    )
    (instance $inner (instantiate $inner))
    (instance $outer (instantiate $outer (with "echo" (func $inner "echo"))))
    (export "echo" (func $outer "echo"))
)
"#,
        inner_mem = if inner64 { "i64 65600" } else { "10" },
        outer_mem = if outer64 { "i64 65600" } else { "10" },
    )
}

/// Tests fused adapters between components that use different pointer widths.
#[test]
fn adapters_between_pointer_widths() -> Result<()> {
    let string = |s: &str| Val::String(s.to_string());
    let some = |v: Val| Val::Option(Some(Box::new(v)));
    let none = || Val::Option(None);
    let u64s = |list: &[u64]| Val::List(list.iter().map(|i| Val::U64(*i)).collect());
    let strings = |list: &[&str]| Val::List(list.iter().map(|s| string(s)).collect());

    let cases = [
        (
            "string",
            Abi::Pair,
            vec![string(""), string("hello"), string("λ 🎉")],
        ),
        (
            "(list u8)",
            Abi::Pair,
            vec![
                Val::List(Vec::new()),
                Val::List((0..=255).map(Val::U8).collect()),
            ],
        ),
        (
            "(list u64)",
            Abi::Pair,
            vec![u64s(&[]), u64s(&[1, u64::MAX, 1 << 40])],
        ),
        (
            "(list string)",
            Abi::Pair,
            vec![strings(&[]), strings(&["a", "", "hello world", "λ"])],
        ),
        (
            "(list (list string))",
            Abi::Pair,
            vec![Val::List(vec![
                strings(&["a", "b"]),
                strings(&[]),
                strings(&["c"]),
            ])],
        ),
        (
            "(list (option string))",
            Abi::Pair,
            vec![Val::List(vec![
                some(string("a")),
                none(),
                some(string("xyz")),
            ])],
        ),
        (
            "(list (result string (error u64)))",
            Abi::Pair,
            vec![Val::List(vec![
                Val::Result(Ok(Some(Box::new(string("ok"))))),
                Val::Result(Err(Some(Box::new(Val::U64(u64::MAX))))),
            ])],
        ),
        (
            "(list (tuple u8 string u32 (list u16) (option string)))",
            Abi::Pair,
            vec![Val::List(vec![
                Val::Tuple(vec![
                    Val::U8(7),
                    string("hello"),
                    Val::U32(0xdeadbeef),
                    Val::List(vec![Val::U16(1), Val::U16(300)]),
                    some(string("hi")),
                ]),
                Val::Tuple(vec![
                    Val::U8(0),
                    string(""),
                    Val::U32(0),
                    Val::List(Vec::new()),
                    none(),
                ]),
            ])],
        ),
        (
            "(list (tuple string (list u16 3)))",
            Abi::Pair,
            vec![Val::List(vec![
                Val::Tuple(vec![
                    string("a"),
                    Val::FixedLengthList(vec![Val::U16(1), Val::U16(2), Val::U16(3)]),
                ]),
                Val::Tuple(vec![
                    string("bc"),
                    Val::FixedLengthList(vec![Val::U16(4), Val::U16(5), Val::U16(6)]),
                ]),
            ])],
        ),
        (
            "(tuple string string string string string string string string string)",
            Abi::Indirect,
            vec![Val::Tuple(
                ["a", "b", "", "d", "e", "ff", "g", "h", "λ"]
                    .iter()
                    .map(|s| string(s))
                    .collect(),
            )],
        ),
        (
            "(tuple u8 (list u8) u16 (option string) u64 (result (list u32) (error string)) \
                string (option (list u64)) u32)",
            Abi::Indirect,
            vec![
                Val::Tuple(vec![
                    Val::U8(1),
                    Val::List(vec![Val::U8(2), Val::U8(3)]),
                    Val::U16(4),
                    some(string("five")),
                    Val::U64(6),
                    Val::Result(Ok(Some(Box::new(Val::List(vec![Val::U32(7)]))))),
                    string("eight"),
                    some(u64s(&[9, 10])),
                    Val::U32(11),
                ]),
                Val::Tuple(vec![
                    Val::U8(1),
                    Val::List(Vec::new()),
                    Val::U16(4),
                    none(),
                    Val::U64(6),
                    Val::Result(Err(Some(Box::new(string("seven"))))),
                    string(""),
                    none(),
                    Val::U32(11),
                ]),
            ],
        ),
    ];

    let engine = engine();
    for (outer64, inner64) in [(false, false), (false, true), (true, false), (true, true)] {
        for (ty, abi, vals) in cases.iter() {
            let wat = nested_echo_component(ty, *abi, outer64, inner64);
            let component = Component::new(&engine, wat)?;
            let mut store = Store::new(&engine, ());
            let instance = match Linker::new(&engine).instantiate(&mut store, &component) {
                Ok(instance) => instance,
                Err(e) => {
                    eprintln!("skipping test, failed to instantiate: {e:?}");
                    return Ok(());
                }
            };
            let echo = instance.get_func(&mut store, "echo").unwrap();
            for val in vals {
                let mut results = [Val::Bool(false)];
                echo.call(&mut store, &[val.clone()], &mut results)?;
                assert_eq!(
                    results[0], *val,
                    "type {ty} outer64={outer64} inner64={inner64}"
                );
            }
        }
    }
    Ok(())
}

/// A consumer that collects all strings written to a stream.
struct CollectStrings(Arc<Mutex<Vec<String>>>);

impl StreamConsumer<()> for CollectStrings {
    type Item = String;

    fn poll_consume(
        self: Pin<&mut Self>,
        _cx: &mut Context<'_>,
        mut store: StoreContextMut<()>,
        mut src: Source<'_, Self::Item>,
        _finish: bool,
    ) -> Poll<Result<StreamResult>> {
        let mut buf = Vec::with_capacity(src.remaining(&mut store)?);
        src.read(&mut store, &mut buf)?;
        self.0.lock().unwrap().extend(buf);
        Poll::Ready(Ok(StreamResult::Completed))
    }
}

/// Streams of strings between the host and a guest with a 64-bit memory,
/// where each element is 16 bytes large instead of 8 and all pointers are
/// above 4GiB.
#[tokio::test]
async fn host_streams() -> Result<()> {
    let mut config = Config::new();
    config.wasm_memory64(true);
    config.wasm_multi_memory(true);
    config.wasm_component_model_memory64(true);
    config.wasm_component_model_async(true);
    config.wasm_component_model_more_async_builtins(true);
    let engine = Engine::new(&config)?;
    let component = Component::new(
        &engine,
        r#"
(component
  (type $s (stream string))
  (core module $libc
    (memory (export "memory") i64 65600)
    (global $next (mut i64) (i64.const 0x1_0001_0000))
    (func (export "realloc") (param i64 i64 i64 i64) (result i64)
      (local $ret i64)
      (local.set $ret
        (i64.and
          (i64.add (global.get $next) (i64.sub (local.get 2) (i64.const 1)))
          (i64.sub (i64.const 0) (local.get 2))))
      (global.set $next (i64.add (local.get $ret) (local.get 3)))
      (local.get $ret)))
  (core instance $libc (instantiate $libc))
  (core func $stream.new (canon stream.new $s))
  (core func $stream.read
    (canon stream.read $s
      (memory (core memory $libc "memory"))
      (realloc (core func $libc "realloc"))))
  (core func $stream.write
    (canon stream.write $s async (memory (core memory $libc "memory"))))
  (core module $m
    (import "libc" "memory" (memory i64 65600))
    (import "" "stream.new" (func $stream.new (result i64)))
    (import "" "stream.read"
      (func $stream.read (param i32 i64 i64) (result i64)))
    (import "" "stream.write"
      (func $stream.write (param i32 i64 i64) (result i64)))

    (global $w (mut i32) (i32.const 0))

    (data (i64.const 0x1_0000_0100) "hello")
    (data (i64.const 0x1_0000_0110) "memory64!")

    ;; Reads up to `n` strings from `s` to a fixed address above 4GiB,
    ;; blocking until at least one is available.
    (func (export "read") (param $s i32) (param $n i32) (result i64)
      (call $stream.read
        (local.get $s)
        (i64.const 0x1_0000_0400)
        (i64.extend_i32_u (local.get $n))))

    ;; Returns the `i`th string read above, which must have been allocated
    ;; above 4GiB by `realloc`.
    (func (export "get") (param $i i32) (result i64)
      (local $elem i64)
      (local.set $elem
        (i64.add
          (i64.const 0x1_0000_0400)
          (i64.mul (i64.extend_i32_u (local.get $i)) (i64.const 16))))
      (if (i64.lt_u (i64.load (local.get $elem)) (i64.const 0x1_0001_0000))
        (then unreachable))
      (local.get $elem))

    (func (export "new") (result i32)
      (local $rw i64)
      (local.set $rw (call $stream.new))
      (global.set $w (i32.wrap_i64 (i64.shr_u (local.get $rw) (i64.const 32))))
      (i32.wrap_i64 (local.get $rw)))

    ;; Writes two strings located at a fixed address above 4GiB.
    (func (export "write") (result i64)
      (i64.store (i64.const 0x1_0000_0200) (i64.const 0x1_0000_0100))
      (i64.store (i64.const 0x1_0000_0208) (i64.const 5))
      (i64.store (i64.const 0x1_0000_0210) (i64.const 0x1_0000_0110))
      (i64.store (i64.const 0x1_0000_0218) (i64.const 9))
      (call $stream.write
        (global.get $w)
        (i64.const 0x1_0000_0200)
        (i64.const 2)))
  )
  (core instance $i (instantiate $m
    (with "libc" (instance $libc))
    (with "" (instance
      (export "stream.new" (func $stream.new))
      (export "stream.read" (func $stream.read))
      (export "stream.write" (func $stream.write))))))
  (func (export "read") async (param "s" $s) (param "n" u32) (result u64)
    (canon lift (core func $i "read")))
  (func (export "get") (param "i" u32) (result string)
    (canon lift (core func $i "get") (memory (core memory $libc "memory"))))
  (func (export "new") (result $s) (canon lift (core func $i "new")))
  (func (export "write") (result u64) (canon lift (core func $i "write")))
)
        "#,
    )?;
    let mut store = Store::new(&engine, ());
    let instance = match Linker::new(&engine)
        .instantiate_async(&mut store, &component)
        .await
    {
        Ok(instance) => instance,
        Err(e) => {
            eprintln!("skipping test, failed to instantiate: {e:?}");
            return Ok(());
        }
    };

    // The host lowers strings into the guest's 64-bit memory.
    let read =
        instance.get_typed_func::<(StreamReader<String>, u32), (u64,)>(&mut store, "read")?;
    let get = instance.get_typed_func::<(u32,), (String,)>(&mut store, "get")?;
    let strings = vec!["a".to_string(), "bc".to_string(), "λ".repeat(100)];
    let reader = StreamReader::new(&mut store, strings.clone())?;
    let (code,) = read.call_async(&mut store, (reader, 4)).await?;
    assert_eq!(code, (3 << 4) | 1); // DROPPED(3)
    for (i, expected) in strings.iter().enumerate() {
        let (s,) = get.call_async(&mut store, (i as u32,)).await?;
        assert_eq!(s, *expected);
    }

    // The host lifts strings out of the guest's 64-bit memory.
    let new = instance.get_typed_func::<(), (StreamReader<String>,)>(&mut store, "new")?;
    let write = instance.get_typed_func::<(), (u64,)>(&mut store, "write")?;
    let (reader,) = new.call_async(&mut store, ()).await?;
    let collected = Arc::new(Mutex::new(Vec::new()));
    reader.pipe(&mut store, CollectStrings(collected.clone()))?;
    let (code,) = write.call_async(&mut store, ()).await?;
    assert_eq!(code, 2 << 4); // COMPLETED(2)
    assert_eq!(*collected.lock().unwrap(), ["hello", "memory64!"]);

    Ok(())
}
