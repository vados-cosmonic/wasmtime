;;! component_model_memory64 = true
;;! memory64 = true
;;! multi_memory = true
;;! bulk_memory = true
;;! hogs_memory = true

;; Exercise the host lifting and lowering values directly out of and into a
;; component with a 64-bit linear memory, where all pointers are above 4GiB.

(component
  (core module $m
    ;; Just enough pages to be bigger than the max 32-bit memory with some room
    ;; to spare for the values below.
    (memory (export "memory") i64 0x1_0010)

    ;; Start the allocator past the 4GiB limit of 32-bit memories
    (global $next (mut i64) (i64.const 0x1_0001_0000))
    (func $realloc (export "realloc")
      (param $old i64) (param $old_sz i64) (param $align i64) (param $new_sz i64)
      (result i64)
      (local $ret i64)
      (local $mask i64)
      (local.set $mask (i64.sub (local.get $align) (i64.const 1)))
      (local.set $ret
        (i64.and
          (i64.add (global.get $next) (local.get $mask))
          (i64.xor (local.get $mask) (i64.const -1))))
      (global.set $next (i64.add (local.get $ret) (local.get $new_sz)))
      (if (i64.ne (local.get $old) (i64.const 0))
        (then
          (memory.copy (local.get $ret) (local.get $old)
            (select (local.get $old_sz) (local.get $new_sz)
              (i64.lt_u (local.get $old_sz) (local.get $new_sz))))))
      (local.get $ret))

    (func $pair (export "pair") (param $ptr i64) (param $len i64) (result i64)
      (local $ret i64)
      (local.set $ret
        (call $realloc (i64.const 0) (i64.const 0) (i64.const 8) (i64.const 16)))
      (i64.store (local.get $ret) (local.get $ptr))
      (i64.store offset=8 (local.get $ret) (local.get $len))
      (local.get $ret))

    ;; Returns a list/string as-is after asserting it was allocated above 4GiB.
    (func (export "echo") (param $ptr i64) (param $len i64) (result i64)
      (if (i64.lt_u (local.get $ptr) (i64.const 0x1_0000_0000)) (then unreachable))
      (call $pair (local.get $ptr) (local.get $len)))

    (func (export "len") (param $ptr i64) (param $len i64) (result i64)
      (local.get $len))

    ;; `tuple<u8, string, u32, option<string>>` in a 64-bit memory:
    ;;
    ;;    0: u8
    ;;    8: string pointer
    ;;   16: string length
    ;;   24: u32
    ;;   32: option discriminant
    ;;   40: option payload pointer
    ;;   48: option payload length
    (func (export "make-tuple")
      (param $a i32) (param $s_ptr i64) (param $s_len i64) (param $b i32)
      (param $o i32) (param $o_ptr i64) (param $o_len i64)
      (result i64)
      (local $ret i64)
      (local.set $ret
        (call $realloc (i64.const 0) (i64.const 0) (i64.const 8) (i64.const 56)))
      (i32.store8 (local.get $ret) (local.get $a))
      (i64.store offset=8 (local.get $ret) (local.get $s_ptr))
      (i64.store offset=16 (local.get $ret) (local.get $s_len))
      (i32.store offset=24 (local.get $ret) (local.get $b))
      (i32.store8 offset=32 (local.get $ret) (local.get $o))
      (i64.store offset=40 (local.get $ret) (local.get $o_ptr))
      (i64.store offset=48 (local.get $ret) (local.get $o_len))
      (local.get $ret))
  )
  (core instance $m (instantiate $m))

  (func (export "echo-string") (param "a" string) (result string)
    (canon lift (core func $m "echo")
      (memory (core memory $m "memory"))
      (realloc (core func $m "realloc"))))
  (func (export "echo-string-utf16") (param "a" string) (result string)
    (canon lift (core func $m "echo") string-encoding=utf16
      (memory (core memory $m "memory"))
      (realloc (core func $m "realloc"))))
  (func (export "echo-string-latin1-utf16") (param "a" string) (result string)
    (canon lift (core func $m "echo") string-encoding=latin1+utf16
      (memory (core memory $m "memory"))
      (realloc (core func $m "realloc"))))
  (func (export "tagged-len") (param "a" string) (result u64)
    (canon lift (core func $m "len") string-encoding=latin1+utf16
      (memory (core memory $m "memory"))
      (realloc (core func $m "realloc"))))
  (func (export "echo-list") (param "a" (list u32)) (result (list u32))
    (canon lift (core func $m "echo")
      (memory (core memory $m "memory"))
      (realloc (core func $m "realloc"))))
  (func (export "echo-strings") (param "a" (list string)) (result (list string))
    (canon lift (core func $m "echo")
      (memory (core memory $m "memory"))
      (realloc (core func $m "realloc"))))
  (func (export "make-tuple")
    (param "a" u8) (param "s" string) (param "b" u32) (param "o" (option string))
    (result (tuple u8 string u32 (option string)))
    (canon lift (core func $m "make-tuple")
      (memory (core memory $m "memory"))
      (realloc (core func $m "realloc"))))

  ;; Guest-controlled pointers and lengths.
  (func (export "raw-list") (param "ptr" u64) (param "len" u64) (result (list u32))
    (canon lift (core func $m "pair")
      (memory (core memory $m "memory"))
      (realloc (core func $m "realloc"))))
  (func (export "raw-string") (param "ptr" u64) (param "len" u64) (result string)
    (canon lift (core func $m "pair")
      (memory (core memory $m "memory"))
      (realloc (core func $m "realloc"))))
)

(assert_return (invoke "echo-string" (str.const "")) (str.const ""))
(assert_return (invoke "echo-string" (str.const "hello")) (str.const "hello"))
(assert_return (invoke "echo-string-utf16" (str.const "hello")) (str.const "hello"))
(assert_return (invoke "echo-string-utf16" (str.const "λ")) (str.const "λ"))
(assert_return (invoke "echo-string-latin1-utf16" (str.const "hello")) (str.const "hello"))
(assert_return (invoke "echo-string-latin1-utf16" (str.const "λ")) (str.const "λ"))

;; The utf16 tag of `latin1+utf16` is the upper bit of the 64-bit length.
(assert_return (invoke "tagged-len" (str.const "hello")) (u64.const 5))
(assert_return (invoke "tagged-len" (str.const "λ")) (u64.const 0x8000_0000_0000_0001))

(assert_return
  (invoke "echo-list" (list.const (u32.const 1) (u32.const 2) (u32.const 3)))
  (list.const (u32.const 1) (u32.const 2) (u32.const 3)))
(assert_return
  (invoke "echo-strings" (list.const (str.const "a") (str.const "") (str.const "hello")))
  (list.const (str.const "a") (str.const "") (str.const "hello")))

(assert_return
  (invoke "make-tuple"
    (u8.const 7) (str.const "hello") (u32.const 0xdeadbeef) (option.some (str.const "hi")))
  (tuple.const
    (u8.const 7) (str.const "hello") (u32.const 0xdeadbeef) (option.some (str.const "hi"))))
(assert_return
  (invoke "make-tuple" (u8.const 0) (str.const "") (u32.const 0) (option.none))
  (tuple.const (u8.const 0) (str.const "") (u32.const 0) (option.none)))

;; In-bounds pointers work, both below and above 4GiB.
(assert_return
  (invoke "raw-list" (u64.const 16) (u64.const 2))
  (list.const (u32.const 0) (u32.const 0)))
(assert_return
  (invoke "raw-list" (u64.const 0x1_0000_0000) (u64.const 1))
  (list.const (u32.const 0)))
(assert_return (invoke "raw-string" (u64.const 0x1_0010_0000) (u64.const 0)) (str.const ""))

;; Out-of-bounds pointers and lengths are detected without truncating any
;; guest-provided values to 32 bits.
(component definition $Raw
  (core module $m
    (memory (export "memory") i64 1)
    (func (export "realloc") (param i64 i64 i64 i64) (result i64)
      i64.const 1024)
    (func (export "pair") (param $ptr i64) (param $len i64) (result i64)
      (i64.store (i64.const 1024) (local.get $ptr))
      (i64.store (i64.const 1032) (local.get $len))
      (i64.const 1024))
    (func (export "identity") (param i64) (result i64) (local.get 0))
  )
  (core instance $m (instantiate $m))
  (func (export "raw-list") (param "ptr" u64) (param "len" u64) (result (list u32))
    (canon lift (core func $m "pair")
      (memory (core memory $m "memory"))
      (realloc (core func $m "realloc"))))
  (func (export "raw-string") (param "ptr" u64) (param "len" u64) (result string)
    (canon lift (core func $m "pair")
      (memory (core memory $m "memory"))
      (realloc (core func $m "realloc"))))
  (func (export "raw-retptr") (param "ptr" u64) (result (tuple u64 u64))
    (canon lift (core func $m "identity")
      (memory (core memory $m "memory"))
      (realloc (core func $m "realloc"))))
)

(component instance $Raw $Raw)
(assert_return (invoke "raw-list" (u64.const 16) (u64.const 1)) (list.const (u32.const 0)))
(assert_return
  (invoke "raw-retptr" (u64.const 1024))
  (tuple.const (u64.const 16) (u64.const 1)))

;; pointer is out of bounds, but its low 32 bits are in bounds
(assert_trap
  (invoke "raw-list" (u64.const 0x1_0000_0010) (u64.const 1))
  "out of bounds")
(component instance $Raw $Raw)
(assert_trap
  (invoke "raw-list" (u64.const 0x8000_0000_0000_0010) (u64.const 1))
  "out of bounds")
(component instance $Raw $Raw)
(assert_trap
  (invoke "raw-string" (u64.const 0x1_0000_0010) (u64.const 1))
  "out of bounds")

;; length is out of bounds, but its low 32 bits are in bounds
(component instance $Raw $Raw)
(assert_trap
  (invoke "raw-list" (u64.const 16) (u64.const 0x1_0000_0001))
  "out of bounds")
(component instance $Raw $Raw)
(assert_trap
  (invoke "raw-string" (u64.const 16) (u64.const 0x8000_0000_0000_0001))
  "out of bounds")

;; overflow computing the byte length or the end of the list
(component instance $Raw $Raw)
(assert_trap
  (invoke "raw-list" (u64.const 16) (u64.const 0x4000_0000_0000_0001))
  "out of bounds")
(component instance $Raw $Raw)
(assert_trap
  (invoke "raw-list" (u64.const 0xffff_ffff_ffff_fff0) (u64.const 4))
  "out of bounds")
(component instance $Raw $Raw)
(assert_trap
  (invoke "raw-string" (u64.const 0xffff_ffff_ffff_fff0) (u64.const 16))
  "out of bounds")

;; return pointer is out of bounds, but its low 32 bits are in bounds
(component instance $Raw $Raw)
(assert_trap (invoke "raw-retptr" (u64.const 0x1_0000_0400)) "out of bounds")
(component instance $Raw $Raw)
(assert_trap (invoke "raw-retptr" (u64.const 0xffff_ffff_ffff_fff8)) "out of bounds")
