;;! component_model_async = true
;;! component_model_more_async_builtins = true
;;! component_model_error_context = true
;;! component_model_memory64 = true
;;! memory64 = true
;;! multi_memory = true
;;! bulk_memory = true
;;! hogs_memory = true

;; Tests for async built-ins and async calls where components use 64-bit
;; linear memories. Data in 64-bit memories is always located above 4GiB to
;; ensure that no pointer is truncated along the way.

;; `stream<u64>` within a single component and a 64-bit memory.
(component definition $A
  (core module $libc (memory (export "memory") i64 0x1_0010))
  (core instance $libc (instantiate $libc))

  (type $s (stream u64))
  (core func $stream.new (canon stream.new $s))
  (core func $stream.read (canon stream.read $s async (memory (core memory $libc "memory"))))
  (core func $stream.write (canon stream.write $s async (memory (core memory $libc "memory"))))

  (core module $m
    (import "" "memory" (memory i64 0x1_0010))
    (import "" "stream.new" (func $stream.new (result i64)))
    (import "" "stream.read" (func $stream.read (param i32 i64 i64) (result i64)))
    (import "" "stream.write" (func $stream.write (param i32 i64 i64) (result i64)))

    (global $r (mut i32) (i32.const 0))
    (global $w (mut i32) (i32.const 0))

    (func $start
      (local $tmp i64)
      (local.set $tmp (call $stream.new))
      (global.set $r (i32.wrap_i64 (local.get $tmp)))
      (global.set $w (i32.wrap_i64 (i64.shr_u (local.get $tmp) (i64.const 32)))))
    (start $start)

    (func (export "run")
      (call $stream.read (global.get $r) (i64.const 0x1_0000_1000) (i64.const 3))
      i64.const 0xffff_ffff ;; BLOCKED
      i64.ne
      if unreachable end

      (i64.store (i64.const 0x1_0000_2000) (i64.const 100))
      (i64.store (i64.const 0x1_0000_2008) (i64.const 200))
      (call $stream.write (global.get $w) (i64.const 0x1_0000_2000) (i64.const 2))
      i64.const 0x20 ;; (2 << 4) | COMPLETED
      i64.ne
      if unreachable end

      (if (i64.ne (i64.load (i64.const 0x1_0000_1000)) (i64.const 100)) (then unreachable))
      (if (i64.ne (i64.load (i64.const 0x1_0000_1008)) (i64.const 200)) (then unreachable))

      ;; Nothing is written to the same location in the low 4GiB.
      (if (i64.ne (i64.load (i64.const 0x1000)) (i64.const 0)) (then unreachable))
    )

    (func (export "read") (param $ptr i64) (param $len i64)
      (drop (call $stream.read (global.get $r) (local.get $ptr) (local.get $len))))
    (func (export "write") (param $ptr i64) (param $len i64)
      (drop (call $stream.write (global.get $w) (local.get $ptr) (local.get $len))))
  )

  (core instance $i (instantiate $m
    (with "" (instance
      (export "memory" (memory $libc "memory"))
      (export "stream.new" (func $stream.new))
      (export "stream.read" (func $stream.read))
      (export "stream.write" (func $stream.write))
    ))
  ))

  (func (export "run") (canon lift (core func $i "run")))
  (func (export "read") (param "ptr" u64) (param "len" u64)
    (canon lift (core func $i "read")))
  (func (export "write") (param "ptr" u64) (param "len" u64)
    (canon lift (core func $i "write")))
)

(component instance $a1 $A)
(assert_return (invoke "run"))

;; The last 8 bytes of memory are in-bounds.
(component instance $a2 $A)
(assert_return (invoke "read" (u64.const 0x1_000f_fff8) (u64.const 1)))
(component instance $a3 $A)
(assert_return (invoke "write" (u64.const 0x1_000f_fff8) (u64.const 1)))

;; Pointers and lengths are never truncated to 32 bits before they're
;; bounds-checked.
(component instance $a4 $A)
(assert_trap (invoke "read" (u64.const 0x1_000f_fff8) (u64.const 2))
  "out of bounds")
(component instance $a5 $A)
(assert_trap (invoke "write" (u64.const 0x1_000f_fff8) (u64.const 2))
  "out of bounds")
(component instance $a6 $A)
(assert_trap (invoke "read" (u64.const 0x100_0000_1000) (u64.const 1))
  "out of bounds")
(component instance $a7 $A)
(assert_trap (invoke "write" (u64.const 0x100_0000_1000) (u64.const 1))
  "out of bounds")
(component instance $a8 $A)
(assert_trap (invoke "read" (u64.const 0xffff_ffff_ffff_fff8) (u64.const 1))
  "out of bounds")
(component instance $a9 $A)
(assert_trap (invoke "write" (u64.const 0xffff_ffff_ffff_fff8) (u64.const 2))
  "out of bounds")
(component instance $a10 $A)
(assert_trap (invoke "read" (u64.const 0x1_0000_1004) (u64.const 1))
  "not aligned")
(component instance $a11 $A)
(assert_trap (invoke "read" (u64.const 0x1_0000_1000) (u64.const 0x1_0000_0001))
  "stream read/write count too large")
(component instance $a12 $A)
(assert_trap (invoke "write" (u64.const 0x1_0000_1000) (u64.const 0x1_0000_0001))
  "stream read/write count too large")
(component instance $a13 $A)
(assert_trap (invoke "write" (u64.const 0x1_0000_1000) (u64.const 0xffff_ffff_ffff_ffff))
  "stream read/write count too large")

;; `stream<string>` from a 64-bit component to a 64-bit component.
(component
  (component $producer
    (core module $libc
      (memory (export "memory") i64 0x1_0010)
      (global $next (mut i64) (i64.const 0x100008000))
      (func (export "realloc") (param i64 i64 i64 i64) (result i64)
        (local $ret i64)
        (local.set $ret
          (i64.and
            (i64.add (global.get $next) (i64.sub (local.get 2) (i64.const 1)))
            (i64.sub (i64.const 0) (local.get 2))))
        (global.set $next (i64.add (local.get $ret) (local.get 3)))
        (local.get $ret)))
    (core instance $libc (instantiate $libc))
    (type $s (stream string))
    (core func $stream.new (canon stream.new $s))
    (core func $stream.write (canon stream.write $s async (memory (core memory $libc "memory"))))
    (core module $m
      (import "libc" "memory" (memory i64 0x1_0010))
      (import "" "stream.new" (func $stream.new (result i64)))
      (import "" "stream.write" (func $stream.write (param i32 i64 i64) (result i64)))

      (data (i64.const 0x100000100) "hello")
      (data (i64.const 0x100000110) "memory64!")

      (func (export "make") (result i32)
        (local $tmp i64)
        (local.set $tmp (call $stream.new))

        ;; Two `string` elements in this component's layout.
        (i64.store (i64.const 0x100000200) (i64.const 0x100000100))
        (i64.store (i64.const 0x100000208) (i64.const 5))
        (i64.store (i64.const 0x100000210) (i64.const 0x100000110))
        (i64.store (i64.const 0x100000218) (i64.const 9))

        (call $stream.write
          (i32.wrap_i64 (i64.shr_u (local.get $tmp) (i64.const 32)))
          (i64.const 0x100000200)
          (i64.const 2))
        i64.const 0xffff_ffff ;; BLOCKED
        i64.ne
        if unreachable end

        (i32.wrap_i64 (local.get $tmp)))
    )
    (core instance $i (instantiate $m
      (with "libc" (instance $libc))
      (with "" (instance
        (export "stream.new" (func $stream.new))
        (export "stream.write" (func $stream.write))
      ))
    ))
    (func (export "make") (result (stream string))
      (canon lift (core func $i "make")))
  )

  (component $consumer
    (import "make" (func $make (result (stream string))))
    (core module $libc
      (memory (export "memory") i64 0x1_0010)
      (global $next (mut i64) (i64.const 0x100008000))
      (func (export "realloc") (param i64 i64 i64 i64) (result i64)
        (local $ret i64)
        (local.set $ret
          (i64.and
            (i64.add (global.get $next) (i64.sub (local.get 2) (i64.const 1)))
            (i64.sub (i64.const 0) (local.get 2))))
        (global.set $next (i64.add (local.get $ret) (local.get 3)))
        (local.get $ret)))
    (core instance $libc (instantiate $libc))
    (type $s (stream string))
    (core func $make (canon lower (func $make)))
    (core func $stream.read
      (canon stream.read $s async
        (memory (core memory $libc "memory"))
        (realloc (core func $libc "realloc"))))
    (core module $m
      (import "libc" "memory" (memory i64 0x1_0010))
      (import "" "make" (func $make (result i32)))
      (import "" "stream.read" (func $stream.read (param i32 i64 i64) (result i64)))

      (func $check (param $elem i64) (param $len i64) (param $first i32) (param $last i32)
        (local $ptr i64)
        (local.set $ptr (i64.load (local.get $elem)))
        (if (i64.lt_u (local.get $ptr) (i64.const 0x100008000)) (then unreachable))
        (if (i64.ne (i64.load offset=8 (local.get $elem)) (local.get $len))
          (then unreachable))
        (if (i32.ne (i32.load8_u (local.get $ptr)) (local.get $first)) (then unreachable))
        (if (i32.ne
              (i32.load8_u
                (i64.sub (i64.add (local.get $ptr) (local.get $len)) (i64.const 1)))
              (local.get $last))
          (then unreachable)))

      (func (export "run")
        (call $stream.read (call $make) (i64.const 0x100000400) (i64.const 4))
        i64.const 0x20 ;; (2 << 4) | COMPLETED
        i64.ne
        if unreachable end

        ;; Two `string` elements in this component's layout.
        (call $check (i64.const 0x100000400) (i64.const 5) (i32.const 0x68) (i32.const 0x6f))
        (call $check (i64.const 0x100000410) (i64.const 9) (i32.const 0x6d) (i32.const 0x21))
      )
    )
    (core instance $i (instantiate $m
      (with "libc" (instance $libc))
      (with "" (instance
        (export "make" (func $make))
        (export "stream.read" (func $stream.read))
      ))
    ))
    (func (export "run") (canon lift (core func $i "run")))
  )

  (instance $producer (instantiate $producer))
  (instance $consumer (instantiate $consumer (with "make" (func $producer "make"))))
  (func (export "run") (alias export $consumer "run"))
)

(assert_return (invoke "run"))

;; `stream<string>` from a 64-bit component to a 32-bit component.
(component
  (component $producer
    (core module $libc
      (memory (export "memory") i64 0x1_0010)
      (global $next (mut i64) (i64.const 0x100008000))
      (func (export "realloc") (param i64 i64 i64 i64) (result i64)
        (local $ret i64)
        (local.set $ret
          (i64.and
            (i64.add (global.get $next) (i64.sub (local.get 2) (i64.const 1)))
            (i64.sub (i64.const 0) (local.get 2))))
        (global.set $next (i64.add (local.get $ret) (local.get 3)))
        (local.get $ret)))
    (core instance $libc (instantiate $libc))
    (type $s (stream string))
    (core func $stream.new (canon stream.new $s))
    (core func $stream.write (canon stream.write $s async (memory (core memory $libc "memory"))))
    (core module $m
      (import "libc" "memory" (memory i64 0x1_0010))
      (import "" "stream.new" (func $stream.new (result i64)))
      (import "" "stream.write" (func $stream.write (param i32 i64 i64) (result i64)))

      (data (i64.const 0x100000100) "hello")
      (data (i64.const 0x100000110) "memory64!")

      (func (export "make") (result i32)
        (local $tmp i64)
        (local.set $tmp (call $stream.new))

        ;; Two `string` elements in this component's layout.
        (i64.store (i64.const 0x100000200) (i64.const 0x100000100))
        (i64.store (i64.const 0x100000208) (i64.const 5))
        (i64.store (i64.const 0x100000210) (i64.const 0x100000110))
        (i64.store (i64.const 0x100000218) (i64.const 9))

        (call $stream.write
          (i32.wrap_i64 (i64.shr_u (local.get $tmp) (i64.const 32)))
          (i64.const 0x100000200)
          (i64.const 2))
        i64.const 0xffff_ffff ;; BLOCKED
        i64.ne
        if unreachable end

        (i32.wrap_i64 (local.get $tmp)))
    )
    (core instance $i (instantiate $m
      (with "libc" (instance $libc))
      (with "" (instance
        (export "stream.new" (func $stream.new))
        (export "stream.write" (func $stream.write))
      ))
    ))
    (func (export "make") (result (stream string))
      (canon lift (core func $i "make")))
  )

  (component $consumer
    (import "make" (func $make (result (stream string))))
    (core module $libc
      (memory (export "memory") 1)
      (global $next (mut i32) (i32.const 0x8000))
      (func (export "realloc") (param i32 i32 i32 i32) (result i32)
        (local $ret i32)
        (local.set $ret
          (i32.and
            (i32.add (global.get $next) (i32.sub (local.get 2) (i32.const 1)))
            (i32.sub (i32.const 0) (local.get 2))))
        (global.set $next (i32.add (local.get $ret) (local.get 3)))
        (local.get $ret)))
    (core instance $libc (instantiate $libc))
    (type $s (stream string))
    (core func $make (canon lower (func $make)))
    (core func $stream.read
      (canon stream.read $s async
        (memory (core memory $libc "memory"))
        (realloc (core func $libc "realloc"))))
    (core module $m
      (import "libc" "memory" (memory 1))
      (import "" "make" (func $make (result i32)))
      (import "" "stream.read" (func $stream.read (param i32 i32 i32) (result i32)))

      (func $check (param $elem i32) (param $len i32) (param $first i32) (param $last i32)
        (local $ptr i32)
        (local.set $ptr (i32.load (local.get $elem)))
        (if (i32.lt_u (local.get $ptr) (i32.const 0x8000)) (then unreachable))
        (if (i32.ne (i32.load offset=4 (local.get $elem)) (local.get $len))
          (then unreachable))
        (if (i32.ne (i32.load8_u (local.get $ptr)) (local.get $first)) (then unreachable))
        (if (i32.ne
              (i32.load8_u
                (i32.sub (i32.add (local.get $ptr) (local.get $len)) (i32.const 1)))
              (local.get $last))
          (then unreachable)))

      (func (export "run")
        (call $stream.read (call $make) (i32.const 0x400) (i32.const 4))
        i32.const 0x20 ;; (2 << 4) | COMPLETED
        i32.ne
        if unreachable end

        ;; Two `string` elements in this component's layout.
        (call $check (i32.const 0x400) (i32.const 5) (i32.const 0x68) (i32.const 0x6f))
        (call $check (i32.const 0x408) (i32.const 9) (i32.const 0x6d) (i32.const 0x21))
      )
    )
    (core instance $i (instantiate $m
      (with "libc" (instance $libc))
      (with "" (instance
        (export "make" (func $make))
        (export "stream.read" (func $stream.read))
      ))
    ))
    (func (export "run") (canon lift (core func $i "run")))
  )

  (instance $producer (instantiate $producer))
  (instance $consumer (instantiate $consumer (with "make" (func $producer "make"))))
  (func (export "run") (alias export $consumer "run"))
)

(assert_return (invoke "run"))

;; `stream<string>` from a 32-bit component to a 64-bit component.
(component
  (component $producer
    (core module $libc
      (memory (export "memory") 1)
      (global $next (mut i32) (i32.const 0x8000))
      (func (export "realloc") (param i32 i32 i32 i32) (result i32)
        (local $ret i32)
        (local.set $ret
          (i32.and
            (i32.add (global.get $next) (i32.sub (local.get 2) (i32.const 1)))
            (i32.sub (i32.const 0) (local.get 2))))
        (global.set $next (i32.add (local.get $ret) (local.get 3)))
        (local.get $ret)))
    (core instance $libc (instantiate $libc))
    (type $s (stream string))
    (core func $stream.new (canon stream.new $s))
    (core func $stream.write (canon stream.write $s async (memory (core memory $libc "memory"))))
    (core module $m
      (import "libc" "memory" (memory 1))
      (import "" "stream.new" (func $stream.new (result i64)))
      (import "" "stream.write" (func $stream.write (param i32 i32 i32) (result i32)))

      (data (i32.const 0x100) "hello")
      (data (i32.const 0x110) "memory64!")

      (func (export "make") (result i32)
        (local $tmp i64)
        (local.set $tmp (call $stream.new))

        ;; Two `string` elements in this component's layout.
        (i32.store (i32.const 0x200) (i32.const 0x100))
        (i32.store (i32.const 0x204) (i32.const 5))
        (i32.store (i32.const 0x208) (i32.const 0x110))
        (i32.store (i32.const 0x20c) (i32.const 9))

        (call $stream.write
          (i32.wrap_i64 (i64.shr_u (local.get $tmp) (i64.const 32)))
          (i32.const 0x200)
          (i32.const 2))
        i32.const -1 ;; BLOCKED
        i32.ne
        if unreachable end

        (i32.wrap_i64 (local.get $tmp)))
    )
    (core instance $i (instantiate $m
      (with "libc" (instance $libc))
      (with "" (instance
        (export "stream.new" (func $stream.new))
        (export "stream.write" (func $stream.write))
      ))
    ))
    (func (export "make") (result (stream string))
      (canon lift (core func $i "make")))
  )

  (component $consumer
    (import "make" (func $make (result (stream string))))
    (core module $libc
      (memory (export "memory") i64 0x1_0010)
      (global $next (mut i64) (i64.const 0x100008000))
      (func (export "realloc") (param i64 i64 i64 i64) (result i64)
        (local $ret i64)
        (local.set $ret
          (i64.and
            (i64.add (global.get $next) (i64.sub (local.get 2) (i64.const 1)))
            (i64.sub (i64.const 0) (local.get 2))))
        (global.set $next (i64.add (local.get $ret) (local.get 3)))
        (local.get $ret)))
    (core instance $libc (instantiate $libc))
    (type $s (stream string))
    (core func $make (canon lower (func $make)))
    (core func $stream.read
      (canon stream.read $s async
        (memory (core memory $libc "memory"))
        (realloc (core func $libc "realloc"))))
    (core module $m
      (import "libc" "memory" (memory i64 0x1_0010))
      (import "" "make" (func $make (result i32)))
      (import "" "stream.read" (func $stream.read (param i32 i64 i64) (result i64)))

      (func $check (param $elem i64) (param $len i64) (param $first i32) (param $last i32)
        (local $ptr i64)
        (local.set $ptr (i64.load (local.get $elem)))
        (if (i64.lt_u (local.get $ptr) (i64.const 0x100008000)) (then unreachable))
        (if (i64.ne (i64.load offset=8 (local.get $elem)) (local.get $len))
          (then unreachable))
        (if (i32.ne (i32.load8_u (local.get $ptr)) (local.get $first)) (then unreachable))
        (if (i32.ne
              (i32.load8_u
                (i64.sub (i64.add (local.get $ptr) (local.get $len)) (i64.const 1)))
              (local.get $last))
          (then unreachable)))

      (func (export "run")
        (call $stream.read (call $make) (i64.const 0x100000400) (i64.const 4))
        i64.const 0x20 ;; (2 << 4) | COMPLETED
        i64.ne
        if unreachable end

        ;; Two `string` elements in this component's layout.
        (call $check (i64.const 0x100000400) (i64.const 5) (i32.const 0x68) (i32.const 0x6f))
        (call $check (i64.const 0x100000410) (i64.const 9) (i32.const 0x6d) (i32.const 0x21))
      )
    )
    (core instance $i (instantiate $m
      (with "libc" (instance $libc))
      (with "" (instance
        (export "make" (func $make))
        (export "stream.read" (func $stream.read))
      ))
    ))
    (func (export "run") (canon lift (core func $i "run")))
  )

  (instance $producer (instantiate $producer))
  (instance $consumer (instantiate $consumer (with "make" (func $producer "make"))))
  (func (export "run") (alias export $consumer "run"))
)

(assert_return (invoke "run"))

;; `future<u64>` within a single component and a 64-bit memory.
(component
  (core module $libc (memory (export "memory") i64 0x1_0010))
  (core instance $libc (instantiate $libc))

  (type $f (future u64))
  (core func $future.new (canon future.new $f))
  (core func $future.read (canon future.read $f async (memory (core memory $libc "memory"))))
  (core func $future.write (canon future.write $f async (memory (core memory $libc "memory"))))

  (core module $m
    (import "" "memory" (memory i64 0x1_0010))
    (import "" "future.new" (func $future.new (result i64)))
    (import "" "future.read" (func $future.read (param i32 i64) (result i32)))
    (import "" "future.write" (func $future.write (param i32 i64) (result i32)))

    (func (export "run")
      (local $tmp i64)
      (local.set $tmp (call $future.new))

      (call $future.read (i32.wrap_i64 (local.get $tmp)) (i64.const 0x1_0000_1000))
      i32.const -1 ;; BLOCKED
      i32.ne
      if unreachable end

      (i64.store (i64.const 0x1_0000_2000) (i64.const 0x1234_5678_9abc_def0))
      (call $future.write
        (i32.wrap_i64 (i64.shr_u (local.get $tmp) (i64.const 32)))
        (i64.const 0x1_0000_2000))
      i32.const 0 ;; COMPLETED
      i32.ne
      if unreachable end

      (if (i64.ne (i64.load (i64.const 0x1_0000_1000)) (i64.const 0x1234_5678_9abc_def0))
        (then unreachable))
    )

    (func (export "read-oob")
      (drop (call $future.read
        (i32.wrap_i64 (call $future.new))
        (i64.const 0x100_0000_1000))))
  )

  (core instance $i (instantiate $m
    (with "" (instance
      (export "memory" (memory $libc "memory"))
      (export "future.new" (func $future.new))
      (export "future.read" (func $future.read))
      (export "future.write" (func $future.write))
    ))
  ))

  (func (export "run") (canon lift (core func $i "run")))
  (func (export "read-oob") (canon lift (core func $i "read-oob")))
)

(assert_return (invoke "run"))
(assert_trap (invoke "read-oob") "out of bounds")

;; `waitable-set.poll` writes its two `i32` payload values through a 64-bit
;; pointer.
(component definition $B
  (core module $libc (memory (export "memory") i64 0x1_0010))
  (core instance $libc (instantiate $libc))

  (core func $waitable-set.new (canon waitable-set.new))
  (core func $waitable-set.poll (canon waitable-set.poll (memory (core memory $libc "memory"))))

  (core module $m
    (import "" "memory" (memory i64 0x1_0010))
    (import "" "waitable-set.new" (func $waitable-set.new (result i32)))
    (import "" "waitable-set.poll" (func $waitable-set.poll (param i32 i64) (result i32)))

    (func (export "poll") (param $ptr i64) (result i32)
      (i64.store (local.get $ptr) (i64.const -1))
      (call $waitable-set.poll (call $waitable-set.new) (local.get $ptr))
      ;; EVENT_NONE has a payload of two zeros
      (if (i64.ne (i64.load (local.get $ptr)) (i64.const 0)) (then unreachable))
    )
    (func (export "poll-raw") (param $ptr i64) (result i32)
      (call $waitable-set.poll (call $waitable-set.new) (local.get $ptr)))
  )

  (core instance $i (instantiate $m
    (with "" (instance
      (export "memory" (memory $libc "memory"))
      (export "waitable-set.new" (func $waitable-set.new))
      (export "waitable-set.poll" (func $waitable-set.poll))
    ))
  ))

  (func (export "poll") (param "ptr" u64) (result u32)
    (canon lift (core func $i "poll")))
  (func (export "poll-raw") (param "ptr" u64) (result u32)
    (canon lift (core func $i "poll-raw")))
)

(component instance $b1 $B)
(assert_return (invoke "poll" (u64.const 0x1_0000_1000)) (u32.const 0))
(assert_return (invoke "poll" (u64.const 0x1_000f_fff8)) (u32.const 0))
(assert_trap (invoke "poll-raw" (u64.const 0x1_000f_fffc)) "out of bounds")
(component instance $b2 $B)
(assert_trap (invoke "poll-raw" (u64.const 0x100_0000_1000)) "out of bounds")
(component instance $b3 $B)
(assert_trap (invoke "poll-raw" (u64.const 0xffff_ffff_ffff_fffc)) "pointer size overflow")
(component instance $b4 $B)
(assert_trap (invoke "poll-raw" (u64.const 0x1_0000_1002)) "not aligned")

;; `error-context.new` and `error-context.debug-message` with a 64-bit memory.
(component definition $C
  (core module $libc
      (memory (export "memory") i64 0x1_0010)
      (global $next (mut i64) (i64.const 0x100008000))
      (func (export "realloc") (param i64 i64 i64 i64) (result i64)
        (local $ret i64)
        (local.set $ret
          (i64.and
            (i64.add (global.get $next) (i64.sub (local.get 2) (i64.const 1)))
            (i64.sub (i64.const 0) (local.get 2))))
        (global.set $next (i64.add (local.get $ret) (local.get 3)))
        (local.get $ret)))
    (core instance $libc (instantiate $libc))

  (core func $error-context.new
    (canon error-context.new (memory (core memory $libc "memory"))))
  (core func $error-context.debug-message
    (canon error-context.debug-message
      (memory (core memory $libc "memory"))
      (realloc (core func $libc "realloc"))))
  (core func $error-context.drop (canon error-context.drop))

  (core module $m
    (import "libc" "memory" (memory i64 0x1_0010))
    (import "" "error-context.new" (func $error-context.new (param i64 i64) (result i32)))
    (import "" "error-context.debug-message" (func $error-context.debug-message (param i32 i64)))
    (import "" "error-context.drop" (func $error-context.drop (param i32)))

    (data (i64.const 0x1_0000_0100) "oh no")

    (func (export "run") (param $dst i64)
      (local $handle i32)
      (local $ptr i64)
      (local $len i64)
      (local.set $handle
        (call $error-context.new (i64.const 0x1_0000_0100) (i64.const 5)))
      (call $error-context.debug-message (local.get $handle) (local.get $dst))
      (call $error-context.drop (local.get $handle))

      ;; The debug message is a `string` in the 64-bit layout, and it's either
      ;; empty or what was provided above.
      (local.set $ptr (i64.load (local.get $dst)))
      (local.set $len (i64.load offset=8 (local.get $dst)))
      (if (i64.ne (local.get $len) (i64.const 0))
        (then
          (if (i64.ne (local.get $len) (i64.const 5)) (then unreachable))
          (if (i64.lt_u (local.get $ptr) (i64.const 0x1_0000_8000)) (then unreachable))
          (if (i32.ne (i32.load (local.get $ptr)) (i32.const 0x6e20686f)) (then unreachable))
          (if (i32.ne (i32.load8_u offset=4 (local.get $ptr)) (i32.const 0x6f))
            (then unreachable))))
    )

    (func (export "new") (param $ptr i64) (param $len i64)
      (call $error-context.drop
        (call $error-context.new (local.get $ptr) (local.get $len))))
  )

  (core instance $i (instantiate $m
    (with "libc" (instance $libc))
    (with "" (instance
      (export "error-context.new" (func $error-context.new))
      (export "error-context.debug-message" (func $error-context.debug-message))
      (export "error-context.drop" (func $error-context.drop))
    ))
  ))

  (func (export "run") (param "dst" u64) (canon lift (core func $i "run")))
  (func (export "new") (param "ptr" u64) (param "len" u64)
    (canon lift (core func $i "new")))
)

(component instance $c1 $C)
(assert_return (invoke "run" (u64.const 0x1_0000_1000)))
(assert_return (invoke "run" (u64.const 0x1_000f_fff0)))
(assert_return (invoke "new" (u64.const 0x1_000f_fffb) (u64.const 5)))
(assert_trap (invoke "run" (u64.const 0x1_000f_fff8))
  "invalid debug message pointer: out of bounds")
(component instance $c2 $C)
(assert_trap (invoke "run" (u64.const 0x1_0000_1004))
  "invalid debug message pointer: not aligned")
(component instance $c3 $C)
(assert_trap (invoke "run" (u64.const 0x100_0000_1000))
  "invalid debug message pointer: out of bounds")
(component instance $c4 $C)
(assert_trap (invoke "run" (u64.const 0xffff_ffff_ffff_fff0))
  "invalid debug message pointer: out of bounds")
(component instance $c5 $C)
(assert_trap (invoke "new" (u64.const 0x1_000f_fffc) (u64.const 5))
  "out of bounds")
(component instance $c6 $C)
(assert_trap (invoke "new" (u64.const 0x100_0000_0100) (u64.const 5))
  "out of bounds")
(component instance $c7 $C)
(assert_trap (invoke "new" (u64.const 0x1_0000_0100) (u64.const 0x1_0000_0005))
  "out of bounds")

;; An async-lowered import in a 64-bit component calling an async-lifted
;; export of a 64-bit component.
(component
  (component $lifter
    (core module $libc
      (memory (export "memory") i64 0x1_0010)
      (global $next (mut i64) (i64.const 0x100008000))
      (func (export "realloc") (param i64 i64 i64 i64) (result i64)
        (local $ret i64)
        (local.set $ret
          (i64.and
            (i64.add (global.get $next) (i64.sub (local.get 2) (i64.const 1)))
            (i64.sub (i64.const 0) (local.get 2))))
        (global.set $next (i64.add (local.get $ret) (local.get 3)))
        (local.get $ret)))
    (core instance $libc (instantiate $libc))
    (core func $task.return
      (canon task.return (result string) (memory (core memory $libc "memory"))))
    (core module $m
      (import "" "task.return" (func $task.return (param i64 i64)))
      (func (export "callback") (param i32 i32 i32) (result i32) unreachable)
      (func (export "foo") (param $ptr i64) (param $len i64) (result i32)
        (if (i64.lt_u (local.get $ptr) (i64.const 0x1_0000_8000)) (then unreachable))
        (call $task.return (local.get $ptr) (local.get $len))
        i32.const 0 ;; EXIT
      )
    )
    (core instance $i (instantiate $m
      (with "" (instance (export "task.return" (func $task.return))))
    ))
    (func (export "foo") async (param "s" string) (result string)
      (canon lift (core func $i "foo") async (callback (core func $i "callback"))
        (memory (core memory $libc "memory"))
        (realloc (core func $libc "realloc"))))
  )

  (component $lowerer
    (import "foo" (func $foo async (param "s" string) (result string)))
    (core module $libc
      (memory (export "memory") i64 0x1_0010)
      (global $next (mut i64) (i64.const 0x100008000))
      (func (export "realloc") (param i64 i64 i64 i64) (result i64)
        (local $ret i64)
        (local.set $ret
          (i64.and
            (i64.add (global.get $next) (i64.sub (local.get 2) (i64.const 1)))
            (i64.sub (i64.const 0) (local.get 2))))
        (global.set $next (i64.add (local.get $ret) (local.get 3)))
        (local.get $ret)))
    (core instance $libc (instantiate $libc))
    (core func $foo
      (canon lower (func $foo) async
        (memory (core memory $libc "memory"))
        (realloc (core func $libc "realloc"))))
    (core module $m
      (import "libc" "memory" (memory i64 0x1_0010))
      (import "" "foo" (func $foo (param i64 i64 i64) (result i32)))

      (data (i64.const 0x100000100) "hello")

      (func (export "run")
        (local $ptr i64)
        (call $foo (i64.const 0x100000100) (i64.const 5) (i64.const 0x100000300))
        i32.const 2 ;; RETURNED
        i32.ne
        if unreachable end

        ;; The result is a `string` in this component's layout.
        (local.set $ptr (i64.load (i64.const 0x100000300)))
        (if (i64.lt_u (local.get $ptr) (i64.const 0x100008000)) (then unreachable))
        (if (i64.ne (i64.load offset=8 (i64.const 0x100000300)) (i64.const 5)) (then unreachable))
        (if (i32.ne (i32.load (local.get $ptr)) (i32.const 0x6c6c6568)) (then unreachable))
        (if (i32.ne (i32.load8_u offset=4 (local.get $ptr)) (i32.const 0x6f)) (then unreachable))
      )
    )
    (core instance $i (instantiate $m
      (with "libc" (instance $libc))
      (with "" (instance (export "foo" (func $foo))))
    ))
    (func (export "run") (canon lift (core func $i "run")))
  )

  (instance $lifter (instantiate $lifter))
  (instance $lowerer (instantiate $lowerer (with "foo" (func $lifter "foo"))))
  (func (export "run") (alias export $lowerer "run"))
)

(assert_return (invoke "run"))

;; An async-lowered import in a 64-bit component calling an async-lifted
;; export of a 32-bit component.
(component
  (component $lifter
    (core module $libc
      (memory (export "memory") 1)
      (global $next (mut i32) (i32.const 0x8000))
      (func (export "realloc") (param i32 i32 i32 i32) (result i32)
        (local $ret i32)
        (local.set $ret
          (i32.and
            (i32.add (global.get $next) (i32.sub (local.get 2) (i32.const 1)))
            (i32.sub (i32.const 0) (local.get 2))))
        (global.set $next (i32.add (local.get $ret) (local.get 3)))
        (local.get $ret)))
    (core instance $libc (instantiate $libc))
    (core func $task.return
      (canon task.return (result string) (memory (core memory $libc "memory"))))
    (core module $m
      (import "" "task.return" (func $task.return (param i32 i32)))
      (func (export "callback") (param i32 i32 i32) (result i32) unreachable)
      (func (export "foo") (param $ptr i32) (param $len i32) (result i32)
        (call $task.return (local.get $ptr) (local.get $len))
        i32.const 0 ;; EXIT
      )
    )
    (core instance $i (instantiate $m
      (with "" (instance (export "task.return" (func $task.return))))
    ))
    (func (export "foo") async (param "s" string) (result string)
      (canon lift (core func $i "foo") async (callback (core func $i "callback"))
        (memory (core memory $libc "memory"))
        (realloc (core func $libc "realloc"))))
  )

  (component $lowerer
    (import "foo" (func $foo async (param "s" string) (result string)))
    (core module $libc
      (memory (export "memory") i64 0x1_0010)
      (global $next (mut i64) (i64.const 0x100008000))
      (func (export "realloc") (param i64 i64 i64 i64) (result i64)
        (local $ret i64)
        (local.set $ret
          (i64.and
            (i64.add (global.get $next) (i64.sub (local.get 2) (i64.const 1)))
            (i64.sub (i64.const 0) (local.get 2))))
        (global.set $next (i64.add (local.get $ret) (local.get 3)))
        (local.get $ret)))
    (core instance $libc (instantiate $libc))
    (core func $foo
      (canon lower (func $foo) async
        (memory (core memory $libc "memory"))
        (realloc (core func $libc "realloc"))))
    (core module $m
      (import "libc" "memory" (memory i64 0x1_0010))
      (import "" "foo" (func $foo (param i64 i64 i64) (result i32)))

      (data (i64.const 0x100000100) "hello")

      (func (export "run")
        (local $ptr i64)
        (call $foo (i64.const 0x100000100) (i64.const 5) (i64.const 0x100000300))
        i32.const 2 ;; RETURNED
        i32.ne
        if unreachable end

        ;; The result is a `string` in this component's layout.
        (local.set $ptr (i64.load (i64.const 0x100000300)))
        (if (i64.lt_u (local.get $ptr) (i64.const 0x100008000)) (then unreachable))
        (if (i64.ne (i64.load offset=8 (i64.const 0x100000300)) (i64.const 5)) (then unreachable))
        (if (i32.ne (i32.load (local.get $ptr)) (i32.const 0x6c6c6568)) (then unreachable))
        (if (i32.ne (i32.load8_u offset=4 (local.get $ptr)) (i32.const 0x6f)) (then unreachable))
      )
    )
    (core instance $i (instantiate $m
      (with "libc" (instance $libc))
      (with "" (instance (export "foo" (func $foo))))
    ))
    (func (export "run") (canon lift (core func $i "run")))
  )

  (instance $lifter (instantiate $lifter))
  (instance $lowerer (instantiate $lowerer (with "foo" (func $lifter "foo"))))
  (func (export "run") (alias export $lowerer "run"))
)

(assert_return (invoke "run"))

;; An async-lowered import in a 32-bit component calling an async-lifted
;; export of a 64-bit component.
(component
  (component $lifter
    (core module $libc
      (memory (export "memory") i64 0x1_0010)
      (global $next (mut i64) (i64.const 0x100008000))
      (func (export "realloc") (param i64 i64 i64 i64) (result i64)
        (local $ret i64)
        (local.set $ret
          (i64.and
            (i64.add (global.get $next) (i64.sub (local.get 2) (i64.const 1)))
            (i64.sub (i64.const 0) (local.get 2))))
        (global.set $next (i64.add (local.get $ret) (local.get 3)))
        (local.get $ret)))
    (core instance $libc (instantiate $libc))
    (core func $task.return
      (canon task.return (result string) (memory (core memory $libc "memory"))))
    (core module $m
      (import "" "task.return" (func $task.return (param i64 i64)))
      (func (export "callback") (param i32 i32 i32) (result i32) unreachable)
      (func (export "foo") (param $ptr i64) (param $len i64) (result i32)
        (if (i64.lt_u (local.get $ptr) (i64.const 0x1_0000_8000)) (then unreachable))
        (call $task.return (local.get $ptr) (local.get $len))
        i32.const 0 ;; EXIT
      )
    )
    (core instance $i (instantiate $m
      (with "" (instance (export "task.return" (func $task.return))))
    ))
    (func (export "foo") async (param "s" string) (result string)
      (canon lift (core func $i "foo") async (callback (core func $i "callback"))
        (memory (core memory $libc "memory"))
        (realloc (core func $libc "realloc"))))
  )

  (component $lowerer
    (import "foo" (func $foo async (param "s" string) (result string)))
    (core module $libc
      (memory (export "memory") 1)
      (global $next (mut i32) (i32.const 0x8000))
      (func (export "realloc") (param i32 i32 i32 i32) (result i32)
        (local $ret i32)
        (local.set $ret
          (i32.and
            (i32.add (global.get $next) (i32.sub (local.get 2) (i32.const 1)))
            (i32.sub (i32.const 0) (local.get 2))))
        (global.set $next (i32.add (local.get $ret) (local.get 3)))
        (local.get $ret)))
    (core instance $libc (instantiate $libc))
    (core func $foo
      (canon lower (func $foo) async
        (memory (core memory $libc "memory"))
        (realloc (core func $libc "realloc"))))
    (core module $m
      (import "libc" "memory" (memory 1))
      (import "" "foo" (func $foo (param i32 i32 i32) (result i32)))

      (data (i32.const 0x100) "hello")

      (func (export "run")
        (local $ptr i32)
        (call $foo (i32.const 0x100) (i32.const 5) (i32.const 0x300))
        i32.const 2 ;; RETURNED
        i32.ne
        if unreachable end

        ;; The result is a `string` in this component's layout.
        (local.set $ptr (i32.load (i32.const 0x300)))
        (if (i32.lt_u (local.get $ptr) (i32.const 0x8000)) (then unreachable))
        (if (i32.ne (i32.load offset=4 (i32.const 0x300)) (i32.const 5)) (then unreachable))
        (if (i32.ne (i32.load (local.get $ptr)) (i32.const 0x6c6c6568)) (then unreachable))
        (if (i32.ne (i32.load8_u offset=4 (local.get $ptr)) (i32.const 0x6f)) (then unreachable))
      )
    )
    (core instance $i (instantiate $m
      (with "libc" (instance $libc))
      (with "" (instance (export "foo" (func $foo))))
    ))
    (func (export "run") (canon lift (core func $i "run")))
  )

  (instance $lifter (instantiate $lifter))
  (instance $lowerer (instantiate $lowerer (with "foo" (func $lifter "foo"))))
  (func (export "run") (alias export $lowerer "run"))
)

(assert_return (invoke "run"))

;; An async-lowered import in a 64-bit component calling an async-lifted
;; export of a 32-bit component, with a return pointer that is out of bounds.
(component
  (component $lifter
    (core module $libc
      (memory (export "memory") 1)
      (global $next (mut i32) (i32.const 0x8000))
      (func (export "realloc") (param i32 i32 i32 i32) (result i32)
        (local $ret i32)
        (local.set $ret
          (i32.and
            (i32.add (global.get $next) (i32.sub (local.get 2) (i32.const 1)))
            (i32.sub (i32.const 0) (local.get 2))))
        (global.set $next (i32.add (local.get $ret) (local.get 3)))
        (local.get $ret)))
    (core instance $libc (instantiate $libc))
    (core func $task.return
      (canon task.return (result string) (memory (core memory $libc "memory"))))
    (core module $m
      (import "" "task.return" (func $task.return (param i32 i32)))
      (func (export "callback") (param i32 i32 i32) (result i32) unreachable)
      (func (export "foo") (param $ptr i32) (param $len i32) (result i32)
        (call $task.return (local.get $ptr) (local.get $len))
        i32.const 0 ;; EXIT
      )
    )
    (core instance $i (instantiate $m
      (with "" (instance (export "task.return" (func $task.return))))
    ))
    (func (export "foo") async (param "s" string) (result string)
      (canon lift (core func $i "foo") async (callback (core func $i "callback"))
        (memory (core memory $libc "memory"))
        (realloc (core func $libc "realloc"))))
  )

  (component $lowerer
    (import "foo" (func $foo async (param "s" string) (result string)))
    (core module $libc
      (memory (export "memory") i64 0x1_0010)
      (global $next (mut i64) (i64.const 0x100008000))
      (func (export "realloc") (param i64 i64 i64 i64) (result i64)
        (local $ret i64)
        (local.set $ret
          (i64.and
            (i64.add (global.get $next) (i64.sub (local.get 2) (i64.const 1)))
            (i64.sub (i64.const 0) (local.get 2))))
        (global.set $next (i64.add (local.get $ret) (local.get 3)))
        (local.get $ret)))
    (core instance $libc (instantiate $libc))
    (core func $foo
      (canon lower (func $foo) async
        (memory (core memory $libc "memory"))
        (realloc (core func $libc "realloc"))))
    (core module $m
      (import "libc" "memory" (memory i64 0x1_0010))
      (import "" "foo" (func $foo (param i64 i64 i64) (result i32)))

      (data (i64.const 0x100000100) "hello")

      (func (export "run")
        (local $ptr i64)
        (call $foo (i64.const 0x100000100) (i64.const 5) (i64.const 0x100_0000_0300))
        i32.const 2 ;; RETURNED
        i32.ne
        if unreachable end
      )
    )
    (core instance $i (instantiate $m
      (with "libc" (instance $libc))
      (with "" (instance (export "foo" (func $foo))))
    ))
    (func (export "run") (canon lift (core func $i "run")))
  )

  (instance $lifter (instantiate $lifter))
  (instance $lowerer (instantiate $lowerer (with "foo" (func $lifter "foo"))))
  (func (export "run") (alias export $lowerer "run"))
)

(assert_trap (invoke "run") "out of bounds")

;; An async-lowered import in a 64-bit component calling an async-lifted
;; export of a 64-bit component, with a return pointer that is out of bounds.
(component
  (component $lifter
    (core module $libc
      (memory (export "memory") i64 0x1_0010)
      (global $next (mut i64) (i64.const 0x100008000))
      (func (export "realloc") (param i64 i64 i64 i64) (result i64)
        (local $ret i64)
        (local.set $ret
          (i64.and
            (i64.add (global.get $next) (i64.sub (local.get 2) (i64.const 1)))
            (i64.sub (i64.const 0) (local.get 2))))
        (global.set $next (i64.add (local.get $ret) (local.get 3)))
        (local.get $ret)))
    (core instance $libc (instantiate $libc))
    (core func $task.return
      (canon task.return (result string) (memory (core memory $libc "memory"))))
    (core module $m
      (import "" "task.return" (func $task.return (param i64 i64)))
      (func (export "callback") (param i32 i32 i32) (result i32) unreachable)
      (func (export "foo") (param $ptr i64) (param $len i64) (result i32)
        (if (i64.lt_u (local.get $ptr) (i64.const 0x1_0000_8000)) (then unreachable))
        (call $task.return (local.get $ptr) (local.get $len))
        i32.const 0 ;; EXIT
      )
    )
    (core instance $i (instantiate $m
      (with "" (instance (export "task.return" (func $task.return))))
    ))
    (func (export "foo") async (param "s" string) (result string)
      (canon lift (core func $i "foo") async (callback (core func $i "callback"))
        (memory (core memory $libc "memory"))
        (realloc (core func $libc "realloc"))))
  )

  (component $lowerer
    (import "foo" (func $foo async (param "s" string) (result string)))
    (core module $libc
      (memory (export "memory") i64 0x1_0010)
      (global $next (mut i64) (i64.const 0x100008000))
      (func (export "realloc") (param i64 i64 i64 i64) (result i64)
        (local $ret i64)
        (local.set $ret
          (i64.and
            (i64.add (global.get $next) (i64.sub (local.get 2) (i64.const 1)))
            (i64.sub (i64.const 0) (local.get 2))))
        (global.set $next (i64.add (local.get $ret) (local.get 3)))
        (local.get $ret)))
    (core instance $libc (instantiate $libc))
    (core func $foo
      (canon lower (func $foo) async
        (memory (core memory $libc "memory"))
        (realloc (core func $libc "realloc"))))
    (core module $m
      (import "libc" "memory" (memory i64 0x1_0010))
      (import "" "foo" (func $foo (param i64 i64 i64) (result i32)))

      (data (i64.const 0x100000100) "hello")

      (func (export "run")
        (local $ptr i64)
        (call $foo (i64.const 0x100000100) (i64.const 5) (i64.const 0x1_000f_fff8))
        i32.const 2 ;; RETURNED
        i32.ne
        if unreachable end
      )
    )
    (core instance $i (instantiate $m
      (with "libc" (instance $libc))
      (with "" (instance (export "foo" (func $foo))))
    ))
    (func (export "run") (canon lift (core func $i "run")))
  )

  (instance $lifter (instantiate $lifter))
  (instance $lowerer (instantiate $lowerer (with "foo" (func $lifter "foo"))))
  (func (export "run") (alias export $lowerer "run"))
)

(assert_trap (invoke "run") "out of bounds")

;; The host lifts the result of `task.return` out of a 64-bit memory. Nine
;; strings exceed the limit of flat values so they're passed through memory.
(component
  (core module $libc
      (memory (export "memory") i64 0x1_0010)
      (global $next (mut i64) (i64.const 0x100008000))
      (func (export "realloc") (param i64 i64 i64 i64) (result i64)
        (local $ret i64)
        (local.set $ret
          (i64.and
            (i64.add (global.get $next) (i64.sub (local.get 2) (i64.const 1)))
            (i64.sub (i64.const 0) (local.get 2))))
        (global.set $next (i64.add (local.get $ret) (local.get 3)))
        (local.get $ret)))
    (core instance $libc (instantiate $libc))
  (core func $task.return
    (canon task.return (result (tuple string string string string string string string string string)) (memory (core memory $libc "memory"))))
  (core module $m
    (import "libc" "memory" (memory i64 0x1_0010))
    (import "" "task.return" (func $task.return (param i64)))
    (func (export "callback") (param i32 i32 i32) (result i32) unreachable)
    (func (export "foo") (param $ptr i64) (param $len i64) (result i32)
      (local $i i64)
      (if (i64.lt_u (local.get $ptr) (i64.const 0x1_0000_8000)) (then unreachable))

      ;; Each `string` is 16 bytes in a 64-bit memory, and the `i`th string
      ;; returned here is the first `i` bytes of the input.
      (loop $l
        (i64.store
          (i64.add (i64.const 0x1_0000_0200) (i64.mul (local.get $i) (i64.const 16)))
          (local.get $ptr))
        (i64.store
          (i64.add (i64.const 0x1_0000_0208) (i64.mul (local.get $i) (i64.const 16)))
          (local.get $i))
        (local.set $i (i64.add (local.get $i) (i64.const 1)))
        (br_if $l (i64.lt_u (local.get $i) (i64.const 9))))
      (call $task.return (i64.const 0x1_0000_0200))
      i32.const 0 ;; EXIT
    )
  )
  (core instance $i (instantiate $m
    (with "libc" (instance $libc))
    (with "" (instance (export "task.return" (func $task.return))))
  ))
  (func (export "foo") async (param "s" string) (result (tuple string string string string string string string string string))
    (canon lift (core func $i "foo") async (callback (core func $i "callback"))
      (memory (core memory $libc "memory"))
      (realloc (core func $libc "realloc"))))
)

(assert_return (invoke "foo" (str.const "memory64"))
  (tuple.const
    (str.const "") (str.const "m") (str.const "me") (str.const "mem")
    (str.const "memo") (str.const "memor") (str.const "memory")
    (str.const "memory6") (str.const "memory64")))
