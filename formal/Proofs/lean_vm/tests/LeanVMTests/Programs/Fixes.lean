import LeanVMTests.Programs.Support

/-!
# Main's front-end fixes, as test programs

The programs of the Rust compiler's tests of its fixes since the Lean DSL branch left `main`
(`crates/zkdsl_compiler/tests/suite/{miscompiles,layout}.rs` at leanVM `a60d88cadb`), written with
the builder: a fused `match`'s selector before its shared arguments (#904), a `HeapBuf` after a
branch or a call (29483d69b2, and the placement rules of `lower/hoist.rs`), and the copy removal
across branches and arms (#847). `crates/zkdsl/tests/suite/fixes.rs` runs each, as the back end
compiles it, on the Rust executor; `LeanVMTests.Programs.FixesRun` runs each on the interpreter;
`LeanVMTests.Compiler.Hoist` checks where the back end puts the reservations and what it rejects.
`+` on words is `XOR`, and `g = 2`.
-/

namespace LeanVMTests.Programs.Fixes

open LeanVM.Parameters LeanVM.Core LeanVM.Dsl LeanVMTests.Programs

/-- A program with no public input or streams of its own (the tests give them). -/
def bare (name : String) (body : B Unit) (fns : List (String × List GFn) := []) : TestProgram :=
  { name, program := ("main", [mainOf body]) :: fns }

/-- A value, as a word. -/
abbrev w (x : V) : Word := ⟨x⟩

/-- `sq(x) = x · x`. -/
def sq : GFn where
  name := "sq"
  arity := 1
  rets := 1
  body := fun ps => return [.mul ps[0]! ps[0]!]

/-- `if a == b`: `eq` at `a = b`, a block of its own, and no `else`. -/
def ifEq0 {σ τ : Ty} (a : Var σ) (b : Var τ) (eq : B Unit) : B Unit := do
  B.ite0 (← B.add a b) eq

/-- `if a != b`: `ne` when they differ, and the first block, at `a = b`, empty. -/
def ifNe {σ τ : Ty} (a : Var σ) (b : Var τ) (ne : B Unit) : B Unit := do
  discard <| B.ite (← B.add a b) (pure ()) ne

/-! ## #904: a fused `match` runs its selector first

`sel(saved)` allocates `first` and stores it at `saved[1]`, then selects arm `1`; `arg()` allocates
`second`, the arms' argument; arm `i` returns `second · g^(10 i)`. So `r = saved[1] · g^11` holds
only when `first` is allocated before `second` and arm `1` runs: as an unfused `match` runs its
selector before the arm that makes its arguments. -/

/-- `f(p, i: Const) = p · g^(10 i)`. -/
def scaled (i : Nat) : GFn where
  name := instName "f" [.L i]
  arity := 1
  rets := 1
  body := fun ps => do return [.mul ps[0]! (← B.const (gpowE (10 * i))).v]

/-- `sel(saved)`, inline: `first = HeapBuf(1)`, `saved[1] = first`, the selector `g`. -/
def sel (saved : Word) : B Word := do
  let first ← B.heapBuf 1
  B.store saved 0 first
  B.const (gpowE 1)

/-- `arg()`, inline: `second = HeapBuf(1)`. -/
def arg : B Word := B.heapBuf 1

/-- `r = match(log(sel(saved)), …)` and the relation: fused, the selector first (`fused_match_selector_first`)
or the arguments first, which the relation refuses (`fused_match_arguments_first`); or unfused, arm `1`'s argument
`arg() · 1` (`match_selector_first`). -/
def selectorFirst (name : String) (fused argsFirst : Bool) : TestProgram :=
  bare name (do
    let saved ← B.heapBuf 1
    let r ← if fused then do
        let (x, a) ← if argsFirst then do
            let a ← arg
            pure ((← sel saved), a)
          else do
            let x ← sel saved
            pure (x, (← arg))
        let rs ← B.dispatchFam x scaled [0, 1] [a.v] 1
        pure rs[0]!
      else do
        let x ← sel saved
        let rs ← B.match_ x [none] [
          fun cells => do B.callInto (scaled 0).name [(← arg).v] cells,
          fun cells => do B.callInto (scaled 1).name [(← B.mul (← arg) (← B.const 1)).v] cells]
        pure (w rs[0]!)
    B.assertEq r (← B.mul (← B.load saved 0) (← B.const (gpowE 11))))
    [("f", [scaled 0, scaled 1])]

/-! ## 29483d69b2: a `HeapBuf` on every path, in allocation order

A `HeapBuf` after a branch whose first block emits nothing, or after a statement holding a call
in a branch: its reservation runs on every path, after the ones before it. -/

/-- `if x != g: y = x · x`, the first block empty, then `b = HeapBuf(2)`, `b[1] = 5`. -/
def afterEmptyBlock : TestProgram :=
  bare "heap_buf_after_empty_block" do
    let x ← B.witnessCell "x"
    ifNe (w x.v) (← B.const (gpowE 1)) (do discard <| B.mul (w x.v) (w x.v))
    let b ← B.heapBuf 2
    B.store b 0 (← B.const (litField 5))

/-- `s[0] = match(log(x), …)`, arm `0` writing `s[0]` into itself (nothing), arm `1` squaring it
first, then `b = HeapBuf(2)`. -/
def afterEmptyArm : TestProgram :=
  bare "heap_buf_after_empty_arm" do
    let x ← B.witnessCell "x"
    let s ← B.stackBuf 1
    B.constInto (w s[0]!) (litField 3)
    discard <| B.match_ (w x.v) [some s[0]!]
      [fun _ => pure (), fun _ => do discard <| B.mul (w s[0]!) (w s[0]!)]
    let b ← B.heapBuf 2
    B.store b 0 (← B.const (litField 5))

/-- Two `match`es on `x` into `s[0]`, the first's arms entering the second (a chain), the first's
emitting nothing but that jump and the second's squaring `s[0]`, then `b = HeapBuf(2)`. -/
def afterChain : TestProgram :=
  bare "heap_buf_after_chain" do
    let x ← B.witnessCell "x"
    let s ← B.stackBuf 1
    B.constInto (w s[0]!) (litField 3)
    for k in [0, 1] do
      discard <| B.targets [some s[0]!]
      if k = 0 then B.chain
      discard <| B.matchArms (w x.v) ((List.range 2).map fun _ =>
        if k = 1 then do discard <| B.mul (w s[0]!) (w s[0]!) else pure ())
    let b ← B.heapBuf 2
    B.store b 0 (← B.const (litField 5))

/-- `early = HeapBuf(2)`, `if a == g: y = sq(a)`, then `late = HeapBuf(2)`: `late` moves before
the branch, after `early`. -/
def afterCallInBranch : TestProgram :=
  bare "heap_buf_after_call_in_branch" (do
    let a ← B.witnessCell "a"
    let early ← B.heapBuf 2
    ifEq0 (w a.v) (← B.const (gpowE 1)) (do discard <| B.call "sq" [a.v] 1)
    let late ← B.heapBuf 2
    B.store late 0 (← B.const (litField 5))
    B.store early 0 (← B.const (litField 5)))
    [("sq", [sq])]

/-! ## `lower/hoist.rs`: the memory model's order

The memory model of an honest run places each call instance's frame, then its `HeapBuf`s in the
order it allocates them, then its callees' subtrees (`Core.Memory.Alloc`), so a `HeapBuf`
allocated after a call is reserved before the callee's frame (`Compiler.Hoist`). -/

/-- `y = sq(public[1])`, then `buf = HeapBuf(2)`, `buf[1] = y`, `assert buf[1] == public[g]`: `buf`
is reserved right after `main`'s frame, before `sq`'s. -/
def afterCall : TestProgram :=
  bare "heap_buf_after_a_call" (do
    let pub ← B.const (gpowE 0)
    let y ← B.call "sq" [(← B.load pub 0).v] 1
    let buf ← B.heapBuf 2
    B.store buf 0 y[0]!
    B.assertEq (← B.load buf 0) (← B.load pub 1))
    [("sq", [sq])]

/-- `main` calling `f(public[1], public[g])` or `f(public[1])`, `f` of `arity` arguments and no
returned value, and `sq`. -/
def withF (name : String) (arity : Nat) (body : List Word → B Unit) : TestProgram :=
  bare name (do
    let pub ← B.const (gpowE 0)
    let args ← (List.range arity).mapM fun i => B.load pub i
    discard <| B.call "f" (args.map (·.v)) 0)
    [("f", [{ name := "f", arity, rets := 0, body := fun ps => do body (ps.map w); return [] }]),
      ("sq", [sq])]

/-- `arm(v, k: Const, c: Const)`, inline, into `d`: `v · g^k`, or `sq(v)` at `c = 1`. -/
def armInto (v : Word) (k c : Nat) (d : Word) : B Unit := do
  let y ← B.mul v (← B.const (gpowE k))
  if c = 1 then B.callInto "sq" [v.v] [d.v] else B.copy d y

/-- `f(a, s)` around a call in a branch, each body's `HeapBuf` staying or moving
(`heap_buf_around_a_call_in_a_branch`):
`0`: allocated in the call's arm before it, it stays;
`1`: allocated in the other arm, it stays;
`2`: after a chain of two `match`es on `t[0] = s` whose second's arms call `sq`, it moves before the chain;
`3`: sized by `n`, which every arm of a `match` writes, after `b = sq(a)`, it moves before the call;
`4`: sized by a hint's `d[0]`, after `b = sq(a)`, it moves before the call. -/
def aroundCall (k : Nat) : TestProgram :=
  withF s!"heap_buf_around_a_call_{k}" 2 fun ps => do
    let (a, s) := (ps[0]!, ps[1]!)
    match k with
    | 0 => ifEq0 a (← B.const 1) do
        let buf ← B.heapBuf 2
        B.store buf 0 a
        discard <| B.call "sq" [a.v] 1
    | 1 => discard <| B.ite (← B.add a (← B.const 1)) (do discard <| B.call "sq" [a.v] 1) do
        let buf ← B.heapBuf 2
        B.store buf 0 a
    | 2 =>
        let t ← B.stackBuf 1
        B.copy (w t[0]!) s
        let mut r : Word := default
        for i in [0, 1] do
          let ts ← B.targets [none]
          if i = 0 then B.chain
          discard <| B.matchArms (w t[0]!) ((List.range 2).map fun j => armInto a j i (w ts[0]!))
          r := w ts[0]!
        let buf ← B.heapBuf 2
        B.store buf 0 r
    | 3 =>
        let g1 ← B.const (gpowE 1)
        let ns ← B.match_ s [none] ((List.range 2).map fun j cells => armInto g1 (j + 1) 0 (w cells[0]!))
        let b ← B.call "sq" [a.v] 1
        let buf ← B.heapBufDyn (w ns[0]!)
        B.store buf 0 b[0]!
    | _ =>
        let d ← B.stackBuf 1
        B.hintDigitsExp (.stack d) (← B.const (gpowE 2)) 2 1 2 0
        let b ← B.call "sq" [a.v] 1
        let buf ← B.heapBufDyn (w d[0]!)
        B.store buf 0 b[0]!

/-- `f(a)`: `x = HeapBuf(11)`, `x[1] = a`, a call of `sq` (`0`: at depth `0`; `1`: in `if a == 1`),
then `y = HeapBuf(13)`: the reservations in code order are `x`'s, `y`'s, then `sq`'s frame
(`heap_bufs_keep_their_order_before_the_callee_frame`). -/
def keepOrder (k : Nat) : TestProgram :=
  withF s!"heap_bufs_keep_their_order_{k}" 1 fun ps => do
    let a := ps[0]!
    let x ← B.heapBuf 11
    B.store x 0 a
    if k = 0 then
      let b ← B.call "sq" [a.v] 1
      let y ← B.heapBuf 13
      B.store y 0 b[0]!
    else
      ifEq0 a (← B.const 1) (do discard <| B.call "sq" [a.v] 1)
      let y ← B.heapBuf 13
      B.store y 0 a

/-! ## Rejected: a `HeapBuf` the back end cannot reserve before the first call -/

/-- `f(a)` then `late = HeapBuf(2)`, `late[1] = a`, where `late` would pass `early`
(`heap_buf_passing_one_that_stays_fails`): `0`: `early` in the call's arm before it; `1`: `early`
in the other arm; `2`: the call's arm returns, and `early` is allocated before a second call. -/
def passing (k : Nat) : TestProgram :=
  withF s!"heap_buf_passing_{k}" 1 fun ps => do
    let a := ps[0]!
    match k with
    | 0 => ifEq0 a (← B.const 1) do
        let early ← B.heapBuf 2
        B.store early 0 a
        discard <| B.call "sq" [a.v] 1
    | 1 => discard <| B.ite (← B.add a (← B.const 1)) (do discard <| B.call "sq" [a.v] 1) do
        let early ← B.heapBuf 2
        B.store early 0 a
    | _ =>
        ifEq0 a (← B.const 1) do
          discard <| B.call "sq" [a.v] 1
          B.ret []
        let early ← B.heapBuf 2
        B.store early 0 a
        discard <| B.call "sq" [a.v] 1
    let late ← B.heapBuf 2
    B.store late 0 a

/-- `setbuf(b)`: `b[1] = g · g`. -/
def setbuf : GFn where
  name := "setbuf"
  arity := 1
  rets := 0
  body := fun ps => do
    let g1 ← B.const (gpowE 1)
    B.store (w ps[0]!) 0 (← B.mul g1 g1)
    return []

/-- A `HeapBuf` not sized before the function's first call, or in a branch some run reaches after
one (`heap_buf_not_sized_before_the_first_call_fails`): `0`: `late = HeapBuf(sq(g))`; `1`:
`late = HeapBuf(buf[1])`, a load linked before `setbuf(buf)` writes it; `2`: `if n != 1:
late = HeapBuf(sq(n))`; `3`: `if n != 1: m = sq(n)`, then `if n != 3: late = HeapBuf(2)`. -/
def notSized (k : Nat) : TestProgram :=
  bare s!"heap_buf_not_sized_{k}" (do
    let pub ← B.const (gpowE 0)
    let late ← match k with
      | 0 =>
          let n ← B.call "sq" [(← B.const (gpowE 1)).v] 1
          some <$> B.heapBufDyn n[0]!
      | 1 =>
          let buf ← B.heapBuf 2
          let n ← B.load buf 0
          discard <| B.call "setbuf" [buf.v] 0
          some <$> B.heapBufDyn n
      | 2 =>
          let n ← B.load pub 0
          ifNe n (← B.const 1) do
            let m ← B.call "sq" [n.v] 1
            let late ← B.heapBufDyn m[0]!
            B.store late 0 (← B.const 1)
          pure none
      | _ =>
          let n ← B.load pub 0
          ifNe n (← B.const 1) (do discard <| B.call "sq" [n.v] 1)
          ifNe n (← B.const (litField 3)) do
            let late ← B.heapBuf 2
            B.store late 0 (← B.const 1)
          pure none
    if let some late := late then B.store late 0 (← B.const 1))
    [("sq", [sq]), ("setbuf", [setbuf])]

/-! ## #847: copy removal across branches and arms

Programs the Rust compiler's copy removal (`opt.rs`) had to keep apart, which the back end's own
merging of cells (`Kind.joined`, the pools) must too (`copy_removal_keeps_every_path`): an honest
program runs, and one whose assertion fails does not. -/

/-- `main` calling `f` on the words `g^e` for `es`, `f` of `rets` returned values. -/
def withCall (name : String) (es : List Nat) (f : List Word → B (List Ret)) (rets : Nat := 1)
    (after : List Word → B Unit := fun _ => pure ()) : TestProgram :=
  bare name (do
    let args ← es.mapM fun e => B.const (gpowE e)
    let r ← B.call "f" (args.map (·.v)) rets
    after r)
    [("f", [{ name := "f", arity := es.length, rets, body := fun ps => f (ps.map w) }])]

/-- `x[0]` is `1` on one path only, so `x[0] · w` is no copy of `w`. -/
def copyOnePath : TestProgram :=
  withCall "copy_one_path" [1, 3, 5, 8] fun ps => do
    let (c, y, wv, v) := (ps[0]!, ps[1]!, ps[2]!, ps[3]!)
    let x ← B.stackBuf 1
    discard <| B.ite c (B.constInto (w x[0]!) 1) (B.copy (w x[0]!) y)
    B.assertEq (← B.mul (w x[0]!) wv) v
    return [.c 0]

/-- Arm `0`'s temporary `t = a · b` is asserted against `x`; arm `1` reuses its cell for `u = a + b`. -/
def copyArmTemp : TestProgram :=
  withCall "copy_arm_temporary" [2, 1, 3, 4] fun ps => do
    let (x, c, a, b) := (ps[0]!, ps[1]!, ps[2]!, ps[3]!)
    let r ← B.match_ c [none] [
      fun cells => do
        B.assertEq (← B.mul a b) x
        B.constInto (w cells[0]!) 0,
      fun cells => do
        let u ← B.add a b
        B.mulInto (w cells[0]!) u u]
    return [.v r[0]!]

/-- The assertion on the argument `v` runs on one path only: retargeting `t` into `v` must not move it. -/
def copyAssertOnePath : TestProgram :=
  withCall "copy_assert_one_path" [1, 5, 1] fun ps => do
    let (a, v, c) := (ps[0]!, ps[1]!, ps[2]!)
    let t ← B.mul a a
    B.ite0 c (B.assertEq t v)
    return [.c 0]

/-- Each arm branches through the same cells to its own join, where `t` is still read; `r = g^14`
(the Rust's `print`s, which emit no instruction, are empty blocks). -/
def copyJoin : TestProgram :=
  withCall "copy_join" [0, 3, 4, 1] (fun ps => do
    let (c, a, b, p) := (ps[0]!, ps[1]!, ps[2]!, ps[3]!)
    let r ← B.match_ c [none] [
      fun cells => do
        let t ← B.mul a b
        let s ← B.stackBuf 1
        B.copy (w s[0]!) t
        discard <| B.ite p (pure ()) (pure ())
        B.mulInto (w cells[0]!) t (w s[0]!),
      fun cells => do
        let t2 ← B.add a b
        let s2 ← B.stackBuf 1
        B.copy (w s2[0]!) t2
        discard <| B.ite p (pure ()) (pure ())
        B.mulInto (w cells[0]!) p b]
    return [.v r[0]!])
    (after := fun r => do B.assertEq r[0]! (← B.const (gpowE 14)))

/-- `v = a · b` is written before a branch that returns and asserted after it, `a + b == v`
false: the assertion must stay. -/
def copyFailing : TestProgram :=
  withCall "copy_failing_assert" [2, 3] fun ps => do
    let (a, b) := (ps[0]!, ps[1]!)
    let v ← B.mul a b
    ifEq0 a (← B.const (gpowE 1)) (B.ret [.c 0])
    B.assertEq (← B.add a b) v
    return [.v v.v]

/-- The programs that compile, run by `crates/zkdsl/tests/suite/fixes.rs`. -/
def all : List TestProgram :=
  [selectorFirst "fused_match_selector_first" true false,
    selectorFirst "fused_match_arguments_first" true true,
    selectorFirst "match_selector_first" false false,
    afterEmptyBlock, afterEmptyArm, afterChain, afterCallInBranch, afterCall] ++
  (List.range 5).map aroundCall ++ (List.range 2).map keepOrder ++
  [copyOnePath, copyArmTemp, copyAssertOnePath, copyJoin, copyFailing]

/-- The programs the back end rejects. -/
def rejected : List TestProgram := (List.range 3).map passing ++ (List.range 4).map notSized

end LeanVMTests.Programs.Fixes
