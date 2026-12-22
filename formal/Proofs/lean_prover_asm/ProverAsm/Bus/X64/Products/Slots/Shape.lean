module

public import ProverX64V3Clmul.Pool.Basic
public import ProverAsm.Bus.X64.Products.Slots.Contract

/-!
# The `drain_into_slots` trampolines of `prove_products_with`: their shape

The four trampolines (`gkrVtables`' `0` to `3`) are one code with `n` `ymm` registers: `n = 3` for
the messages (`[F192; 4]`, 96 bytes) and `n = 9` for `vertical::fold`'s (`[[F192; 4]; 3]`, 288
bytes). Each keeps the worker's slot's value in `ymm0 … ymm(n-1)`, its tag in R13, and per task calls
the closure (`cl`) on a buffer of its frame, then XORs the buffer into the registers; at the end it
puts the slot back.

The frame (region `0`) is the `fr n = 96 n + 64` bytes below the entry's RSP and the return address:
the closure's return address at `0`, RSP at `8`, `ymm r` spilled at `sp n r`, the closure's buffers at
`bufA n` (the first task when the slot holds a value, and the loop) and `bufB n` (the first task when
it holds none), the six saved registers from `fr n - 48`.

`TrampCode` is what a proof of the trampoline needs of its code: its blocks, where they are, the
symbolic executor's runs of them and what those leave. Each instance's kernel checks its fields on
the ingested code.
-/

namespace ProverAsm.Bus.X64.Products.Tramp

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The frame's size below the entry's RSP. -/
def fr (n : Nat) : Nat := 96 * n + 64

/-- `ymm r`'s spill, in the frame. -/
def sp (n r : Nat) : Nat := 8 + 32 * (n - 1 - r)

/-- The buffer of the first task, the slot holding a value, and of the loop's tasks. -/
def bufA (n : Nat) : Nat := 32 * n + 16

/-- The buffer of the first task, the slot holding none. -/
def bufB (n : Nat) : Nat := 64 * n + 16

/-- `ymm r`. -/
def ymm (r : Nat) : RegMm :=
  [RegMm.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8].getD r .mm0

/-- `S` with `ymm 0 … ymm (n-1)` their lanes' atoms. -/
def withY (n : Nat) (S : SState) : SState :=
  (List.range n).foldl (fun S r ↦ S.setVReg (ymm r) (mkLanes 4 (.vreg (ymm r)))) S

/-- `WORKER_ID`'s offset in its module's block of thread-local storage. -/
def dtpoff : Label :=
  "_RNvNCNKNvCsbEINLP2WzYj_8parallel9WORKER_ID0s_023___RUST_STD_INTERNAL_VAL@DTPOFF"

/-- At the entry: the frame (RSP at `fr n`), the environment's two words. -/
def entryS (n : Nat) : SState := initRo [1] [fr n + 8, 16] [(.rsp, .ptr 0 (fr n)), (.rdi, .ptr 1 0)]

/-- After `__tls_get_addr`: the frame, the view (R12), the thread's `WORKER_ID` (RAX plus
`@DTPOFF`). -/
def b1S (n : Nat) : SState :=
  initRo [1, 2] [fr n + 8, 24, 8] [(.rsp, .ptr 0 8), (.r12, .ptr 1 0)] [] []
    [(.bin .add .W64 (.reg .rax) (.label dtpoff), 2, 0)]

/-- From the slot's address on: the frame, the environment (R14), the view (R12), the closures'
word, the worker's slot at `sa`. -/
def b2S (n : Nat) (sa : Sym) : SState :=
  initRo [1, 2, 3] [fr n + 8, 16, 24, 8, 8 + 32 * n]
    [(.rsp, .ptr 0 8), (.r14, .ptr 1 0), (.r12, .ptr 2 0)] [] [] [(.load 1 8 8, 3, 0), (sa, 4, 0)]

/-- After a call of the closure: the frame. -/
def frS (n : Nat) : SState := init [fr n + 8] [(.rsp, .ptr 0 8)]

/-- The frame, the `ymm`s their atoms. -/
def yS (n : Nat) : SState := withY n (frS n)

/-- At the epilogue: the frame, the slot (R12), the `ymm`s their atoms. -/
def exitS (n : Nat) : SState := withY n (init [fr n + 8, 8 + 32 * n] [(.rsp, .ptr 0 8), (.r12, .ptr 1 0)])

/-- `WORKER_ID · width`, the slots past it, and the worker's chunk `min (len - WORKER_ID · width) width`,
as `b1` computes them. -/
def prodS : Sym := .bin .mul .W64 (.load 2 0 8) (.load 1 8 8)
def remS : Sym := .bin .sub .W64 (.load 1 16 8) prodS
def minS : Sym := .ite (.not (.cmp .ult .W64 remS (.load 1 8 8))) (.load 1 8 8) remS

/-- The registers a state keeps but where it says otherwise. -/
def keepsAll (S : SState) (rs : List Reg64) : Bool := rs.all fun r ↦ S.reg r == some (.reg r)

/-- Lane `j` of `ymm r` after a fold: the spill XOR the closure's value at `buf`. -/
def xorLane (n buf r j : Nat) : Sym :=
  .bin .xor .W64 (.load 0 (sp n r + 8 * j) 8) (.load 0 (buf + 32 * r + 8 * j) 8)

/-- The writes of the spills: lane `j` of `ymm r`, `v r j`, at `sp n r + 8 j`. -/
def Spills (n : Nat) (ws : List Write) (v : Nat → Nat → Sym) : Prop :=
  ∀ r < n, ∀ j < 4, ∀ t < 8, findWrite 0 (sp n r + 8 * j + t) ws = some (v r j, t)

/-- **A trampoline's code**, `n = 3 · m3` `ymm`s: its blocks `b 0 … b 12` at `o i` in `code`, the
closure `cl` it calls, the labels it jumps to, the slot's address `sa` as `b2` computes it from
`WORKER_ID · width` (RAX) with `stride`-byte slots (`sa_eval`), and the executor's runs of the blocks with what they leave. -/
structure TrampCode where
  m3 : Nat
  stride : Nat
  code : List Directive
  entry : Label
  cl : Label
  L3 : Label
  L6 : Label
  L7 : Label
  L8 : Label
  L9 : Label
  sa : Sym
  b : Nat → List Directive
  o : Nat → Nat
  s : Nat → SState
  c1 : SBool
  m3_pos : 0 < m3
  m3_le : m3 ≤ 3
  sa_eval : ∀ [Kraken.Labels] (env : Env), sa.eval env = env.load 2 0 8 + env.regs .rax * BitVec.ofNat 64 stride
  in_code : ∀ i < 13, (b i).IsInfixAt code (o i)
  entry_at : code[o 0]? = some (.label entry)
  l3_at : code[o 7]? = some (.label L3)
  l6_at : code[o 9]? = some (.label L6)
  l7_at : code[o 10]? = some (.label L7)
  l8_at : code[o 12]? = some (.label L8)
  next : ∀ i ∈ [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11], o i + (b i).length = o (i + 1)
  -- `b0`: the prologue, `__tls_get_addr`
  r0 : exec (b 0) (entryS (3 * m3)) = some (s 0, .call "__tls_get_addr@PLT")
  f0 : (s 0).reg .rbx = some (.reg .rdx) ∧ (s 0).reg .rdi = some (.label tlsIndex) ∧
    (s 0).reg .rsp = some (.ptr 0 0) ∧ (s 0).reg .r12 = some (.load 1 0 8) ∧
    (s 0).reg .r14 = some (.ptr 1 0) ∧ (s 0).reg .r15 = some (.reg .rsi) ∧
    keepsAll (s 0) [.rbp, .r13] = true ∧
    (s 0).mem = [⟨0, 0, 8, .retAddr⟩, ⟨0, fr (3 * m3) - 48, 8, .reg .rbx⟩,
      ⟨0, fr (3 * m3) - 40, 8, .reg .r12⟩, ⟨0, fr (3 * m3) - 32, 8, .reg .r13⟩,
      ⟨0, fr (3 * m3) - 24, 8, .reg .r14⟩, ⟨0, fr (3 * m3) - 16, 8, .reg .r15⟩,
      ⟨0, fr (3 * m3) - 8, 8, .reg .rbp⟩]
  -- `b1`: the worker's chunk
  r1 : exec (b 1) (b1S (3 * m3)) = some (s 1, .cond c1 L9)
  f1 : c1 = .cmp .eq .W64 (.bin .and .W64 minS minS) (.lit 0) ∧ (s 1).reg .rax = some prodS ∧
    (s 1).reg .rsp = some (.ptr 0 8) ∧ (s 1).reg .r12 = some (.ptr 1 0) ∧
    keepsAll (s 1) [.rbx, .rbp, .r13, .r14, .r15] = true ∧ (s 1).mem = []
  -- `b2`, `b3`: the slot taken, the range, the tag
  r2 : exec (b 2) (b2S (3 * m3) sa) = some (s 2, .cond (.not (.cmp .ult .W64 (.reg .r15) (.reg .rbx))) L8)
  r3 : exec (b 3) (s 2) = some (s 3, .cond (.cmp .eq .W8 (.bin .and .W8 (.load 4 0 8) (.lit 1)) (.lit 0)) L3)
  f3 : (s 3).reg .r12 = some sa ∧ (s 3).reg .r13 = some (.load 4 0 8) ∧ (s 3).reg .r14 = some (.load 3 0 8) ∧
    (s 3).reg .rbp = some (.bin .add .W64 (.reg .r15) (.lit 1)) ∧ keepsAll (s 3) [.rbx, .r15] = true ∧
    (s 3).mem = [⟨4, 0, 8, .lit 0⟩] ∧
    ∀ r < 3 * m3, (s 3).vreg (ymm r) = some (mkLanes 4 fun j ↦ .load 4 (8 + 32 * r + 8 * j) 8)
  -- `b4`: the slot holding a value, the spills and the call on `bufA`
  r4 : exec (b 4) (s 3) = some (s 4, .call cl)
  f4 : (s 4).reg .rdi = some (.ptr 0 (bufA (3 * m3))) ∧ (s 4).reg .rsi = some (.load 3 0 8) ∧
    (s 4).reg .rdx = some (.reg .r15) ∧ (s 4).reg .rsp = some (.ptr 0 0) ∧
    (s 4).reg .r12 = some sa ∧ (s 4).reg .r13 = some (.load 4 0 8) ∧ (s 4).reg .r14 = some (.load 3 0 8) ∧
    (s 4).reg .rbp = some (.bin .add .W64 (.reg .r15) (.lit 1)) ∧ keepsAll (s 4) [.rbx, .r15] = true ∧
    Spills (3 * m3) (s 4).mem (fun r j ↦ .load 4 (8 + 32 * r + 8 * j) 8) ∧
    (∀ w ∈ (s 4).mem, (w.r = 0 ∧ w.off + w.n ≤ fr (3 * m3) - 48) ∨ (w.r = 4 ∧ w.off + w.n ≤ 8))
  -- `b5`: the fold of the first value, on to the loop or the end
  r5 : exec (b 5) (frS (3 * m3)) = some (s 5, .cond (.not (.cmp .eq .W64 (.reg .rbp) (.reg .rbx))) L6)
  f5 : (s 5).reg .rsp = some (.ptr 0 8) ∧ (s 5).reg .r13 = some (.lit 1) ∧
    keepsAll (s 5) [.rbx, .rbp, .r12, .r14, .r15] = true ∧ (s 5).mem = [] ∧
    ∀ r < 3 * m3, (s 5).vreg (ymm r) = some (mkLanes 4 (xorLane (3 * m3) (bufA (3 * m3)) r))
  -- `b6`: to the end
  r6 : exec (b 6) (yS (3 * m3)) = some (yS (3 * m3), .jump L8)
  -- `b7`: the slot holding none, the call on `bufB`
  r7 : exec (b 7) (s 3) = some (s 7, .call cl)
  f7 : (s 7).reg .rdi = some (.ptr 0 (bufB (3 * m3))) ∧ (s 7).reg .rsi = some (.load 3 0 8) ∧
    (s 7).reg .rdx = some (.reg .r15) ∧ (s 7).reg .rsp = some (.ptr 0 0) ∧
    (s 7).reg .r12 = some sa ∧ (s 7).reg .r13 = some (.load 4 0 8) ∧ (s 7).reg .r14 = some (.load 3 0 8) ∧
    (s 7).reg .rbp = some (.bin .add .W64 (.reg .r15) (.lit 1)) ∧ keepsAll (s 7) [.rbx, .r15] = true ∧
    (∀ w ∈ (s 7).mem, (w.r = 0 ∧ w.off + w.n ≤ fr (3 * m3) - 48) ∨ (w.r = 4 ∧ w.off + w.n ≤ 8))
  -- `b8`: the first value taken, on to the loop or the end
  r8 : exec (b 8) (frS (3 * m3)) = some (s 8, .cond (.cmp .eq .W64 (.reg .rbp) (.reg .rbx)) L8)
  f8 : (s 8).reg .rsp = some (.ptr 0 8) ∧ (s 8).reg .r13 = some (.lit 1) ∧
    keepsAll (s 8) [.rbx, .rbp, .r12, .r14, .r15] = true ∧ (s 8).mem = [] ∧
    ∀ r < 3 * m3, (s 8).vreg (ymm r) = some (mkLanes 4 fun j ↦ .load 0 (bufB (3 * m3) + 32 * r + 8 * j) 8)
  -- `b9`: into the loop
  r9 : exec (b 9) (yS (3 * m3)) = some (s 9, .fall)
  f9 : (s 9).reg .rdx = some (.reg .rbp) ∧ (s 9).reg .rsp = some (.ptr 0 8) ∧
    (s 9).reg .r15 = some (.ptr 0 (bufA (3 * m3))) ∧ keepsAll (s 9) [.rbx, .rbp, .r12, .r13, .r14] = true ∧
    (s 9).mem = [] ∧ ∀ r < 3 * m3, (s 9).vreg (ymm r) = some (mkLanes 4 (.vreg (ymm r)))
  -- `b10`: the loop's head, the spills and the call on `bufA`
  r10 : exec (b 10) (yS (3 * m3)) = some (s 10, .call cl)
  f10 : (s 10).reg .rdi = some (.reg .r15) ∧ (s 10).reg .rsi = some (.reg .r14) ∧
    (s 10).reg .rsp = some (.ptr 0 0) ∧ (s 10).reg .rbp = some (.bin .add .W64 (.reg .rdx) (.lit 1)) ∧
    keepsAll (s 10) [.rdx, .rbx, .r12, .r13, .r14, .r15] = true ∧
    Spills (3 * m3) (s 10).mem (fun r j ↦ .vreg (ymm r) j) ∧
    (∀ w ∈ (s 10).mem, w.r = 0 ∧ w.off + w.n ≤ fr (3 * m3) - 48)
  -- `b11`: the fold, back to the head or on to the end
  r11 : exec (b 11) (frS (3 * m3)) = some (s 11, .cond (.not (.cmp .eq .W64 (.reg .rbx) (.reg .rbp))) L7)
  f11 : (s 11).reg .rdx = some (.reg .rbp) ∧ (s 11).reg .rsp = some (.ptr 0 8) ∧
    keepsAll (s 11) [.rbx, .rbp, .r12, .r13, .r14, .r15] = true ∧ (s 11).mem = [] ∧
    ∀ r < 3 * m3, (s 11).vreg (ymm r) = some (mkLanes 4 (xorLane (3 * m3) (bufA (3 * m3)) r))
  -- `b12`: the slot put back, the return
  r12 : exec (b 12) (exitS (3 * m3)) = some (s 12, .ret (.load 0 (fr (3 * m3)) 8))
  f12 : (s 12).reg .rbx = some (.load 0 (fr (3 * m3) - 48) 8) ∧
    (s 12).reg .r12 = some (.load 0 (fr (3 * m3) - 40) 8) ∧
    (s 12).reg .r13 = some (.load 0 (fr (3 * m3) - 32) 8) ∧
    (s 12).reg .r14 = some (.load 0 (fr (3 * m3) - 24) 8) ∧
    (s 12).reg .r15 = some (.load 0 (fr (3 * m3) - 16) 8) ∧
    (s 12).reg .rbp = some (.load 0 (fr (3 * m3) - 8) 8) ∧ (s 12).reg .rsp = some (.ptr 0 (fr (3 * m3) + 8)) ∧
    (∀ t < 8, findWrite 1 t (s 12).mem = some (.reg .r13, t)) ∧
    (∀ r < 3 * m3, ∀ j < 4, ∀ t < 8, findWrite 1 (8 + 32 * r + 8 * j + t) (s 12).mem = some (.vreg (ymm r) j, t)) ∧
    (∀ w ∈ (s 12).mem, w.r = 1 ∧ w.off + w.n ≤ 8 + 32 * (3 * m3))

end

end ProverAsm.Bus.X64.Products.Tramp
