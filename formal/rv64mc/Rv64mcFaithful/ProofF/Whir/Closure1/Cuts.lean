/-
  Rv64mcFaithful.ProofF.Whir.Closure1.Cuts

  **The cut predicates of `verify_stacked_opening`'s closure 1, `evaluate_basis`** (`StackWeight::evaluate` inlined;
  the map `campaign/faithful/maps/closure1.md`, section 5), at the program counters where its parts (`Parts.lean`)
  meet: the entry C0 (label 0), the claims' loop head CL (59) at claim `k`, and the weights done CT (149). The
  executor's pc is twice the label.

  Each cut names the frame's words and the registers the next part reads (the map's section 4 lists the liveness
  pass), the inputs kept from the entry (`Kp`: the closure's environment, the claims, `scales`, the point), the
  weights' buffer (`Wb`: `16 n` bytes for `n` claims, its first `k` words the Model's weights), the ghost allocator
  with the buffer's block and the top's bound `τ + allocP (16 n)` (`Hp`, `closure1P`'s first term: every callee of the
  loop is scoped and returns at the bound it was entered at), and the Model's state: the weights of the first `k`
  claims (`wsOf`, `basisRust`'s `mapM` on a prefix).

  `fuzz_c1.py` (`contracts/closure1_cuts.py`) checks the Python twin of each at every visit.

  ## Main definitions

  * `Ctx`, `wsOf`, `wδ`, `Fr`, `Kp`, `Sl`, `Wb`, `Hp`
  * `C0At`, `CLAt`, `CTAt`
-/

import Rv64mcFaithful.ProofF.Whir.Callees

namespace Rv64mc.ProofF.Whir.Closure1

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Parameters Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Shared.Contracts (EListAtH)

/-- **One call of closure 1**: the entry's registers and memory and the contract's ghosts (the claims and their
blocks, `scales`, the point, the blocks in use, the top's bound). -/
structure Ctx where
  env : EnvH
  regs : Reg → Word
  m : MachineState
  cs : List (Model.StackWeightRust × E)
  cb : List Hole
  scales : List E
  pt : List E
  live : List Hole
  τ : Nat

namespace Ctx

variable (X : Ctx)

/-- The frame's base: the entry's `sp - 0xc0`. -/
def sp : Word := X.regs .x2 + 0xffffffffffffff40#64

/-- A frame slot. -/
def at_ (o : Nat) : Word := X.sp + BitVec.ofNat 64 o

/-- The claims' pointer, the environment's first word. -/
def cp : Word := X.m.getMem (X.regs .x10)

/-- The address of `scales`' `Vec` header, the environment's third word. -/
def sh : Word := X.m.getMem (X.regs .x10 + 16#64)

/-- What the call may write (`Closure1C`'s `HeapW`, no `Out`). -/
def Wr : Word → Prop := HeapW X.env X.live [] (fun _ _ _ => False) X.regs X.m

end Ctx

/-! ## The Model's values -/

/-- **The weights of the first `k` claims** at the point (`basisRust`'s `mapM` on a prefix): `some` exactly where
each of them evaluates. -/
def wsOf (cs : List (Model.StackWeightRust × E)) (pt : List E) (k : Nat) : Option (List E) :=
  (cs.take k).mapM fun c ↦ c.1.evaluate pt

/-- **The top's bound** inside the call for `n` claims: the weights' buffer of `n` elements (`closure1P`'s first
term, none for `n = 0`). -/
def wδ (n : Nat) : Nat := allocP (GenF.Layouts.E.byteSize * n)

/-! ## The frame -/

/-- **The frame** after the prologue: `sp`, the thirteen saved registers; the memory outside the entry's write set
kept, the static data, the code. -/
def Fr (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = X.sp ∧
    M.getMem (X.at_ 0xb8) = X.regs .x1 ∧ M.getMem (X.at_ 0xb0) = X.regs .x8 ∧
    M.getMem (X.at_ 0xa8) = X.regs .x9 ∧ M.getMem (X.at_ 0xa0) = X.regs .x18 ∧
    M.getMem (X.at_ 0x98) = X.regs .x19 ∧ M.getMem (X.at_ 0x90) = X.regs .x20 ∧
    M.getMem (X.at_ 0x88) = X.regs .x21 ∧ M.getMem (X.at_ 0x80) = X.regs .x22 ∧
    M.getMem (X.at_ 0x78) = X.regs .x23 ∧ M.getMem (X.at_ 0x70) = X.regs .x24 ∧
    M.getMem (X.at_ 0x68) = X.regs .x25 ∧ M.getMem (X.at_ 0x60) = X.regs .x26 ∧
    M.getMem (X.at_ 0x58) = X.regs .x27 ∧
    FrameW X.Wr X.m M ∧ X.env.Static M ∧ M.code = X.m.code

/-- **The inputs, kept from the entry**: the environment's three words, the claims (`StackClaimsSliceH`, owning `cb`,
its blocks in use in the heap at the entry), `scales`' header words and elements, the point's elements. -/
def Kp (X : Ctx) (M : MachineState) : Prop :=
  M.getMem (X.regs .x10) = X.cp ∧ M.getMem (X.regs .x10 + 8#64) = BitVec.ofNat 64 X.cs.length ∧
    M.getMem (X.regs .x10 + 16#64) = X.sh ∧
    (X.cs = [] ∨ (StackClaimsSliceH M X.cp X.cs X.cb ∧ ∀ b ∈ X.cb, b ∈ X.live ∧ InHeapB X.env b)) ∧
    M.getMem (X.sh + 8#64) = X.m.getMem (X.sh + 8#64) ∧ M.getMem (X.sh + 16#64) = X.m.getMem (X.sh + 16#64) ∧
    EListAtH M (X.m.getMem (X.sh + 8#64)) (X.scales.map Model.limbs) ∧
    EListAtH M (X.regs .x11) (X.pt.map Model.limbs)

/-- **The loop's slots** (labels 19 to 45): the weights' pointer `wp`, the allocator static, the environment's
address, `16 n` and `n` for `n` claims, the point's pointer, the niche's start `2^63`. -/
def Sl (X : Ctx) (wp : Word) (M : MachineState) : Prop :=
  M.getMem (X.at_ 0x8) = wp ∧ M.getMem (X.at_ 0x10) = BitVec.ofNat 64 X.env.alloc.heap ∧
    M.getMem (X.at_ 0x18) = X.regs .x10 ∧
    M.getMem (X.at_ 0x20) = BitVec.ofNat 64 (GenF.Layouts.E.byteSize * X.cs.length) ∧
    M.getMem (X.at_ 0x28) = BitVec.ofNat 64 X.cs.length ∧ M.getMem (X.at_ 0x30) = X.regs .x11 ∧
    M.getMem (X.at_ 0x38) = 0x8000000000000000#64

/-- **The weights' buffer at `wp`** owning `bW` (`16 n` bytes for `n` claims), its first `|ws|` elements `ws`. -/
def Wb (X : Ctx) (M : MachineState) (wp : Word) (ws : List E) (bW : List Hole) : Prop :=
  BufH wp (GenF.Layouts.E.byteSize * X.cs.length) bW ∧
    wp.toNat + GenF.Layouts.E.byteSize * X.cs.length < 2 ^ 64 ∧ EListAtH M wp (ws.map Model.limbs)

/-- **The ghost allocator** with the function's blocks `own` (fresh) and the caller's in use, the top at most
`τ + δ`. -/
def Hp (X : Ctx) (M : MachineState) (own : List Hole) (δ : Nat) : Prop :=
  ∃ h lv, AllocAt X.env.alloc M h lv ∧ lv.Perm (own ++ X.live) ∧ (∀ b ∈ own, b ∉ X.live) ∧
    h.list.hi ≤ X.τ + δ

/-! ## The cuts -/

/-- **C0, the entry** (label 0): the contract's `Pre`, the claims owning `cb` (their blocks in use in the heap), the
entry's registers and memory, the allocator. -/
def C0At (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  r = X.regs ∧ M = X.m ∧ Closure1Pre X.env X.cs X.scales X.pt X.live X.τ X.regs X.m ∧
    (X.cs = [] ∨ (StackClaimsSliceH X.m X.cp X.cs X.cb ∧ ∀ b ∈ X.cb, b ∈ X.live ∧ InHeapB X.env b)) ∧
    (∃ h, AllocAt X.env.alloc X.m h X.live ∧ h.list.hi ≤ X.τ)

/-- **CL, the claims' loop head** (label 59) at claim `k < n`: the first `k` weights `ws` in the buffer at `wp`, the
claim's cursor in `x22`, the store cursor `wp + 16 k + 8` in `x9`, the claims left in `x18`, the point in `x20`,
`x21`, the constant `1` in `x8`. -/
def CLAt (X : Ctx) (k : Nat) (wp : Word) (ws : List E) (bW : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Kp X M ∧ Sl X wp M ∧ k < X.cs.length ∧ wsOf X.cs X.pt k = some ws ∧ Wb X M wp ws bW ∧
    r .x8 = 1#64 ∧ r .x9 = wp + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k + 8) ∧
    r .x18 = BitVec.ofNat 64 (X.cs.length - k) ∧ r .x20 = X.regs .x11 ∧ r .x21 = X.regs .x12 ∧
    r .x22 = X.cp + BitVec.ofNat 64 (GenF.Layouts.StackClaim.byteSize * k) ∧
    Hp X M bW (wδ X.cs.length)

/-- **CT, the weights done** (label 149): every claim's weight `ws` in the buffer at `wp` (in `x19`; with no claim,
any pointer and no block), `n` in `x8`, the environment's address in `x10`, the allocator static in `x18`, `16 n` at
`0x20`. -/
def CTAt (X : Ctx) (wp : Word) (ws : List E) (bW : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Kp X M ∧ M.getMem (X.at_ 0x20) = BitVec.ofNat 64 (GenF.Layouts.E.byteSize * X.cs.length) ∧
    wsOf X.cs X.pt X.cs.length = some ws ∧ Wb X M wp ws bW ∧
    r .x8 = BitVec.ofNat 64 X.cs.length ∧ r .x10 = X.regs .x10 ∧
    r .x18 = BitVec.ofNat 64 X.env.alloc.heap ∧ r .x19 = wp ∧
    Hp X M bW (wδ X.cs.length)

end Rv64mc.ProofF.Whir.Closure1
