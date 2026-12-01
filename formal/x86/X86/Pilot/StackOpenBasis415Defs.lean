module

public import X86.Pilot.StackOpenBasis353Defs
public import X86.Pilot.StackOpenBasis353Model

/-!
# `stack_open::open`'s basis: a new pattern, 415 to 442 (interface)

The asm (RBX `c`, RBP the next slot, R13 `1048 L`, R14 the count `L`):

- 415 to 418: R12 `c + 1`, `malloc(8)` for `vec![c]` (`At419`, the block `NewP` at RAX).
- 419 to 426: the null panic; the block's word `c`, R15 the block; `grow_one(&frame 328)` when `L` is the patterns'
  capacity (`At427`: room for pattern `L`).
- 427 to 437: pattern `L`'s header `{1, R15, 1}` at frame 336's pointer plus R13, `memcpy` of `pi` from frame 1264 to
  its elements; 438 to 441: the count `L + 1` (frame 344), RDI `c + 1`, R12 the patterns' pointer (`At442`).

`tAt_none`: in the model, `pi` matched no pattern, so claim `c` adds `⟨pi, [c]⟩`.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
  X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenSpec X86.Pilot.StackOpenHead

@[expose] public section

/-- **No match in the model**: claim `c` adds the pattern `⟨pi, [c]⟩`. -/
theorem tAt_none [XHostV] {m : MachineData} {c : Nat} (ne : ∀ j' < patL m c, patPi m c j' ≠ piOf m c) :
    tAt m (c + 1) 0 = { tAt m c 0 with patterns := (tAt m c 0).patterns ++ [⟨piOf m c, [c]⟩] } := by
  simp only [tAt, termsAt]
  rw [patsTo_succ, show eqPart _ _ 0 6 = piOf m c from rfl, addPattern_none ne]

section
variable [XHostV] [AllocModel]

/-- **The block of `vec![c]`** at `P`: 8 bytes, live, data memory, not wrapping, apart from the registry; none of the
entry's data memory nor of `d0`'s; apart from the patterns' block and their claims' blocks (the terms at `a`). -/
structure NewP (m : MachineData) (d0 d : DataMem) (a P : BitVec 64) : Prop where
  nz : P ≠ 0
  lv : live d P = some 8
  mp : Mapped d P 8
  nw : NoWrap P 8
  ag : Apart P 8 base size
  eN : ∀ q, InRange P 8 q → (mE m).dmem.get? q = none
  sN : ∀ q, InRange P 8 q → d0.get? q = none
  pP : ∀ q, InRange P 8 q → ¬InBlk d (at' a 24) 1048 q
  pC : ∀ p < lenAt d (at' a 24), ∀ q, InRange P 8 q → ¬InBlk d (patV d a p) 8 q

/-- **Cut 419**, back from `malloc(8)`: the block at RAX; R12 `c + 1`, R13 `1048 L`, R14 `L`. -/
structure At419 (C : Callees) (K k : Nat) (m : MachineData) (lam : V) (phi : List V) (c : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 419)
  f : Fix353 C K m lam phi c st
  terms : TermsAt st.data.dmem (at' (B m) 304) (tAt m c 0)
  rbx : reg st.data .rbx = BitVec.ofNat 64 c
  rbp : reg st.data .rbp = slotP m st.data.dmem (c + 1)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (c + 1)
  r13 : reg st.data .r13 = BitVec.ofNat 64 (1048 * patL m c)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (patL m c)
  pi : esAt st.data.dmem (at' (B m) 1264) 64 = piOf m c
  ne : ∀ j' < patL m c, patPi m c j' ≠ piOf m c
  np : ∃ sb, BaseB C K m lam phi sb st ∧ NewP m sb.data.dmem st.data.dmem (at' (B m) 304) (reg st.data .rax)

/-- **Cut 427**: the block at R15 holding `c`, room for pattern `L`. -/
structure At427 (C : Callees) (K k : Nat) (m : MachineData) (lam : V) (phi : List V) (c : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 427)
  f : Fix353 C K m lam phi c st
  terms : TermsAt st.data.dmem (at' (B m) 304) (tAt m c 0)
  rbx : reg st.data .rbx = BitVec.ofNat 64 c
  rbp : reg st.data .rbp = slotP m st.data.dmem (c + 1)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (c + 1)
  r13 : reg st.data .r13 = BitVec.ofNat 64 (1048 * patL m c)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (patL m c)
  pi : esAt st.data.dmem (at' (B m) 1264) 64 = piOf m c
  ne : ∀ j' < patL m c, patPi m c j' ≠ piOf m c
  cw : word st.data.dmem (reg st.data .r15) = BitVec.ofNat 64 c
  room : patL m c < capAt st.data.dmem (at' (at' (B m) 304) 24)
  np : ∃ sb, BaseB C K m lam phi sb st ∧ NewP m sb.data.dmem st.data.dmem (at' (B m) 304) (reg st.data .r15)

/-! ## The steps -/

/-- **`malloc(8)`**. -/
def H415a (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ lam phi c st, At415 C K k m lam phi c st → Eventually stepX (At419 C K k m lam phi c) st

/-- **The block's word, `grow_one` of the patterns when full**. -/
def H419 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ lam phi c st, At419 C K k m lam phi c st → Eventually stepX (At427 C K k m lam phi c) st

/-- **Pattern `L` written, the count `L + 1`**. -/
def H427 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ lam phi c st, At427 C K k m lam phi c st → Eventually stepX (At442 C K k m lam phi c) st

/-- **`H415` from its steps.** -/
theorem h415 {C : Callees} {K k : Nat} (h1 : H415a C K k) (h2 : H419 C K k) (h3 : H427 C K k) : H415 C K k :=
  fun m hpre lam phi c st a => Eventually.bind (h1 m hpre lam phi c st a) fun st1 a1 =>
    Eventually.bind (h2 m hpre lam phi c st1 a1) fun st2 a2 => h3 m hpre lam phi c st2 a2

end

end

end X86.Pilot.StackOpenBasis
