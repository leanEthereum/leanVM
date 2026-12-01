module

public import X86.Pilot.StackOpenHead155Kit

/-!
# `stack_open::open`'s head: a squaring and on (`H209` from its parts)

Cuts after cut 209: `At238` (back from `try_map(reduce)`, the base squared once more at frame 192), `At242` (the
coefficient's squarings done), `At256` (the stage done, its value in RDI:R8), `At268` (the turn's image in RDI:R8, to
be stored at frame `1264 + 16 w`). Steps `H209a`, `H238`, `H242`, `H256`, `H268`; `h209` composes them.
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
  X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenSpec

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **Cut 238**, back from squaring `i + 1` of coefficient `j`: EBP `i + 1`, the square at frame 192 (low) and 200
(high). -/
structure At238 (C : Callees) (K k : Nat) (m : MachineData) (ch : List V) (w s j i : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 238)
  fx : Fix155 C K m ch st
  sg : St155 m w s st
  lj : j < 8
  li : i < sqOf s
  rbp : reg st.data .rbp = BitVec.ofNat 64 (i + 1)
  w16 : word st.data.dmem (at' (B m) 16) = at' (B m) (cOff s + 16 * j)
  acc : pair (word st.data.dmem (at' (B m) 8)) (word st.data.dmem (at' (B m) 24)) =
    (stSt (sqOf s) (csOf ch s) (baseOf ch w s) j).1
  prod : pair (word st.data.dmem (at' (B m) 40)) (word st.data.dmem (at' (B m) 80)) =
    mulE ((csOf ch s).getD j 0) (stSt (sqOf s) (csOf ch s) (baseOf ch w s) j).2
  sq : pair (word st.data.dmem (at' (B m) 200)) (word st.data.dmem (at' (B m) 192)) =
    Nat.repeat sqE (i + 1) (stSt (sqOf s) (csOf ch s) (baseOf ch w s) j).2
  out : esAt st.data.dmem (at' (B m) 1264) w = (coordWeights ch).take w

/-- **Cut 242**, coefficient `j`'s squarings done: the base of coefficient `j + 1` in R12:R15. -/
structure At242 (C : Callees) (K k : Nat) (m : MachineData) (ch : List V) (w s j : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 242)
  fx : Fix155 C K m ch st
  sg : St155 m w s st
  lj : j < 8
  w16 : word st.data.dmem (at' (B m) 16) = at' (B m) (cOff s + 16 * j)
  acc : pair (word st.data.dmem (at' (B m) 8)) (word st.data.dmem (at' (B m) 24)) =
    (stSt (sqOf s) (csOf ch s) (baseOf ch w s) j).1
  prod : pair (word st.data.dmem (at' (B m) 40)) (word st.data.dmem (at' (B m) 80)) =
    mulE ((csOf ch s).getD j 0) (stSt (sqOf s) (csOf ch s) (baseOf ch w s) j).2
  base : pair (reg st.data .r12) (reg st.data .r15) = (stSt (sqOf s) (csOf ch s) (baseOf ch w s) (j + 1)).2
  out : esAt st.data.dmem (at' (B m) 1264) w = (coordWeights ch).take w

/-- **Cut 256**, stage `s` done: its value in RDI:R8. -/
structure At256 (C : Callees) (K k : Nat) (m : MachineData) (ch : List V) (w s : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 256)
  fx : Fix155 C K m ch st
  sg : St155 m w s st
  acc : pair (reg st.data .rdi) (reg st.data .r8) = stage (sqOf s) (csOf ch s) (baseOf ch w s)
  out : esAt st.data.dmem (at' (B m) 1264) w = (coordWeights ch).take w

/-- **Cut 268**, turn `w`'s image in RDI:R8, RDX frame 3336. -/
structure At268 (C : Callees) (K k : Nat) (m : MachineData) (ch : List V) (w : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 268)
  fx : Fix155 C K m ch st
  lt : w < 128
  w48 : word st.data.dmem (at' (B m) 48) = BitVec.ofNat 64 w
  rdx : reg st.data .rdx = at' (B m) 3336
  img : pair (reg st.data .rdi) (reg st.data .r8) = applyMap ch (BitVec.ofNat 128 (2 ^ w))
  out : esAt st.data.dmem (at' (B m) 1264) w = (coordWeights ch).take w

/-- **A squaring** (`try_map(reduce)`), to cut 238. -/
def H209a (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ ch w s j i st, At209 C K k m ch w s j i st → Eventually stepX (At238 C K k m ch w s j i) st

/-- **The squarings' loop test**: the next squaring, or the coefficient done. -/
def H238 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ ch w s j i st, At238 C K k m ch w s j i st →
    Eventually stepX (fun st' => At209 C K k m ch w s j (i + 1) st' ∨ At242 C K k m ch w s j st') st

/-- **A coefficient's end**: the next coefficient, or the stage done. -/
def H242 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ ch w s j st, At242 C K k m ch w s j st →
    Eventually stepX (fun st' => At195 C K k m ch w s (j + 1) st' ∨ At256 C K k m ch w s st') st

/-- **A stage's end**: the next stage, or the image done. -/
def H256 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ ch w s st, At256 C K k m ch w s st →
    Eventually stepX (fun st' => (s = 0 ∧ At179 C K k m ch w 1 st') ∨ At268 C K k m ch w st') st

/-- **The image stored**: the next turn, or the copy to cut 281. -/
def H268 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ ch w st, At268 C K k m ch w st →
    Eventually stepX (fun st' => At159 C K k m ch (w + 1) st' ∨ ∃ phi, At281 C K k m phi st') st

/-- **`H209` from its parts.** -/
theorem h209 {C : Callees} {K k : Nat} (ha : H209a C K k) (h238 : H238 C K k) (h242 : H242 C K k)
    (h256 : H256 C K k) (h268 : H268 C K k) : H209 C K k := by
  intro m hpre ch w s j i st a
  refine Eventually.bind (ha m hpre ch w s j i st a) fun st1 a1 => ?_
  refine Eventually.bind (h238 m hpre ch w s j i st1 a1) fun st2 a2 => ?_
  rcases a2 with a2 | a2
  · exact .done _ (.inl a2)
  refine Eventually.bind (h242 m hpre ch w s j st2 a2) fun st3 a3 => ?_
  rcases a3 with a3 | a3
  · exact .done _ (.inr (.inl a3))
  refine Eventually.bind (h256 m hpre ch w s st3 a3) fun st4 a4 => ?_
  rcases a4 with a4 | a4
  · exact .done _ (.inr (.inr (.inl a4)))
  exact Eventually.mono (h268 m hpre ch w st4 a4) fun st5 a5 => .inr (.inr (.inr a5))

end

end

end X86.Pilot.StackOpenHead
