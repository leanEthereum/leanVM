module

public import X86.Pilot.LeafBalanceCongr
public import X86.Pilot.LeafBalanceKit

/-!
# `prove_balance`: a layer's start (779 to 872) by its calls

`LayerOk` split at its four calls: the tops popped and copied to frame 400 (`memcpy`, back at 835), the spare buffers
and `grind(0)` (back at 850), `λ`'s `sample` (back at 852), `chi`'s block (`__rust_alloc`, or none for an empty
point) to the round's cut. `LC`: what the three points between them share (the layer's rows at `400 + 48 t`, the
levels left at `1728 + 24 t`, the point's vector at 88 and 128, the step at 136).
-/

namespace X86.Pilot.LeafBalanceLayer

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceCallees X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.StackOpenDefs (esAt vecE at' psOf)
open X86.Code.F.Leaf_prove_balance (code)

@[expose] public section

theorem lo_pair (a b : BitVec 64) : FieldPowers.lo (pair a b) = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [FieldPowers.lo, pair, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

theorem hi_pair (a b : BitVec 64) : FieldPowers.hi (pair a b) = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [FieldPowers.hi, pair, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi]

section
variable [XHost] [AllocModel]

variable (C : LeafBalanceModel.Callees) (I : In) (k K : Nat)

/-- The blocks a layer's start owns: the trees', the point's, the rows' and the levels left. -/
def lcBlks (d : DataMem) (m : MachineData) : List (BitVec 64 × Nat) :=
  treeBlks d (fa m 2080) ++ (word d (fa m 88), 16 * (word d (fa m 128)).toNat) ::
    (List.range 3).flatMap fun t => lvBlks d (fa m (400 + 48 * t)) ++ levBlks d (fa m (1728 + 24 * t))

/-- **What the points of a layer's start share**: R12 the point's length, the rows popped at `400 + 48 t`, the levels
left at `1728 + 24 t`, the point's vector at 88 (pointer) and 128 (capacity), the step at 136, R14 the mask
`2^59 - 128`. -/
structure LC (m : MachineData) (al : List V) (be : V) (point : List V) (ls : List (List (List V × Ones)))
    (st : MachineState) : Prop where
  bd : Body K m st
  ne : ls.getD 0 [] ≠ []
  n3 : ls.length = 3 ∧ RM ls
  eqn : ∀ t < 3, (ls.getD t []).length = (ls.getD 0 []).length
  r12 : reg st.data .r12 = BitVec.ofNat 64 point.length
  ws : WordsAt st.data.dmem (B m) [(80, BitVec.ofNat 64 (muP I al be)), (96, BitVec.ofNat 64 (2 ^ 59 - 128)),
    (136, BitVec.ofNat 64 (stepOf (muP I al be) point))]
  pt : esAt st.data.dmem (word st.data.dmem (fa m 88)) point.length = point ∧
    point.length ≤ (word st.data.dmem (fa m 128)).toNat ∧ 16 * (word st.data.dmem (fa m 128)).toNat < 2 ^ 63
  rows : ∀ t < 3, LvAt st.data.dmem (fa m (400 + 48 * t)) ((popL ls).rows.getD t [], (popL ls).ones.getD t [])
  tr : TreesAt st.data.dmem m I al be
  lvs : ∀ t < 3, LevelsAt st.data.dmem (fa m (1728 + 24 * t)) ((ls.getD t []).dropLast)
  own : Own K m st.data.dmem (lcBlks st.data.dmem m)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (2 ^ 59 - 128)
  pb : point.length + 2 * (ls.getD 0 []).length ≤ 61
  pg : (word st.data.dmem (fa m 128)).toNat ≠ 0 →
    Apart (word st.data.dmem (fa m 88)) (16 * (word st.data.dmem (fa m 128)).toNat) base size

/-- The rest from a layer's start: the layers' loop. -/
def contG (m : MachineData) (al : List V) (be : V) (point : List V) (ls : List (List (List V × Ones)))
    (d : DataMem) : Prop :=
  ∃ n, CT0 C I m ((gkrM (muP I al be) n point ls).bind (bdryM C I al be)) d

/-- **Back from `memcpy`** (835): the rows popped and copied. -/
structure A835 (m : MachineData) (al : List V) (be : V) (point : List V) (ls : List (List (List V × Ones)))
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 835)
  lc : LC I K m al be point ls st
  cont : contG C I m al be point ls st.data.dmem

/-- The spare buffers at `544 + 24 t`: empty (capacity and length zero, pointer 8). -/
def SpareAt (d : DataMem) (m : MachineData) : Prop :=
  ∀ t < 3, word d (fa m (544 + 24 * t)) = 0 ∧ word d (fa m (552 + 24 * t)) = 8#64 ∧
    word d (fa m (560 + 24 * t)) = 0

/-- **Back from `grind(0)`** (850): the spare buffers empty, RBX the prover state. -/
structure A850 (m : MachineData) (al : List V) (be : V) (point : List V) (ls : List (List (List V × Ones)))
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 850)
  lc : LC I K m al be point ls st
  rbx : reg st.data .rbx = psR m
  sp : SpareAt st.data.dmem m
  cont : contG C I m al be point ls st.data.dmem

/-- **Back from `λ`'s `sample`** (852): `λ` in RDX:RAX, the rest from the first round. -/
structure A852 (m : MachineData) (al : List V) (be : V) (point : List V) (ls : List (List (List V × Ones)))
    (lam : V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 852)
  lc : LC I K m al be point ls st
  rax : reg st.data .rax = FieldPowers.lo lam
  rdx : reg st.data .rdx = FieldPowers.hi lam
  sp : SpareAt st.data.dmem m
  cont : ∃ n, CT0 C I m (((roundsM point lam (point.length + 1 - 0) 0 none (popL ls) []).bind
    (layerFin (stepOf (muP I al be) point))).bind fun p =>
      (gkrM (muP I al be) n p (ls.map List.dropLast)).bind (bdryM C I al be)) st.data.dmem

variable (Kc Kg D : Nat)

/-- **The tops popped** (779 to 835). -/
def L779 : Prop := Placed code k → Calls C Kc Kg D → ∀ m, Pre C I K m → ∀ al be point ls st,
  CG C I k K m al be point ls st → Eventually stepX (A835 C I k K m al be point ls) st

/-- **The spare buffers and `grind(0)`** (835 to 850). -/
def L835 : Prop := Placed code k → Calls C Kc Kg D → ∀ m, Pre C I K m → ∀ al be point ls st,
  A835 C I k K m al be point ls st → Eventually stepX (A850 C I k K m al be point ls) st

/-- **`λ`** (850 to 852). -/
def L850 : Prop := Placed code k → Calls C Kc Kg D → ∀ m, Pre C I K m → ∀ al be point ls st,
  A850 C I k K m al be point ls st → Eventually stepX (fun st' => ∃ lam, A852 C I k K m al be point ls lam st') st

/-- **`chi`'s block** (852 to 872). -/
def L852 : Prop := Placed code k → Calls C Kc Kg D → ∀ m, Pre C I K m → ∀ al be point ls lam st,
  A852 C I k K m al be point ls lam st →
  Eventually stepX (CS C I k K m al be point ls lam 0 none (popL ls) []) st

variable {C I k K Kc Kg D}

/-- **A layer's start from its four parts.** -/
theorem layerOk (h779 : L779 C I k K Kc Kg D) (h835 : L835 C I k K Kc Kg D) (h850 : L850 C I k K Kc Kg D)
    (h852 : L852 C I k K Kc Kg D) : LayerOk C I k K Kc Kg D := by
  intro hp hc m hpre al be point ls st h
  refine Eventually.bind (h779 hp hc m hpre al be point ls st h) fun st1 a1 => ?_
  refine Eventually.bind (h835 hp hc m hpre al be point ls st1 a1) fun st2 a2 => ?_
  refine Eventually.bind (h850 hp hc m hpre al be point ls st2 a2) fun st3 ⟨lam, a3⟩ => ?_
  exact Eventually.mono (h852 hp hc m hpre al be point ls lam st3 a3) fun st' h' => ⟨lam, h'⟩

end

end

end X86.Pilot.LeafBalanceLayer
