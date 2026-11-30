module

public import X86.Pilot.LeafBalanceCuts

/-!
# `prove_balance`: a round (872 to 872, 779 or 1441) by its parts

`RoundOk` split at the spare buffers' loop (911, `.L…_115`): `SplitEq::new(&point[j + 1..])` (two `eq_table` calls,
or `None` past the last round) to the loop's head at tree 0 (`R872`), then the rest (`RRest`: the spare buffers, the
pass, the coefficients and the transcript, or the layer's end). `RC`: what every point of a round keeps from its cut
(the frame's words, the point, `chi`, the rows, the levels left, the transcript's rest).
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.StackOpenDefs (esAt vecE at' psOf)
open X86.Code.F.Leaf_prove_balance (code)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- `SplitEq` at 1816 (56 bytes: `lo` at 0, `hi` at 24, `lo_bits` at 48), `None` as the niche `-1` in `lo`'s
capacity. -/
def EqAt (d : DataMem) (m : MachineData) : Option SEq → Prop
  | none => word d (fa m 1816) = BitVec.ofNat 64 (2 ^ 64 - 1)
  | some e => VecAt d (fa m 1816) 16 ∧ vecE d (fa m 1816) = e.lo ∧ VecAt d (fa m 1840) 16 ∧
      vecE d (fa m 1840) = e.hi ∧ word d (fa m 1864) = BitVec.ofNat 64 e.loBits

/-- `SplitEq`'s blocks. -/
def eqBlks (d : DataMem) (m : MachineData) : Option SEq → List (BitVec 64 × Nat)
  | none => []
  | some _ => [blkR d (fa m 1816) 16, blkR d (fa m 1840) 16]

/-- `eq.as_ref()`: frame 1816 while a round is left, else null. -/
def eqRef (m : MachineData) (point : List V) (j : Nat) : BitVec 64 := if j < point.length then fa m 1816 else 0#64

/-- Tree `t`'s spare buffer's length in a pass: half its rows, to a multiple of `BLOCK`. -/
def spLen (L : LSt) (t : Nat) : Nat := nextMul ((L.rows.getD t []).length / 2) 128

/-- The groups of the trees before `t`. -/
def grps (L : LSt) (t : Nat) : Nat := ((List.range t).map fun t' => spLen L t' / 64).sum

/-- The blocks every point of a round owns: the trees', the point's, `chi`'s, the rows' and the levels left. -/
def rcBlks (d : DataMem) (m : MachineData) : List (BitVec 64 × Nat) :=
  treeBlks d (fa m 2080) ++ (word d (fa m 88), 16 * (word d (fa m 128)).toNat) :: blkR d (fa m 376) 16 ::
    (List.range 3).flatMap fun t => lvBlks d (fa m (400 + 48 * t)) ++ levBlks d (fa m (1728 + 24 * t))

/-- The spare buffers' blocks. -/
def spBlks (d : DataMem) (m : MachineData) : List (BitVec 64 × Nat) :=
  (List.range 3).map fun t => blkR d (fa m (544 + 24 * t)) 16

variable (C : LeafBalanceModel.Callees) (I : In) (k K : Nat)

/-- **What every point of a round keeps from its cut**: `CS`'s facts but the registers, the spare buffers and the
blocks. -/
structure RC (m : MachineData) (al : List V) (be : V) (point : List V) (ls : List (List (List V × Ones)))
    (lam : V) (j : Nat) (r : Option V) (L : LSt) (chi : List V) (st : MachineState) : Prop where
  bd : Body K m st
  le : j ≤ point.length
  n3 : ls.length = 3 ∧ L.rows.length = 3 ∧ L.ones.length = 3 ∧ RowsM L ∧ RM ls
  ws : WordsAt st.data.dmem (B m) [(24, FieldPowers.lo lam), (112, FieldPowers.hi lam),
    (32, BitVec.ofNat 64 point.length), (80, BitVec.ofNat 64 (muP I al be)), (96, BitVec.ofNat 64 (2 ^ 59 - 128)),
    (136, BitVec.ofNat 64 (stepOf (muP I al be) point))]
  rv : (word st.data.dmem (fa m 8) &&& 1#64) = (if r.isSome then 1#64 else 0#64) ∧
    ∀ x, r = some x → word st.data.dmem (fa m 104) = FieldPowers.lo x ∧
      word st.data.dmem (fa m 64) = FieldPowers.hi x
  pt : esAt st.data.dmem (word st.data.dmem (fa m 88)) point.length = point ∧
    point.length ≤ (word st.data.dmem (fa m 128)).toNat ∧ 16 * (word st.data.dmem (fa m 128)).toNat < 2 ^ 63
  chiV : VecAt st.data.dmem (fa m 376) 16 ∧ vecE st.data.dmem (fa m 376) = chi ∧ chi.length = j ∧
    point.length ≤ capAt st.data.dmem (fa m 376)
  rows : ∀ t < 3, LvAt st.data.dmem (fa m (400 + 48 * t)) (L.rows.getD t [], L.ones.getD t [])
  tr : TreesAt st.data.dmem m I al be
  lvs : ∀ t < 3, LevelsAt st.data.dmem (fa m (1728 + 24 * t)) ((ls.getD t []).dropLast)
  cont : ∃ n, CT0 C I m (((roundsM point lam (point.length + 1 - j) j r L chi).bind
    (layerFin (stepOf (muP I al be) point))).bind fun p =>
      (gkrM (muP I al be) n p (ls.map List.dropLast)).bind (bdryM C I al be)) st.data.dmem
  pb : ls.getD 0 [] ≠ [] ∧ point.length + 2 * (ls.getD 0 []).length ≤ 61
  pg : (word st.data.dmem (fa m 128)).toNat ≠ 0 →
    Apart (word st.data.dmem (fa m 88)) (16 * (word st.data.dmem (fa m 128)).toNat) base size

/-- **The spare buffers' loop** (911) at tree `t`: R13 `160 + 24 t`, R12 the groups so far, R14 the mask; `j` at 16,
`chi`'s pointer at 56, `eq`'s reference at 632, the span at 640; `eq` at 1816; the spare buffers before `t` sized for
the pass. -/
structure P911 (m : MachineData) (al : List V) (be : V) (point : List V) (ls : List (List (List V × Ones)))
    (lam : V) (j : Nat) (r : Option V) (L : LSt) (chi : List V) (t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 911)
  rc : RC C I K m al be point ls lam j r L chi st
  lt : t < 3
  r13 : reg st.data .r13 = BitVec.ofNat 64 (160 + 24 * t)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (grps L t)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (2 ^ 59 - 128)
  ws : WordsAt st.data.dmem (B m) [(16, BitVec.ofNat 64 j), (56, ptrAt st.data.dmem (fa m 376)),
    (632, eqRef m point j), (640, 32#64)]
  eq : EqAt st.data.dmem m (eqOf point j)
  sp : ∀ t' < 3, VecAt st.data.dmem (fa m (544 + 24 * t')) 16 ∧
    (t' < t → lenAt st.data.dmem (fa m (544 + 24 * t')) = spLen L t')
  own : Own K m st.data.dmem (rcBlks st.data.dmem m ++ spBlks st.data.dmem m ++ eqBlks st.data.dmem m (eqOf point j))

variable (Kc Kg D : Nat)

/-- **`SplitEq::new`** (872 to 911). -/
def R872 : Prop := Placed code k → Calls C Kc Kg D → ∀ m, Pre C I K m → ∀ al be point ls lam j r L chi st,
  CS C I k K m al be point ls lam j r L chi st → Eventually stepX (P911 C I k K m al be point ls lam j r L chi 0) st

/-- **The rest of a round** (911 to 872, 779 or 1441). -/
def RRest : Prop := Placed code k → Calls C Kc Kg D → ∀ m, Pre C I K m → ∀ al be point ls lam j r L chi st,
  P911 C I k K m al be point ls lam j r L chi 0 st →
  Eventually stepX (fun st' => (∃ x L', j < point.length ∧
      CS C I k K m al be point ls lam (j + 1) (some x) L' (chi ++ [x]) st') ∨
    (∃ p, CG C I k K m al be p (ls.map List.dropLast) st') ∨ (∃ p, CB C I k K m al be p 0 [] st')) st

variable {C I k K Kc Kg D}

/-- **A round from its parts.** -/
theorem roundOk (h872 : R872 C I k K Kc Kg D) (hrest : RRest C I k K Kc Kg D) : RoundOk C I k K Kc Kg D :=
  fun hp hc m hpre al be point ls lam j r L chi st h =>
    Eventually.bind (h872 hp hc m hpre al be point ls lam j r L chi st h) fun st1 h1 =>
      hrest hp hc m hpre al be point ls lam j r L chi st1 h1

end

end

end X86.Pilot.LeafBalanceRound
