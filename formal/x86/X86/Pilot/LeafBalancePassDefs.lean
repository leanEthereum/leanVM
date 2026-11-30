module

public import X86.Pilot.LeafBalancePassRN
public import X86.Pilot.LeafBalanceSpLoop

/-!
# `prove_balance`: the pass's setup (952 to the pass's `dispatch`), its cuts

`Layer::pass` after the spare buffers: the chunk `crate::chunk(groups)` (`chunkN`), each buffer's view (`Chunks::new`:
the width `64 chunk`, the count `cntN`), the tasks (`mxN`, the counts' max) and the blocks (`blkN`, at most `TASKS`),
the partials of `fold_reduce` (`192 blkN` bytes, none without a task), then `dispatch`. Cuts: `P979` (`r`'s tag and
splat written), `P1095` (at the call of `dispatch`: the closures, the views, the partials; frame 8 holds their
pointer, so `RN`). `QAg`/`keepQ`: what every cut of the setup keeps from `P952` through frame writes missing it.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)
open X86.Code.F.Leaf_prove_balance (code)

@[expose] public section

/-! ## The model's numbers -/

/-- `crate::chunk(n)`. -/
def chunkN (n : Nat) : Nat := if n < 1024 then max n 1 else 128
/-- The views' width. -/
def widN (L : LSt) : Nat := 64 * chunkN (grps L 3)
/-- Tree `t`'s count of chunks. -/
def cntN (L : LSt) (t : Nat) : Nat := (spLen L t + widN L - 1) / widN L
/-- The tasks: the counts' max. -/
def mxN (L : LSt) : Nat := max (max (cntN L 0) (cntN L 1)) (cntN L 2)
/-- `fold_reduce`'s blocks. -/
def blkN (L : LSt) : Nat := min (mxN L) 128

/-! ## What the setup keeps -/

/-- The frame ranges `P952`'s words, `eq` and the spare buffers' headers read. -/
def QAg (m : MachineData) (d d' : DataMem) : Prop :=
  Ag d d' (fa m 16) 8 ∧ Ag d d' (fa m 56) 8 ∧ Ag d d' (fa m 376) 24 ∧ Ag d d' (fa m 544) 72 ∧
    Ag d d' (fa m 632) 16 ∧ Ag d d' (fa m 1816) 56

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData}

/-- A frame range a walk's writes miss agrees. -/
theorem fwAg (hK : 32 ≤ K) (hpre : Pre C I K m) {lim : List (Nat × Nat × Nat)} {d d' : DataMem}
    (hf : SameOutside d d' (FW m lim)) {o n : Nat} (ho : o + n ≤ 2368)
    (hav : (lim.all fun p => decide (p.2.2 ≤ o + 32) || decide (o + n + 32 ≤ p.2.1)) = true) :
    Ag d d' (fa m o) n := fun q hq => hf q fun ⟨w, hw, a1, a2⟩ => by
  obtain ⟨e0, eB⟩ := b0_toNat hpre hK
  have l := List.all_eq_true.mp hav w hw
  simp only [Bool.or_eq_true, decide_eq_true_eq] at l
  rw [inF_iff hpre (by omega)] at hq
  omega

/-- The writes a setup walk may make: missing `QAg`'s ranges. -/
def limQ (lim : List (Nat × Nat × Nat)) : Bool :=
  [(16, 8), (56, 8), (376, 24), (544, 72), (632, 16), (1816, 56)].all fun r =>
    lim.all fun p => decide (p.2.2 ≤ r.1 + 32) || decide (r.1 + r.2 + 32 ≤ p.2.1)

theorem qag_fw (hK : 32 ≤ K) (hpre : Pre C I K m) {lim : List (Nat × Nat × Nat)} {d d' : DataMem}
    (hf : SameOutside d d' (FW m lim)) (hq : limQ lim = true) : QAg m d d' := by
  have g := List.all_eq_true.mp hq
  exact ⟨fwAg hK hpre hf (by decide) (g (16, 8) (by simp)), fwAg hK hpre hf (by decide) (g (56, 8) (by simp)),
    fwAg hK hpre hf (by decide) (g (376, 24) (by simp)), fwAg hK hpre hf (by decide) (g (544, 72) (by simp)),
    fwAg hK hpre hf (by decide) (g (632, 16) (by simp)), fwAg hK hpre hf (by decide) (g (1816, 56) (by simp))⟩

omit [XHost] in
/-- **`P952`'s words, `eq` and the spare buffers** through steps keeping `QAg`. -/
theorem keepQ {point : List V} {j : Nat} {d d' : DataMem} (hA : QAg m d d') {Z : List (BitVec 64 × Nat)}
    (hagL : ∀ r ∈ Z, Ag d d' r.1 r.2 ∧ (r.2 ≠ 0 → live d' r.1 = live d r.1))
    (hws : WordsAt d (B m) (spWs d m point j)) (heq : EqAt d m (eqOf point j)) (hZ : eqBlks d m (eqOf point j) ⊆ Z)
    (hsp : ∀ t' < 3, VecAt d (fa m (544 + 24 * t')) 16)
    (hspZ : ∀ t' < 3, blkR d (fa m (544 + 24 * t')) 16 ∈ Z) :
    WordsAt d' (B m) (spWs d' m point j) ∧ EqAt d' m (eqOf point j) ∧
      eqBlks d' m (eqOf point j) = eqBlks d m (eqOf point j) ∧
      ∀ t' < 3, VecAt d' (fa m (544 + 24 * t')) 16 ∧
        lenAt d' (fa m (544 + 24 * t')) = lenAt d (fa m (544 + 24 * t')) ∧
        blkR d' (fa m (544 + 24 * t')) 16 = blkR d (fa m (544 + 24 * t')) 16 := by
  obtain ⟨a16, a56, a376, a544, a632, a1816⟩ := hA
  have kw : ∀ {o n : Nat}, Ag d d' (fa m o) n → ∀ i, i + 8 ≤ n →
      word d' (fa m (o + i)) = word d (fa m (o + i)) :=
    fun ha i hi => by have := ha.word (o := i) hi; rwa [at_fa] at this
  have h384 : ptrAt d' (fa m 376) = ptrAt d (fa m 376) := by
    unfold ptrAt; rw [fa_add]; exact kw a376 8 (by decide)
  have hE : EqAt d' m (eqOf point j) ∧ eqBlks d' m (eqOf point j) = eqBlks d m (eqOf point j) := by
    revert heq hZ
    cases eqOf point j with
    | none =>
      intro heq _
      exact ⟨show word _ _ = _ from (kw a1816 0 (by decide)).trans heq, rfl⟩
    | some e =>
      intro heq hZ
      obtain ⟨l1, l2, h1, h2, w⟩ := heq
      have m1 : blkR d (fa m 1816) 16 ∈ Z := hZ (by simp [eqBlks])
      have m2 : blkR d (fa m 1840) 16 ∈ Z := hZ (by simp [eqBlks])
      have s1 : Ag d d' (fa m 1816) 24 := by have := a1816.sub (o := 0) (w := 24) (by decide); rwa [at_zero] at this
      have s2 : Ag d d' (fa m 1840) 24 := by have := a1816.sub (o := 24) (w := 24) (by decide); rwa [at_fa] at this
      have v1 := vec16_keep l1 s1 (hagL _ m1).1 (hagL _ m1).2
      have v2 := vec16_keep h1 s2 (hagL _ m2).1 (hagL _ m2).2
      exact ⟨⟨v1.1, v1.2.1.trans l2, v2.1, v2.2.1.trans h2, (kw a1816 48 (by decide)).trans w⟩,
        by simp only [eqBlks, v1.2.2.1, v2.2.2.1]⟩
  refine ⟨fun p hp => ?_, hE.1, hE.2, fun t' ht' => ?_⟩
  · simp only [spWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact (kw a16 0 (by decide)).trans (hws (16, _) (by simp [spWs]))
    · rw [h384]; exact (kw a56 0 (by decide)).trans (hws (56, _) (by simp [spWs]))
    · exact (kw a632 0 (by decide)).trans (hws (632, _) (by simp [spWs]))
    · exact (kw a632 8 (by decide)).trans (hws (640, _) (by simp [spWs]))
  have hh : Ag d d' (fa m (544 + 24 * t')) 24 := by
    have := a544.sub (o := 24 * t') (w := 24) (by omega); rwa [at_fa] at this
  have mZ := hspZ t' ht'
  have v := vec16_keep (hsp t' ht') hh (hagL _ mZ).1 (hagL _ mZ).2
  refine ⟨v.1, ?_, v.2.2.1⟩
  unfold lenAt
  rw [show fa m (544 + 24 * t') + BitVec.ofNat 64 16 = at' (fa m (544 + 24 * t')) 16 from rfl,
    hh.word (o := 16) (by decide)]

end

/-! ## The cuts -/

section
variable [XHost] [AllocModel]

variable (C : LeafBalanceModel.Callees) (I : In) (k K : Nat)

/-- **`r`'s tag and splat written** (979): R`AX` the chunk, R14 and R13 the frame's 160 and 864; the chunk at 648,
`r`'s tag byte at 1408, its splat at 1440 (eight values). -/
structure P979 (m : MachineData) (al : List V) (be : V) (point : List V) (ls : List (List (List V × Ones)))
    (lam : V) (j : Nat) (r : Option V) (L : LSt) (chi : List V) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 979)
  rc : RC C I K m al be point ls lam j r L chi st
  rax : reg st.data .rax = BitVec.ofNat 64 (chunkN (grps L 3))
  r14 : reg st.data .r14 = fa m 160
  r13 : reg st.data .r13 = fa m 864
  ws : WordsAt st.data.dmem (B m) (spWs st.data.dmem m point j ++ [(648, BitVec.ofNat 64 (chunkN (grps L 3)))])
  tag : st.data.dmem.get? (fa m 1408) = some (if r.isSome then 1 else 0)
  spl : ∀ x, r = some x → ∀ e < 8, word st.data.dmem (fa m (1440 + 16 * e)) = FieldPowers.lo x ∧
    word st.data.dmem (fa m (1448 + 16 * e)) = FieldPowers.hi x
  eq : EqAt st.data.dmem m (eqOf point j)
  sp : ∀ t' < 3, VecAt st.data.dmem (fa m (544 + 24 * t')) 16 ∧
    lenAt st.data.dmem (fa m (544 + 24 * t')) = spLen L t'
  own : Own K m st.data.dmem (rcBlks st.data.dmem m ++ spBlks st.data.dmem m ++ eqBlks st.data.dmem m (eqOf point j))

/-- The views of the spare buffers (frame 1568): pointer, width, length, count. -/
def viewWs (d : DataMem) (m : MachineData) (L : LSt) : List (Nat × BitVec 64) :=
  (List.range 3).flatMap fun t => [(1568 + 32 * t, ptrAt d (fa m (544 + 24 * t))),
    (1576 + 32 * t, BitVec.ofNat 64 (widN L)), (1584 + 32 * t, BitVec.ofNat 64 (spLen L t)),
    (1592 + 32 * t, BitVec.ofNat 64 (cntN L t))]

/-- The frame words at the pass's `dispatch`: `P979`'s, the tasks (656), the blocks (664), the partials `p` (8, and
`dispatch`'s closure's 32), their capacity (40), `dispatch`'s closure (672), the fold's environment (1088),
`Layer::pass`'s closure (1688), the views. -/
def passWs (d : DataMem) (m : MachineData) (point : List V) (j : Nat) (L : LSt) (p : BitVec 64) :
    List (Nat × BitVec 64) :=
  spWs d m point j ++ [(648, BitVec.ofNat 64 (chunkN (grps L 3))), (656, BitVec.ofNat 64 (mxN L)),
    (664, BitVec.ofNat 64 (blkN L)), (8, p), (40, BitVec.ofNat 64 (if mxN L = 0 then 0 else blkN L)),
    (672, fa m 79), (680, fa m 656), (688, fa m 664), (696, fa m 1088), (704, p), (1088, fa m 1568),
    (1096, fa m 1688), (1688, fa m 400), (1696, fa m 648), (1704, fa m 640), (1712, fa m 1408), (1720, fa m 632)] ++
    viewWs d m L

/-- The partials' block, with a task. -/
def parB (L : LSt) (p : BitVec 64) : List (BitVec 64 × Nat) := if mxN L = 0 then [] else [(p, 192 * blkN L)]

/-- **At the pass's `dispatch`** (1095): R`DI` the blocks, the task's label, the closure at 672 (R`DX`, R12), R`BX`
the partials' bytes, R15 the tasks; the partials `p` owned (dangling without a task). -/
structure P1095 (m : MachineData) (al : List V) (be : V) (point : List V) (ls : List (List (List V × Ones)))
    (lam : V) (j : Nat) (r : Option V) (L : LSt) (chi : List V) (p : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1095)
  rn : RN C I K m al be point ls lam j r L chi st
  rdi : reg st.data .rdi = BitVec.ofNat 64 (blkN L)
  rsi : DispatchKit.callOf st.data = Labels.label X86.Code.F.New_call_13.sym
  rdx : reg st.data .rdx = fa m 672
  r12 : reg st.data .r12 = fa m 672
  rbx : reg st.data .rbx = BitVec.ofNat 64 (192 * blkN L)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (mxN L)
  r14 : reg st.data .r14 = fa m 160
  r13 : reg st.data .r13 = fa m 864
  ws : WordsAt st.data.dmem (B m) (passWs st.data.dmem m point j L p)
  tag : st.data.dmem.get? (fa m 1408) = some (if r.isSome then 1 else 0)
  spl : ∀ x, r = some x → ∀ e < 8, word st.data.dmem (fa m (1440 + 16 * e)) = FieldPowers.lo x ∧
    word st.data.dmem (fa m (1448 + 16 * e)) = FieldPowers.hi x
  eq : EqAt st.data.dmem m (eqOf point j)
  sp : ∀ t' < 3, VecAt st.data.dmem (fa m (544 + 24 * t')) 16 ∧
    lenAt st.data.dmem (fa m (544 + 24 * t')) = spLen L t'
  own : Own K m st.data.dmem (rcBlks st.data.dmem m ++ (spBlks st.data.dmem m ++
    eqBlks st.data.dmem m (eqOf point j) ++ parB L p))
  p8 : mxN L = 0 → p = 8#64
  pG : mxN L ≠ 0 → p ≠ 0 ∧ Apart p (192 * blkN L) base size

variable (Kc Kg D : Nat)

/-- The round's end from a point (as `R952`'s). -/
def RoundEnd (m : MachineData) (al : List V) (be : V) (point : List V) (ls : List (List (List V × Ones)))
    (lam : V) (j : Nat) (chi : List V) (st' : MachineState) : Prop :=
  (∃ x L', j < point.length ∧ CS C I k K m al be point ls lam (j + 1) (some x) L' (chi ++ [x]) st') ∨
    (∃ p, CG C I k K m al be p (ls.map List.dropLast) st') ∨ (∃ p, CB C I k K m al be p 0 [] st')

/-- **The setup from `r`'s splat to the pass's `dispatch`** (979 to 1095). -/
def S979 : Prop := Placed code k → Calls C Kc Kg D → ∀ m, Pre C I K m → ∀ al be point ls lam j r L chi st,
  P979 C I k K m al be point ls lam j r L chi st →
  Eventually stepX (fun st' => ∃ p, P1095 C I k K m al be point ls lam j r L chi p st') st

/-- **The rest of a round from the pass's `dispatch`** (1095 to 872, 779 or 1441). -/
def R1095 : Prop := Placed code k → Calls C Kc Kg D → ∀ m, Pre C I K m → ∀ al be point ls lam j r L chi p st,
  P1095 C I k K m al be point ls lam j r L chi p st →
  Eventually stepX (RoundEnd C I k K m al be point ls lam j chi) st

end

end

end X86.Pilot.LeafBalanceRound
