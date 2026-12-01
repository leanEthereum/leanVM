module

public import X86.Pilot.WitPHCall2

/-!
# `Witness::prove`'s head: `eq_table(r)` at a call site, its precondition

A call site (`CS`) with the result slot at region 0's offset `o`, `r` (fewer than ten variables) apart from the
stack: `EqTab.Pre` (`eqtPre`), the window `Z D n` bytes below the call within the callees' stack. The reduction
tables come from `Pre.tb` (`tbAt`), a fresh block misses the stack (`fresh_stk`, `freshApart`).
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at')
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept stkR nb2)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **A byte the call allocated is off the stack.** -/
theorem fresh_stk {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {q : BitVec 64} (hm : m.dmem.get? q = none ∨ PsBlocks m q) : ¬InRange (Stack K m).1 (Stack K m).2 q := fun hs =>
  hm.elim (fun h' => by have := mapped_get (stkR hpre (by omega)).1 hs; rw [h'] at this; exact absurd this (by decide))
    (hpre.stkB q hs)

/-- **A block the call allocated is apart from a part of the stack.** -/
theorem freshApart {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {p b : BitVec 64} {n k : Nat} (hn : 0 < n) (hk : 0 < k)
    (hf : ∀ i < n, m.dmem.get? (p + BitVec.ofNat 64 i) = none ∨ PsBlocks m (p + BitVec.ofNat 64 i))
    (h1 : (rspOf m).toNat - (stack + 87976 + K) ≤ b.toNat) (h2 : b.toNat + k ≤ (rspOf m).toNat + 8) :
    Apart p n b k := by
  have hbn := (stackPart hpre h1 h2).2.1
  refine (apart_of_out hbn hk hn fun i hi hx => fresh_stk hK hpre (hf i hi) (stack_in hpre (by omega) h1 h2 hx)).symm

/-- **A reduction table at a call site** reached from a cut by writes on the stack: data memory, its words the
entry's. -/
theorem tbAt {C : Callees} {R : Rep C} {K : Nat} (hK : 32 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} (bd : Body K m st) {L : Nat} {b : BitVec 64}
    (hf1 : SameOutside st.data.dmem st1.data.dmem (InRange b L))
    (hbS : ∀ q, InRange b L q → InRange (Stack K m).1 (Stack K m).2 q)
    {t : BitVec 64} (ht : t ∈ [EqTab.T1, EqTab.T2, EqTab.T3, FieldMul.tableAddr]) :
    Mapped st1.data.dmem t 16 ∧ word st1.data.dmem t = BitVec.ofNat 64 VecLanes.G0 ∧
      word st1.data.dmem (t + BitVec.ofNat 64 8) = BitVec.ofNat 64 VecLanes.G1 := by
  obtain ⟨⟨tM, tN, tS, tG, tO, tP⟩, -, w0, w1, tB⟩ := hpre.tb t ht
  have sN := (stkR hpre hK).2.1
  have hs : ∀ q, InRange t 16 q → st1.data.dmem.get? q = m.dmem.get? q := fun q hq => by
    rw [hf1 q fun hx => nb2 tS tN sN hq (hbS q hx)]
    refine bd.fr q fun hw => ?_
    rcases hw with h' | h' | h' | h' | h' | h'
    · exact nb2 tO tN hpre.oN hq h'
    · exact nb2 tP tN hpre.psN hq h'
    · exact nb2 tS tN sN hq h'
    · exact nb2 tG tN base_nw hq h'
    · have := mapped_get tM hq; rw [h'] at this; exact absurd this (by decide)
    · exact tB q hq h'
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · rw [hs _ (inRange_add tN hi)]; exact tM i hi
  · rw [← w0]; exact word_congr fun j hj => hs _ (inRange_add tN (by omega))
  · rw [← w1]
    exact word_congr fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hs _ (inRange_add tN (by omega))

/-- A range apart from the stack is apart from a part of it. -/
theorem subApart {C : Callees} {R : Rep C} {K : Nat} (hK : 32 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {a b : BitVec 64} {n k : Nat} (hA : Apart a n (Stack K m).1 (Stack K m).2)
    (h1 : (rspOf m).toNat - (stack + 87976 + K) ≤ b.toNat) (h2 : b.toNat + k ≤ (rspOf m).toNat + 8) :
    Apart a n b k := by
  have gm := geo hpre hK
  have hs1 := gm.s1
  have hs2 := gm.s2
  unfold Apart at hA ⊢
  rw [hs1, hs2] at hA
  omega

/-- **`eq_table`'s precondition at a call site**: the result slot at region 0's offset `o`, `r` (`0 < n < 10`
elements) apart from the stack. -/
theorem eqtPre {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {D : Nat} (hD : D + 200 ≤ K) {m : MachineData}
    (hpre : Pre C R K m) {st st1 : MachineState} (bd : Body K m st) {L : Nat} (h : CS m L st st1) {o n : Nat}
    (ho1 : 32 ≤ o) (ho2 : o + 24 ≤ 87936) (hdi : EqTableSerial.outOf st1.data = G m + BitVec.ofNat 64 o)
    (hdx : EqTableSerial.nOf st1.data = n) (hn0 : 0 < n) (hn : n < 10)
    (hrM : Mapped st1.data.dmem (EqTableSerial.rP st1.data) (16 * n))
    (hrN : NoWrap (EqTableSerial.rP st1.data) (16 * n))
    (hrG : Apart (EqTableSerial.rP st1.data) (16 * n) base size)
    (hrS : Apart (EqTableSerial.rP st1.data) (16 * n) (Stack K m).1 (Stack K m).2)
    (hz : (Labels.label EqTabWalks.taskL).toBitVec.toNat < 2 ^ 32) : EqTab.Pre D st1.data := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have hga := gm.ga
  have hL := h.L2
  have hZ : EqTab.Z D (EqTableSerial.nOf st1.data) = stack + D + 176 := by
    unfold EqTab.Z; rw [hdx, Nat.div_eq_of_lt hn]; omega
  have hr1 : (rspOf st1.data).toNat = (G m).toNat + 24 := by rw [h.sp, toNat_add_ofNat _ _ (by omega)]
  have hKD : (EqTab.K D st1.data).toNat = (G m).toNat + 24 - (stack + D + 176) := by
    unfold EqTab.K; rw [hZ, toNat_below (by omega), hr1]
  have eo : (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := toNat_add_ofNat _ _ (by omega)
  obtain ⟨wM, wN, wG⟩ := bd_stk hpre (by omega) bd (b := EqTab.K D st1.data) (n := stack + D + 176 + 8)
    (by rw [hKD]; omega) (by rw [hKD]; omega)
  obtain ⟨oM, oN, oG⟩ := bd_stk hpre (by omega) bd (b := G m + BitVec.ofNat 64 o) (n := 24)
    (by rw [eo]; omega) (by rw [eo]; omega)
  have hbS : ∀ q, InRange (G m + BitVec.ofNat 64 24) L q → InRange (Stack K m).1 (Stack K m).2 q := fun q hq =>
    stack_in hpre (by omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
      (by rw [toNat_add_ofNat _ _ (by omega)]; omega) hq
  have tbl : ∀ t ∈ [EqTab.T1, EqTab.T2, EqTab.T3, FieldMul.tableAddr], EqTab.Tbl D st1.data t := fun t ht => by
    obtain ⟨tM, w0, w1⟩ := tbAt (by omega) hpre bd h.f1 hbS ht
    obtain ⟨⟨-, tN, tS, tG, -, -⟩, tA, -, -, -⟩ := hpre.tb t ht
    refine ⟨tM, tN, tA, w0, w1, ?_, tG, ?_⟩
    · rw [hZ]; exact subApart (by omega) hpre tS (by rw [hKD]; omega) (by rw [hKD]; omega)
    · show Apart t 16 (EqTableSerial.outOf st1.data) 24
      rw [hdi]; exact subApart (by omega) hpre tS (by rw [eo]; omega) (by rw [eo]; omega)
  refine ⟨by rw [hZ, hr1]; omega, by rw [hr1]; omega, ?_, ?_, ?_, by rw [hdx]; omega, ?_, ?_, ?_, ?_,
    by rw [hdx]; exact hrM,
    by rw [hdx]; exact hrN, ?_, by rw [hdx]; exact hrG, ?_, tbl _ (by simp), tbl _ (by simp), tbl _ (by simp), ?_, hz⟩
  · rw [hZ]; exact wM.of_kept h.k1
  · rw [hZ]; exact wN
  · rw [hZ]; exact wG
  · show Mapped st1.data.dmem (EqTableSerial.outOf st1.data) 24
    rw [hdi]; exact oM.of_kept h.k1
  · show NoWrap (EqTableSerial.outOf st1.data) 24
    rw [hdi]; exact oN
  · show Apart (EqTableSerial.outOf st1.data) 24 (EqTab.K D st1.data) (EqTab.Z D (EqTableSerial.nOf st1.data) + 8)
    rw [hdi, hZ]; unfold Apart; rw [eo, hKD]; omega
  · show Apart (EqTableSerial.outOf st1.data) 24 base size
    rw [hdi]; exact oG
  · rw [hZ, hdx]
    exact subApart (by omega) hpre hrS (by rw [hKD]; omega) (by rw [hKD]; omega)
  · show Apart (EqTableSerial.rP st1.data) (16 * EqTableSerial.nOf st1.data) (EqTableSerial.outOf st1.data) 24
    rw [hdi, hdx]
    exact subApart (by omega) hpre hrS (by rw [eo]; omega) (by rw [eo]; omega)
  · rw [h.df, bd.cf.df]; exact hpre.stk.df

end

end

end X86.Pilot.WitPHead
