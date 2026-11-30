module

public import X86.Pilot.WitPH317Q

/-!
# `Witness::prove`'s head: `eq_sums`' precondition at its call (directive 323)

`esPre`: the output slot at frame 8224, the instance as the point, the slices' block as the columns (each a chunk of
the committed words), the reduction tables, the window `stack + D + 944` bytes below the call within the callees'
stack. `slW`: the slices read at the call.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' esAt eAt)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept run_ok stkR nb2)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- `slot_log` is at least 5 (`25 segments` slots). -/
theorem slot5 {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R K m) :
    5 ≤ (shapeOf m).slotLog := by
  have h := shArith hpre.sh
  obtain ⟨h1, -, -, h4, -, -⟩ := h
  refine Classical.byContradiction fun hc => ?_
  have : 2 ^ (shapeOf m).slotLog ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **The slices at the call**: the walk to it wrote only the return address. -/
theorem slW {C : Callees} {R : Rep C} {K k : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {p : BitVec 64} {st st1 : MachineState} (a : M317 C R K k m seg rl p st) (h : CS m 8 st st1)
    {o : Nat} (ho : o + 8 ≤ cn m * 16) :
    word st1.data.dmem (p + BitVec.ofNat 64 o) = word st.data.dmem (p + BitVec.ofNat 64 o) := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have hbS : ∀ q, InRange (G m + BitVec.ofNat 64 24) 8 q → InRange (Stack K m).1 (Stack K m).2 q := fun q hq =>
    stack_in hpre (by omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
      (by rw [toNat_add_ofNat _ _ (by omega)]; omega) hq
  refine word_congr fun j hj => h.f1 _ fun hx => fresh_stk hK hpre (a.blk.fr (o + j) (by omega)) (hbS _ ?_)
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at hx

/-- **`eq_sums`' precondition** at its call. -/
theorem esPre {C : Callees} {R : Rep C} {K k : Nat} (hK : 400 ≤ K) {D : Nat} (hD : D + 1000 ≤ K) {m : MachineData}
    (hpre : Pre C R K m) {seg rl : List V} {p : BitVec 64} {st st1 : MachineState}
    (a : M317 C R K k m seg rl p st) (h : CS m 8 st st1)
    (hdi : EqSums.outOf st1.data = G m + BitVec.ofNat 64 8256) (hsi : EqSums.pP st1.data = instP m)
    (hdx : EqSums.nOf st1.data = (shapeOf m).nLog) (hcx : EqSums.cP st1.data = p)
    (hr8 : EqSums.cN st1.data = cn m)
    (hz32 : (Labels.label EqTabWalks.taskL).toBitVec.toNat < 2 ^ 32)
    (hz39 : (Labels.label EqSumsWalks.taskL).toBitVec.toNat < 2 ^ 32) : EqSums.Pre D st1.data := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have hga := gm.ga
  have bd := a.sb.hk.bd
  have blk := a.blk
  have hok := run_ok hpre
  obtain ⟨-, -, hst, hsl⟩ := shWords hpre
  have hs5 := slot5 hpre
  obtain ⟨hb1, hb2, hb3, hnn⟩ := nvBounds hpre
  have hcl := (cn_le hpre).2
  have hcp := cn_pos m
  have g1 : stack + D + 944 ≤ (G m).toNat + 24 := by omega_only [hg, a1, a2, h0, hD, hK]
  have g2 : (rspOf m).toNat - (stack + 87976 + K) ≤ (G m).toNat + 24 - (stack + D + 944) := by
    omega_only [hg, a1, a2, h0, hD]
  have g3 : (G m).toNat + 32 ≤ (rspOf m).toNat + 8 := by omega_only [hg, a1, a2]
  have g4 : (G m).toNat + 8256 + 24 ≤ 2 ^ 64 := by omega_only [hg, a1, a2, h8]
  have g5 : (rspOf m).toNat - (stack + 87976 + K) ≤ (G m).toNat + 8256 := by omega_only [hg, a1, a2]
  have g6 : (G m).toNat + 8256 + 24 ≤ (rspOf m).toNat + 8 := by omega_only [hg, a1, a2, h0]
  have hr1 : (rspOf st1.data).toNat = (G m).toNat + 24 := by rw [h.sp, toNat_add_ofNat _ _ (by omega_only [g4])]
  have hWn : (MallocKit.W (EqSums.fr D) st1.data).toNat = (G m).toNat + 24 - (stack + D + 944) := by
    unfold MallocKit.W; rw [EqSums.fr_eq, toNat_below (by omega_only [hr1, g1]), hr1]; omega_only []
  have eo : (G m + BitVec.ofNat 64 8256).toNat = (G m).toNat + 8256 := toNat_add_ofNat _ _ (by omega_only [g4])
  obtain ⟨wM, wN, wG⟩ := bd_stk hpre (by omega_only [hK]) bd (b := MallocKit.W (EqSums.fr D) st1.data)
    (n := stack + EqSums.fr D + 8) (by rw [hWn]; omega_only [g2]) (by rw [hWn, EqSums.fr_eq]; omega_only [g1, g3])
  obtain ⟨oM, oN, oG⟩ := bd_stk hpre (by omega_only [hK]) bd (b := G m + BitVec.ofNat 64 8256) (n := 24)
    (by rw [eo]; omega_only [g5]) (by rw [eo]; omega_only [g6])
  have hbS : ∀ q, InRange (G m + BitVec.ofNat 64 24) 8 q → InRange (Stack K m).1 (Stack K m).2 q := fun q hq =>
    stack_in hpre (by omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
      (by rw [toNat_add_ofNat _ _ (by omega)]; omega) hq
  -- to `st1` from the entry, for bytes outside the prover state's blocks
  have kp : ∀ q, ¬PsBlocks m q → (m.dmem.get? q).isSome → (st1.data.dmem.get? q).isSome := fun q hb hq =>
    h.k1 _ (bd.cf.kept q hb hq)
  have sub : ∀ {b : BitVec 64} {n : Nat}, Apart b n (Stack K m).1 (Stack K m).2 →
      Apart b n (MallocKit.W (EqSums.fr D) st1.data) (stack + EqSums.fr D + 8) := fun hA =>
    subApart (by omega_only [hK]) hpre hA (by rw [hWn]; omega_only [g2])
      (by rw [hWn, EqSums.fr_eq]; omega_only [g1, g3])
  -- the instance
  obtain ⟨iM, iN, iS, iG, -, -⟩ := hpre.inst
  rw [hok.1] at iM iN iS iG
  have iB : ∀ i < 16 * (shapeOf m).nLog, ¬PsBlocks m (instP m + BitVec.ofNat 64 i) := fun i hi =>
    hpre.roB _ (.inl (by rw [hok.1]; exact inRange_add iN hi))
  -- the committed words
  obtain ⟨cM0, cN0, cS0, cG0, -, -⟩ := hpre.cm
  have ecm : 8 * cmN m = 8 * nv m * cn m := by
    rw [hok.2]; unfold Shape.stackLog nv cn; rw [Nat.pow_add, Nat.mul_assoc]
  rw [ecm] at cM0 cN0 cS0 cG0
  have cmB : ∀ i < 8 * nv m * cn m, ¬PsBlocks m (cmP m + BitVec.ofNat 64 i) := fun i hi =>
    hpre.roB _ (.inr (by rw [ecm]; exact inRange_add cN0 hi))
  have col : ∀ t < cn m, 8 * nv m * t + 8 * nv m ≤ 8 * nv m * cn m := fun t ht => by
    have := Nat.mul_le_mul_left (8 * nv m) (show t + 1 ≤ cn m by omega)
    rw [Nat.mul_succ] at this
    exact this
  have hnv8 : 0 < 8 * nv m := by omega
  -- the slices
  have hcP : ∀ t < cn m, EqSums.colP st1.data t = cmP m + BitVec.ofNat 64 (8 * nv m * t) := fun t ht => by
    unfold EqSums.colP; rw [hcx, slW hK hpre a h (by omega)]; exact (a.wr t ht).1
  have hcL : ∀ t < cn m, EqSums.colL st1.data t = nv m := fun t ht => by
    unfold EqSums.colL; rw [hcx, slW hK hpre a h (by omega), (a.wr t ht).2, hnn, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have e16 : 16 * EqSums.cN st1.data = cn m * 16 := by rw [hr8, Nat.mul_comm]
  -- the tables
  have tbl : ∀ t ∈ [EqTab.T1, EqTab.T2, EqTab.T3, FieldMul.tableAddr], EqSums.Tb D st1.data t := fun t ht => by
    obtain ⟨tM, w0, w1⟩ := tbAt (by omega) hpre bd h.f1 hbS ht
    obtain ⟨⟨-, tN, tS, tG, -, -⟩, tA, -, -, -⟩ := hpre.tb t ht
    exact ⟨tM, tN, tA, w0, w1, sub tS, tG⟩
  refine ⟨⟨by rw [hr1, EqSums.fr_eq]; omega_only [g1], wM.of_kept h.k1, wN, wG,
    by rw [h.df, bd.cf.df]; exact hpre.stk.df⟩, by rw [hr1]; omega_only [hga], by rw [hdx]; omega_only [hst, hs5],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, by rw [hr8]; exact hcp,
    by rw [hr8]; omega_only [hcl], tbl _ (by simp), tbl _ (by simp), tbl _ (by simp), tbl _ (by simp), hz32, hz39⟩
  · rw [hsi, hdx]; exact fun i hi => kp _ (iB i hi) (iM i hi)
  · rw [hsi, hdx]; exact iN
  · rw [hsi, hdx]; exact sub iS
  · rw [hsi, hdx]; exact iG
  · rw [hdi]; exact oM.of_kept h.k1
  · rw [hdi]; exact oN
  · rw [hdi]; unfold Apart; rw [eo, hWn, EqSums.fr_eq]; omega
  · rw [hdi]; exact oG
  · rw [e16, hcx]; exact blk.map.of_kept h.k1
  · rw [e16, hcx]; exact blk.nw
  · rw [e16, hcx]
    exact freshApart hK hpre (by omega_only [hcp]) (by omega_only []) blk.fr (by rw [hWn]; omega_only [g2])
      (by rw [hWn, EqSums.fr_eq]; omega_only [g1, g3])
  · rw [e16, hcx]; exact blk.g
  · rw [hr8] at ht
    rw [hcP t ht, hcL t ht]
    exact fun i hi => kp _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact cmB _ (by have := col t ht; omega))
      (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact cM0 _ (by have := col t ht; omega))
  · rw [hr8] at ht
    rw [hcP t ht, hcL t ht]
    exact cN0.shift (col t ht) hnv8
  · rw [hr8] at ht
    rw [hcP t ht, hcL t ht]
    exact sub (apIn cN0 (col t ht) hnv8 cS0)
  · rw [hr8] at ht
    rw [hcP t ht, hcL t ht]
    exact apIn cN0 (col t ht) hnv8 cG0
  · rw [hr8] at ht
    rw [hcL t ht]; exact hb3

/-- **The columns at the call**: chunk `t`'s address and `2 ^ n_log`. -/
theorem colAt {C : Callees} {R : Rep C} {K k : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {p : BitVec 64} {st st1 : MachineState} (a : M317 C R K k m seg rl p st) (h : CS m 8 st st1)
    (hcx : EqSums.cP st1.data = p) {t : Nat} (ht : t < cn m) :
    EqSums.colP st1.data t = cmP m + BitVec.ofNat 64 (8 * nv m * t) ∧ EqSums.colL st1.data t = nv m := by
  obtain ⟨hb1, hb2, hb3, hnn⟩ := nvBounds hpre
  refine ⟨?_, ?_⟩
  · unfold EqSums.colP; rw [hcx, slW hK hpre a h (by omega)]; exact (a.wr t ht).1
  · unfold EqSums.colL; rw [hcx, slW hK hpre a h (by omega), (a.wr t ht).2, hnn, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)

/-- **A read-only range outside the prover state's blocks** holds the entry's bytes at a call site. -/
theorem roSame1 {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} (bd : Body K m st) (h : CS m 8 st st1) {a : BitVec 64} {n : Nat} (hro : RO K m a n)
    (hb : ∀ q, InRange a n q → ¬PsBlocks m q) : ∀ q, InRange a n q → st1.data.dmem.get? q = m.dmem.get? q := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have hbS : ∀ q, InRange (G m + BitVec.ofNat 64 24) 8 q → InRange (Stack K m).1 (Stack K m).2 q := fun q hq =>
    stack_in hpre (by omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
      (by rw [toNat_add_ofNat _ _ (by omega)]; omega) hq
  intro q hq
  exact (h.f1 q fun hx => nb2 hro.2.2.1 hro.2.1 (stkR hpre (by omega)).2.1 hq (hbS q hx)).trans
    (WitPHead.roSame (by omega) hpre bd hro hb q hq)

end

end

end X86.Pilot.WitPHead
