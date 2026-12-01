module

public import X86.Pilot.LiftModel
public import X86.Spec.EnvKit
public import X86.Spec.CallStep

/-!
# `stack_open::basis::Terms::lift`'s pool task (`New_call_31`): geometry and what a step keeps

The frame's place below the saves (`geo`), the precondition's objects by name (`fxK` to `fxG`, `Sep`, the variable
objects `vPc` to `vTab`), the frame bytes a step writes (`LW`) and what `Base` and `Blk` keep through them, an input
word kept (`keepIn`), a walk's frame by its ranges (`walk_lw`, `walk_avoid`), the frame's environment (`envG`,
`matchSM`).
-/

namespace X86.Pilot.LiftGeo

open X86.Sym X86.Pilot.LiftWalks X86.Pilot.LiftModel

@[expose] public section

/-- A word outside a frame keeps its value. -/
theorem keepW {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {a : BitVec 64}
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hX : ∀ p, X p → p.toNat < a.toNat ∨ a.toNat + 8 ≤ p.toNat) : word d' a = word d a :=
  hf.word fun i hi h => by
    have := hX _ h
    rw [toNat_add_ofNat _ _ (by omega)] at this
    omega

theorem toN (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem lt64 {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem offA (b : BitVec 64) (x y : Nat) : b + BitVec.ofNat 64 x + BitVec.ofNat 64 y = b + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem word_zero_of {d : DataMem} {a : BitVec 64} {n : Nat} (h : bytesOf d a n = List.replicate n 0)
    (hm : Mapped d a n) {o : Nat} (ho : o + 8 ≤ n) : word d (a + BitVec.ofNat 64 o) = 0 := by
  have hget : ∀ i < 8, d.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = some ((fun _ => (0 : UInt8)) i) :=
    fun i hi => by
      rw [← add_ofNat_add]
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm (o + i) (by omega))
      have hb := congrArg (fun l => l[o + i]?) h
      simp only [bytesOf, List.getElem?_map, List.getElem?_range (show o + i < n by omega), Option.map_some, hy,
        Option.getD_some, List.getElem?_replicate, show o + i < n by omega, ↓reduceIte] at hb
      rw [hy, hb]
  unfold word
  rw [loadInt_of_get? _ _ 8 _ hget]
  rfl

section
variable [XHostV]

theorem fxK {m : MachineData} (hpre : Pre m) :
    Mapped m.dmem (T m) 2920 ∧ NoWrap (T m) 2920 :=
  hpre.fixed (T m, 2920) (by simp [fixedObjs])
theorem fxO {m : MachineData} (hpre : Pre m) :
    Mapped m.dmem (outV m (sOf m)) (1024 * (eOf m - sOf m)) ∧ NoWrap (outV m (sOf m)) (1024 * (eOf m - sOf m)) :=
  hpre.fixed (outV m (sOf m), (1024 * (eOf m - sOf m))) (by simp [fixedObjs])
theorem fxC {m : MachineData} (hpre : Pre m) :
    Mapped m.dmem (clOf m) 40 ∧ NoWrap (clOf m) 40 :=
  hpre.fixed (clOf m, 40) (by simp [fixedObjs])
theorem fxR {m : MachineData} (hpre : Pre m) :
    Mapped m.dmem (termsP m) 72 ∧ NoWrap (termsP m) 72 :=
  hpre.fixed (termsP m, 72) (by simp [fixedObjs])
theorem fxL {m : MachineData} (hpre : Pre m) :
    Mapped m.dmem (claimsP m) (40 * claimsN m) ∧ NoWrap (claimsP m) (40 * claimsN m) :=
  hpre.fixed (claimsP m, (40 * claimsN m)) (by simp [fixedObjs])
theorem fxP {m : MachineData} (hpre : Pre m) :
    Mapped m.dmem (patsP m) (1048 * patsN m) ∧ NoWrap (patsP m) (1048 * patsN m) :=
  hpre.fixed (patsP m, (1048 * patsN m)) (by simp [fixedObjs])
theorem fxA {m : MachineData} (hpre : Pre m) :
    Mapped m.dmem (aP m) (16 * aN m) ∧ NoWrap (aP m) (16 * aN m) :=
  hpre.fixed (aP m, (16 * aN m)) (by simp [fixedObjs])
theorem fxH {m : MachineData} (hpre : Pre m) :
    Mapped m.dmem (ringsP m) 24 ∧ NoWrap (ringsP m) 24 :=
  hpre.fixed (ringsP m, 24) (by simp [fixedObjs])
theorem fxV {m : MachineData} (hpre : Pre m) :
    Mapped m.dmem (rvP m) (88 * ringsN m) ∧ NoWrap (rvP m) (88 * ringsN m) :=
  hpre.fixed (rvP m, (88 * ringsN m)) (by simp [fixedObjs])
theorem fxF {m : MachineData} (hpre : Pre m) :
    Mapped m.dmem (FieldMul.tableAddr) 16 ∧ NoWrap (FieldMul.tableAddr) 16 :=
  hpre.fixed (FieldMul.tableAddr, 16) (by simp [fixedObjs])
theorem fxG {m : MachineData} (hpre : Pre m) :
    Mapped m.dmem (AccReduce.T) 16 ∧ NoWrap (AccReduce.T) 16 :=
  hpre.fixed (AccReduce.T, 16) (by simp [fixedObjs])

/-- The fixed objects pairwise apart, by name (`k` the stack, `o` the output, `c` the closure, `r` `Terms`, `l` the
claims, `p` the patterns, `a` `a`, `h` the rings' header, `v` their entries, `f` and `g` the tables). -/
structure Sep (m : MachineData) : Prop where
  kO : Apart (T m) 2920 (outV m (sOf m)) (1024 * (eOf m - sOf m))
  kC : Apart (T m) 2920 (clOf m) 40
  kR : Apart (T m) 2920 (termsP m) 72
  kL : Apart (T m) 2920 (claimsP m) (40 * claimsN m)
  kP : Apart (T m) 2920 (patsP m) (1048 * patsN m)
  kA : Apart (T m) 2920 (aP m) (16 * aN m)
  kH : Apart (T m) 2920 (ringsP m) 24
  kV : Apart (T m) 2920 (rvP m) (88 * ringsN m)
  kF : Apart (T m) 2920 (FieldMul.tableAddr) 16
  kG : Apart (T m) 2920 (AccReduce.T) 16
  oC : Apart (outV m (sOf m)) (1024 * (eOf m - sOf m)) (clOf m) 40
  oR : Apart (outV m (sOf m)) (1024 * (eOf m - sOf m)) (termsP m) 72
  oL : Apart (outV m (sOf m)) (1024 * (eOf m - sOf m)) (claimsP m) (40 * claimsN m)
  oP : Apart (outV m (sOf m)) (1024 * (eOf m - sOf m)) (patsP m) (1048 * patsN m)
  oA : Apart (outV m (sOf m)) (1024 * (eOf m - sOf m)) (aP m) (16 * aN m)
  oH : Apart (outV m (sOf m)) (1024 * (eOf m - sOf m)) (ringsP m) 24
  oV : Apart (outV m (sOf m)) (1024 * (eOf m - sOf m)) (rvP m) (88 * ringsN m)
  oF : Apart (outV m (sOf m)) (1024 * (eOf m - sOf m)) (FieldMul.tableAddr) 16
  oG : Apart (outV m (sOf m)) (1024 * (eOf m - sOf m)) (AccReduce.T) 16
  cR : Apart (clOf m) 40 (termsP m) 72
  cL : Apart (clOf m) 40 (claimsP m) (40 * claimsN m)
  cP : Apart (clOf m) 40 (patsP m) (1048 * patsN m)
  cA : Apart (clOf m) 40 (aP m) (16 * aN m)
  cH : Apart (clOf m) 40 (ringsP m) 24
  cV : Apart (clOf m) 40 (rvP m) (88 * ringsN m)
  cF : Apart (clOf m) 40 (FieldMul.tableAddr) 16
  cG : Apart (clOf m) 40 (AccReduce.T) 16
  rL : Apart (termsP m) 72 (claimsP m) (40 * claimsN m)
  rP : Apart (termsP m) 72 (patsP m) (1048 * patsN m)
  rA : Apart (termsP m) 72 (aP m) (16 * aN m)
  rH : Apart (termsP m) 72 (ringsP m) 24
  rV : Apart (termsP m) 72 (rvP m) (88 * ringsN m)
  rF : Apart (termsP m) 72 (FieldMul.tableAddr) 16
  rG : Apart (termsP m) 72 (AccReduce.T) 16
  lP : Apart (claimsP m) (40 * claimsN m) (patsP m) (1048 * patsN m)
  lA : Apart (claimsP m) (40 * claimsN m) (aP m) (16 * aN m)
  lH : Apart (claimsP m) (40 * claimsN m) (ringsP m) 24
  lV : Apart (claimsP m) (40 * claimsN m) (rvP m) (88 * ringsN m)
  lF : Apart (claimsP m) (40 * claimsN m) (FieldMul.tableAddr) 16
  lG : Apart (claimsP m) (40 * claimsN m) (AccReduce.T) 16
  pA : Apart (patsP m) (1048 * patsN m) (aP m) (16 * aN m)
  pH : Apart (patsP m) (1048 * patsN m) (ringsP m) 24
  pV : Apart (patsP m) (1048 * patsN m) (rvP m) (88 * ringsN m)
  pF : Apart (patsP m) (1048 * patsN m) (FieldMul.tableAddr) 16
  pG : Apart (patsP m) (1048 * patsN m) (AccReduce.T) 16
  aH : Apart (aP m) (16 * aN m) (ringsP m) 24
  aV : Apart (aP m) (16 * aN m) (rvP m) (88 * ringsN m)
  aF : Apart (aP m) (16 * aN m) (FieldMul.tableAddr) 16
  aG : Apart (aP m) (16 * aN m) (AccReduce.T) 16
  hV : Apart (ringsP m) 24 (rvP m) (88 * ringsN m)
  hF : Apart (ringsP m) 24 (FieldMul.tableAddr) 16
  hG : Apart (ringsP m) 24 (AccReduce.T) 16
  vF : Apart (rvP m) (88 * ringsN m) (FieldMul.tableAddr) 16
  vG : Apart (rvP m) (88 * ringsN m) (AccReduce.T) 16
  fG : Apart (FieldMul.tableAddr) 16 (AccReduce.T) 16

theorem sep {m : MachineData} (hpre : Pre m) : Sep m := by
  have h := hpre.sep
  simp only [fixedObjs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true, false_implies, implies_true] at h
  obtain ⟨⟨kO, kC, kR, kL, kP, kA, kH, kV, kF, kG⟩, ⟨oC, oR, oL, oP, oA, oH, oV, oF, oG⟩, ⟨cR, cL, cP, cA, cH, cV,
    cF, cG⟩, ⟨rL, rP, rA, rH, rV, rF, rG⟩, ⟨lP, lA, lH, lV, lF, lG⟩, ⟨pA, pH, pV, pF, pG⟩, ⟨aH, aV, aF, aG⟩, ⟨hV,
    hF, hG⟩, ⟨vF, vG⟩, fG⟩ := h
  exact ⟨kO, kC, kR, kL, kP, kA, kH, kV, kF, kG, oC, oR, oL, oP, oA, oH, oV, oF, oG, cR, cL, cP, cA, cH, cV, cF, cG,
    rL, rP, rA, rH, rV, rF, rG, lP, lA, lH, lV, lF, lG, pA, pH, pV, pF, pG, aH, aV, aF, aG, hV, hF, hG, vF, vG, fG⟩

/-! ## The variable objects -/

theorem vPc {m : MachineData} (hpre : Pre m) {p : Nat} (hp : p < patsN m) : ObjOk m.dmem (pcP m p, 8 * pcN m p) :=
  hpre.var _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩)))

theorem vGam {m : MachineData} (hpre : Pre m) {c : Nat} (hc : c < claimsN m) :
    ObjOk m.dmem (gamP m c, 16 * gamN m c) :=
  hpre.var _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩)))

omit [XHostV] in
theorem vRing {m : MachineData} {i : Nat} (hi : i < ringsN m) {o : BitVec 64 × Nat}
    (ho : o ∈ [(eqLoP m i, 16 * eqLoN m i), (eqHiP m i, 16 * eqHiN m i), (tabP m i, 4096 * rowsN m i)]) :
    o ∈ varObjs m :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ho⟩)

/-- A variable object apart from a fixed one. -/
theorem vSep {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (ho : (a, n) ∈ varObjs m) {b : BitVec 64}
    {n' : Nat} (hq : (b, n') ∈ fixedObjs m) : Apart a n b n' :=
  hpre.varSep _ ho _ hq

omit [XHostV] in
theorem pcMem {m : MachineData} {p : Nat} (hp : p < patsN m) : (pcP m p, 8 * pcN m p) ∈ varObjs m :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨p, List.mem_range.mpr hp, rfl⟩))

omit [XHostV] in
theorem gamMem {m : MachineData} {c : Nat} (hc : c < claimsN m) : (gamP m c, 16 * gamN m c) ∈ varObjs m :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩))

/-! ## The frame -/

theorem geo {m : MachineData} (hpre : Pre m) :
    (LiftModel.SA m).toNat = (rspOf m).toNat - 48 ∧ (T m).toNat = (rspOf m).toNat - 2912 ∧ (G m).toNat % 32 = 0 ∧
      (T m).toNat + 24 ≤ (G m).toNat ∧ (G m).toNat + 2816 ≤ (LiftModel.SA m).toNat ∧ (T m).toNat + 2920 ≤ 2 ^ 64 := by
  have hl := hpre.kLo
  have hal := hpre.al
  have k0 := (fxK hpre).2
  have hr := (rspOf m).isLt
  unfold NoWrap at k0
  have hsa : (LiftModel.SA m).toNat = (rspOf m).toNat - 48 := by
    unfold LiftModel.SA; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have ht : (T m).toNat = (rspOf m).toNat - 2912 := by
    unfold T; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have ha := and_m32 (LiftModel.SA m)
  rw [hsa] at ha
  have hg : (G m).toNat = 32 * (((rspOf m).toNat - 48) / 32) - 2816 := by
    unfold G; rw [BitVec.toNat_sub, ha, BitVec.toNat_ofNat]; omega
  rw [ht] at k0
  refine ⟨hsa, ht, ?_, ?_, ?_, by omega⟩ <;> omega

omit [XHostV] in
theorem sa48 (m : MachineData) : LiftModel.SA m + BitVec.ofNat 64 48 = rspOf m := BitVec.sub_add_cancel _ _

theorem g_add {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o ≤ 2816) :
    (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  rw [toNat_add_ofNat _ _ (by omega)]

theorem mapG {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {o n : Nat} (h : o + n ≤ 2816) :
    Mapped d (G m + BitVec.ofNat 64 o) n ∧ NoWrap (G m + BitVec.ofNat 64 o) n := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  have e := g_add hpre (o := o) (by omega)
  exact part_ok (fxK hpre).1 (fxK hpre).2 hk (by rw [e]; omega) (by rw [e]; omega)

theorem mapG0 {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (G m) 2816 ∧ NoWrap (G m) 2816 := by
  have h := mapG hpre hk (o := 0) (n := 2816) (by decide)
  rwa [BitVec.add_zero] at h

/-- The frame apart from an object apart from the stack. -/
theorem g_apart {m : MachineData} (hpre : Pre m) {a : BitVec 64} {n : Nat} (h : Apart a n (T m) 2920) :
    Apart (G m) 2816 a n := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  unfold Apart at h ⊢
  omega

/-- The frame's environment. -/
theorem envG {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) (vars : Nat → BitVec 64)
    (ret : BitVec 64) : (Env.ofMachine d [(G m, 2816)] vars ret).WF :=
  Env.wf_of ⟨mapG0 hpre hk, trivial⟩ (List.pairwise_singleton _ _)

theorem matchSM {m : MachineData} (hpre : Pre m) {d : MachineData} (hsp : rspOf d = G m + BitVec.ofNat 64 32)
    (vars : Nat → BitVec 64) (ret : BitVec 64) : Match (Env.ofMachine d [(G m, 2816)] vars ret) SM d := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  have hm : Match (Env.ofMachine d [(G m, 2816)] vars ret) (init [2816] [(.rsp, .ptr 0 32)]) d :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
  exact hm.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2816) rfl]; omega)

omit [XHostV] in
/-- A frame word as the environment's load. -/
theorem ldG [Labels] {m d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    (hR : R[0]? = some (G m, 2816)) (hmap : Mapped d.dmem (G m) 2816) {o : Nat} (ho : o + 8 ≤ 2816) :
    (Sym.load 0 o 8).eval (Env.ofMachine d R vars ret) = fwd m d.dmem o :=
  load_eq hR hmap ho

/-! ## The frame bytes a step writes -/

/-- `memset`'s red zone from 16 below the frame to `h` (offset 48), then all but the constants (48, 72, 96 to 112,
128 to 144). -/
def LW (m : MachineData) (p : BitVec 64) : Prop :=
  ((G m).toNat ≤ p.toNat + 16 ∧ p.toNat < (G m).toNat + 48) ∨
    ((G m).toNat + 56 ≤ p.toNat ∧ p.toNat < (G m).toNat + 72) ∨
    ((G m).toNat + 80 ≤ p.toNat ∧ p.toNat < (G m).toNat + 96) ∨
    ((G m).toNat + 112 ≤ p.toNat ∧ p.toNat < (G m).toNat + 128) ∨
    ((G m).toNat + 144 ≤ p.toNat ∧ p.toNat < (G m).toNat + 2816)

/-- A walk's ranges in the frame (region 0) and in `LW`. -/
def lwOk (lim : List (Nat × Nat × Nat)) : Bool := lim.all fun q => q.1 == 0 && (decide (q.2.2 ≤ 48) ||
  (decide (56 ≤ q.2.1) && decide (q.2.2 ≤ 72)) || (decide (80 ≤ q.2.1) && decide (q.2.2 ≤ 96)) ||
  (decide (112 ≤ q.2.1) && decide (q.2.2 ≤ 128)) || (decide (144 ≤ q.2.1) && decide (q.2.2 ≤ 2816)))

/-- A walk's ranges in the frame, all missing `[lo, hi)`. -/
def avOk (lim : List (Nat × Nat × Nat)) (lo hi : Nat) : Bool :=
  lim.all fun q => q.1 == 0 && (decide (q.2.2 ≤ lo) || decide (hi ≤ q.2.1))

omit [XHostV] in
theorem walk_lw [Labels] {m d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} {st' : MachineState} (hm : Match (Env.ofMachine d R vars ret) S st'.data)
    (hwf : (Env.ofMachine d R vars ret).WF) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hR : R[0]? = some (G m, 2816)) (hl : lwOk lim = true) : SameOutside d.dmem st'.data.dmem (LW m) := by
  refine (hm.sameOutside_within hwf hw).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => ?_
  have hq := List.all_eq_true.mp hl p hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
  obtain ⟨hr, hq⟩ := hq
  rw [Env.ofMachine_regions, hr, hR, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  unfold LW
  omega

omit [XHostV] in
/-- The frame words a walk's ranges miss keep their values. -/
theorem walk_avoid [Labels] {m d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} {st' : MachineState} (hm : Match (Env.ofMachine d R vars ret) S st'.data)
    (hwf : (Env.ofMachine d R vars ret).WF) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hR : R[0]? = some (G m, 2816)) {lo hi : Nat} (hl : avOk lim lo hi = true) {o : Nat} (h1 : lo ≤ o)
    (h2 : o + 8 ≤ hi) (h3 : hi ≤ 2816) : fwd m st'.data.dmem o = fwd m d.dmem o := by
  have hnw : (G m).toNat + 2816 ≤ 2 ^ 64 := hwf.noWrap 0 _ _ hR
  have e : (G m + BitVec.ofNat 64 o).toNat = (G m).toNat + o := toNat_add_ofNat _ _ (by omega)
  unfold fwd
  refine keepW (hm.sameOutside_within hwf hw) (by omega) fun q ⟨p, hp, b, sz, hb, g1, g2⟩ => ?_
  have hq := List.all_eq_true.mp hl p hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hq
  obtain ⟨hr, hq⟩ := hq
  rw [Env.ofMachine_regions, hr, hR, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  rw [e]
  omega

omit [XHostV] in
/-- `out` kept by a walk whose ranges miss it. -/
theorem walk_out [Labels] {m d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {S : SState} {st' : MachineState} (hm : Match (Env.ofMachine d R vars ret) S st'.data)
    (hwf : (Env.ofMachine d R vars ret).WF) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hR : R[0]? = some (G m, 2816)) (hl : avOk lim 736 1760 = true) {f : Nat → Nat → BitVec 64}
    (h : OutW m d.dmem f) : OutW m st'.data.dmem f := fun x hx w hw' => by
  rw [walk_avoid hm hwf hw hR hl (o := 736 + 16 * x + 8 * w) (by omega) (by omega) (by decide)]
  exact h x hx w hw'

/-- The saves and the return address miss `LW`. -/
theorem svWs_out {m : MachineData} (hpre : Pre m) :
    ∀ p ∈ svWs m, ∀ j < 8, ¬LW m (LiftModel.SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  intro p hp j hj hL
  have hp1 : p.1 ≤ 48 := by
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  unfold LW at hL
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hL
  omega

theorem cst_keep {m : MachineData} (hpre : Pre m) {d d' : DataMem} (hC : Cst m d) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ p, X p → LW m p) : Cst m d' := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  have hc : ∀ o, (o = 48 ∨ o = 72 ∨ o = 96 ∨ o = 104 ∨ o = 128 ∨ o = 136) → fwd m d' o = fwd m d o := by
    intro o ho
    have e := g_add hpre (o := o) (by omega)
    unfold fwd
    exact keepW hf (by omega) fun p hp => by have := hX p hp; unfold LW at this; rw [e]; omega
  exact ⟨(hc 48 (by simp)).trans hC.c48, (hc 72 (by simp)).trans hC.c72, (hc 96 (by simp)).trans hC.c96,
    (hc 104 (by simp)).trans hC.c104, (hc 128 (by simp)).trans hC.c128, (hc 136 (by simp)).trans hC.c136⟩

/-- `Base` through writes in `LW`. -/
theorem base_keep {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hB : Base m st) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem X) (hX : ∀ p, X p → LW m p)
    (hrsp : rspOf st'.data = G m + BitVec.ofNat 64 32) (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp)
    (hdf : st'.data.df = st.data.df) (hk : Kept st.data.dmem st'.data.dmem) : Base m st' :=
  ⟨hrsp, hrbp.trans hB.rbp, hB.cf.keep hf (fun p hp j hj h => svWs_out hpre p hp j hj (hX _ h)) hdf hk,
    cst_keep hpre hB.cst hf hX⟩

theorem lw_T {m : MachineData} (hpre : Pre m) {p : BitVec 64} (h : LW m p) : InRange (T m) 2912 p := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  unfold LW at h
  rw [inRange_iff (by omega)]
  omega

/-! ## The output and the inputs -/

omit [XHostV] in
theorem outV_eq (m : MachineData) {h : Nat} (hh : sOf m ≤ h) :
    outV m h = outV m (sOf m) + BitVec.ofNat 64 (1024 * (h - sOf m)) := by
  unfold outV
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 1024 * sOf m + 1024 * (h - sOf m) = 1024 * h by omega]

theorem outV_nat {m : MachineData} (hpre : Pre m) {h : Nat} (h1 : sOf m ≤ h) (h2 : h < eOf m) {o : Nat}
    (ho : o < 1024) : (outV m h + BitVec.ofNat 64 o).toNat = (outV m (sOf m)).toNat + 1024 * (h - sOf m) + o := by
  have u0 := (fxO hpre).2
  unfold NoWrap at u0
  have h3 : 1024 * (h - sOf m) + 1024 ≤ 1024 * (eOf m - sOf m) := by
    have : h - sOf m + 1 ≤ eOf m - sOf m := by omega
    omega
  rw [outV_eq m h1, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
  omega

/-- The blocks stored keep their words through writes to the stack. -/
theorem prog_keep {m : MachineData} (hpre : Pre m) {h : Nat} (hh : h ≤ eOf m) {d d' : DataMem} (hP : Prog m d h)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hX : ∀ p, X p → InRange (T m) 2912 p) : Prog m d' h := by
  intro h' g1 g2 x hx w hw
  have kO := (sep hpre).kO
  have u0 := (fxO hpre).2
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := geo hpre
  unfold Apart at kO
  unfold NoWrap at u0
  have e := outV_nat hpre g1 (Nat.lt_of_lt_of_le g2 hh) (o := 16 * x + 8 * w) (by omega)
  have : 1024 * (h' - sOf m) + 1024 ≤ 1024 * (eOf m - sOf m) := by
    have : h' - sOf m + 1 ≤ eOf m - sOf m := by omega
    omega
  rw [keepW hf (by rw [e]; omega) fun p hp => by
    have := hX p hp; rw [inRange_iff (by omega)] at this; rw [e]; omega]
  exact hP h' g1 g2 x hx w hw

/-- `Blk` through writes to the stack. -/
theorem blk_keep {m : MachineData} (hpre : Pre m) {h : Nat} {st st' : MachineState} (hb : Blk m h st)
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X) (hX : ∀ p, X p → InRange (T m) 2912 p) :
    Blk m h st' :=
  ⟨hb.ge, hb.lt, (hb.frame.trans hf).mono fun p hp => hp.elim id fun h => .inr (hX p h),
    prog_keep hpre (Nat.le_of_lt hb.lt) hb.done hf hX⟩

/-- An input word: apart from the stack and the output, it keeps the entry's value. -/
theorem keepIn {m : MachineData} (hpre : Pre m) {h : Nat} (hh : h ≤ eOf m) {d : DataMem}
    (hf : SameOutside m.dmem d (Fr m h)) {a : BitVec 64} {n o : Nat} (hn : NoWrap a n) (hT : Apart a n (T m) 2920)
    (hO : Apart a n (outV m (sOf m)) (1024 * (eOf m - sOf m))) (ho : o + 8 ≤ n) :
    word d (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  have u0 := (fxO hpre).2
  unfold NoWrap at u0 hn
  unfold Apart at hT hO
  have e := toNat_add_ofNat a o (by omega)
  have : 1024 * (h - sOf m) ≤ 1024 * (eOf m - sOf m) := by
    have : h - sOf m ≤ eOf m - sOf m := by omega
    omega
  refine keepW hf (by omega) fun p hp => ?_
  rw [e]
  rcases hp with hp | hp
  · rw [inRange_iff (by omega)] at hp
    omega
  · rw [inRange_iff (by omega)] at hp
    omega

/-- An input word read through a walk's environment. -/
theorem loadIn [Labels] {m : MachineData} (hpre : Pre m) {h : Nat} (hh : h ≤ eOf m) {d : MachineData}
    (hf : SameOutside m.dmem d.dmem (Fr m h)) (hk : Kept m.dmem d.dmem) {R : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {r : Nat} {a : BitVec 64} {n o : Nat} (hr : R[r]? = some (a, n))
    (hmap : Mapped m.dmem a n) (hn : NoWrap a n) (hT : Apart a n (T m) 2920)
    (hO : Apart a n (outV m (sOf m)) (1024 * (eOf m - sOf m))) (ho : o + 8 ≤ n) :
    (Sym.load r o 8).eval (Env.ofMachine d R vars ret) = word m.dmem (a + BitVec.ofNat 64 o) :=
  (load_eq hr (hmap.of_kept hk) ho).trans (keepIn hpre hh hf hn hT hO ho)

/-- `field::mul`'s table kept. -/
theorem tbl_keep {m : MachineData} (hpre : Pre m) {h : Nat} (hh : h ≤ eOf m) {d : DataMem}
    (hf : SameOutside m.dmem d (Fr m h)) : word128 d FieldMul.tableAddr = tbl m := by
  have hs := sep hpre
  have e0 := keepIn hpre hh hf (fxF hpre).2 hs.kF.symm hs.oF.symm (o := 0) (by decide)
  have e8 := keepIn hpre hh hf (fxF hpre).2 hs.kF.symm hs.oF.symm (o := 8) (by decide)
  rw [BitVec.add_zero] at e0
  unfold tbl word128
  rw [e0, e8]

end

end

end X86.Pilot.LiftGeo
