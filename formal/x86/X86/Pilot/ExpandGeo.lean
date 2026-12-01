module

public import X86.Pilot.ExpandInv
public import X86.Spec.Kit
public import X86.Spec.EnvKit

/-!
# `constraints::expand`'s pool task (`New_call_23`): geometry and what a step keeps

The frame's place below the pushes (`geo`), the precondition's separation by name (`Sep`), the frame's writes (`LW`)
and what `Base` keeps through them (`base_keep`) or through an item's store (`base_next`), an input word kept
(`keepIn`), the places of the slots (`outV_nat`).
-/

namespace X86.Pilot.ExpandGeo

open X86.Sym X86.Pilot.ExpandWalks X86.Pilot.ExpandModel X86.Pilot.ExpandInv

@[expose] public section

/-- A word outside a frame keeps its value. -/
theorem keepW {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {a : BitVec 64}
    (ha : a.toNat + 8 ≤ 2 ^ 64) (hX : ∀ p, X p → p.toNat < a.toNat ∨ a.toNat + 8 ≤ p.toNat) : word d' a = word d a :=
  hf.word fun i hi h => by
    have := hX _ h
    rw [toNat_add_ofNat _ _ (by omega)] at this
    omega

/-- A walk's writes, all in region `r`, as intervals. -/
theorem frW [Labels] {d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {S : SState} {st' : MachineState} (hm : Match (Env.ofMachine d R vars ret) S st'.data)
    (hwf : (Env.ofMachine d R vars ret).WF) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) {r : Nat}
    {b : BitVec 64} {sz : Nat} (hr : R[r]? = some (b, sz)) (hl : ∀ p ∈ lim, p.1 = r) :
    SameOutside d.dmem st'.data.dmem (fun q => ∃ p ∈ lim, b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2) :=
  (hm.sameOutside_within hwf hw).mono fun q ⟨p, hp, b', sz', hbq, h1, h2⟩ => ⟨p, hp, by
    simp only [Env.ofMachine_regions] at hbq
    rw [hl p hp, hr] at hbq
    cases hbq
    exact ⟨h1, h2⟩⟩

theorem toN (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem lt64 {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- `x - b` without borrow. -/
theorem subW (x : BitVec 64) {b : Nat} (hb : b ≤ x.toNat) :
    BinOp.apply .sub .W64 x (BitVec.ofNat 64 b) = BitVec.ofNat 64 (x.toNat - b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits] at this ⊢
  omega

/-- The writes in the frame: the callees' red zone and return slot, `v`'s slot, and from `7 + 8 b` up. -/
def LW (m : MachineData) (p : BitVec 64) : Prop :=
  ((FB m).toNat + 24 ≤ p.toNat ∧ p.toNat < (FB m).toNat + 104) ∨
    ((FB m).toNat + 152 ≤ p.toNat ∧ p.toNat < (FB m).toNat + 896)

theorem lwLim {m : MachineData} {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun q => (decide (24 ≤ q.2.1) && decide (q.2.2 ≤ 104)) ||
      (decide (152 ≤ q.2.1) && decide (q.2.2 ≤ 896))) = true)
    {p : BitVec 64} (h : ∃ q ∈ lim, (FB m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (FB m).toNat + q.2.2) : LW m p := by
  obtain ⟨q, hq, h1, h2⟩ := h
  have := List.all_eq_true.mp hl q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
  unfold LW
  omega

section
variable [XHostV]

/-- The precondition's fixed regions, pairwise apart, by name. -/
structure Sep (m : MachineData) : Prop where
  tO : Apart (T m) 984 (outV m (sOf m)) (128 * (eOf m - sOf m))
  tC : Apart (T m) 984 (clOf m) 48
  tW : Apart (T m) 984 (widthP m) 8
  tR : Apart (T m) 984 (rowsP m) 8
  tF : Apart (T m) 984 (formP m) 48
  tG : Apart (T m) 984 (grP m) (32 * grN m)
  tH : Apart (T m) 984 (colsP m) (16 * colsN m)
  tT : Apart (T m) 984 AccReduce.T 16
  oC : Apart (outV m (sOf m)) (128 * (eOf m - sOf m)) (clOf m) 48
  oW : Apart (outV m (sOf m)) (128 * (eOf m - sOf m)) (widthP m) 8
  oR : Apart (outV m (sOf m)) (128 * (eOf m - sOf m)) (rowsP m) 8
  oF : Apart (outV m (sOf m)) (128 * (eOf m - sOf m)) (formP m) 48
  oG : Apart (outV m (sOf m)) (128 * (eOf m - sOf m)) (grP m) (32 * grN m)
  oH : Apart (outV m (sOf m)) (128 * (eOf m - sOf m)) (colsP m) (16 * colsN m)
  oT : Apart (outV m (sOf m)) (128 * (eOf m - sOf m)) AccReduce.T 16
  fG : Apart (formP m) 48 (grP m) (32 * grN m)
  fH : Apart (formP m) 48 (colsP m) (16 * colsN m)
  fR : Apart (rowsP m) 8 (formP m) 48
  gH : Apart (grP m) (32 * grN m) (colsP m) (16 * colsN m)
  rG : Apart (rowsP m) 8 (grP m) (32 * grN m)
  rH : Apart (rowsP m) 8 (colsP m) (16 * colsN m)

theorem sep {m : MachineData} (hpre : Pre m) : Sep m := by
  have h := hpre.sep
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true, false_implies, implies_true] at h
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, ⟨b2, b3, b4, b5, b6, b7, b8⟩, ⟨c3, c4, c5, c6, c7, c8⟩,
    ⟨d4, d5, d6, d7, d8⟩, ⟨e5, e6, e7, e8⟩, ⟨f6, f7, f8⟩, ⟨g7, g8⟩, h8⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, b2, b3, b4, b5, b6, b7, b8, f6, f7, e5, g7, e6, e7⟩

theorem geo {m : MachineData} (hpre : Pre m) :
    (SA m).toNat = (rspOf m).toNat - 48 ∧ (T m).toNat = (rspOf m).toNat - 976 ∧ (FB m).toNat % 32 = 0 ∧
      (T m).toNat + 8 ≤ (FB m).toNat ∧ (FB m).toNat + 904 ≤ (SA m).toNat ∧ (T m).toNat + 984 ≤ 2 ^ 64 := by
  have hl := hpre.kLo
  have hal := hpre.al
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have hsa : (SA m).toNat = (rspOf m).toNat - 48 := by
    unfold SA; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have ht : (T m).toNat = (rspOf m).toNat - 976 := by
    unfold T; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have ha := and_m32 (SA m)
  rw [hsa] at ha
  have hfb : (FB m).toNat = 32 * (((rspOf m).toNat - 48) / 32) - 896 := by
    unfold FB; rw [BitVec.toNat_sub, ha, BitVec.toNat_ofNat]; omega
  rw [ht] at k0
  refine ⟨hsa, ht, ?_, ?_, ?_, by omega⟩ <;> omega

theorem fb_add {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o ≤ 896) :
    (FB m + BitVec.ofNat 64 o).toNat = (FB m).toNat + o := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  rw [toNat_add_ofNat _ _ (by omega)]

theorem mapF {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {o n : Nat} (h : o + n ≤ 896) :
    Mapped d (FB m + BitVec.ofNat 64 o) n ∧ NoWrap (FB m + BitVec.ofNat 64 o) n := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  have e := fb_add hpre (o := o) (by omega)
  exact part_ok hpre.kMap hpre.kNw hk (by rw [e]; omega) (by rw [e]; omega)

theorem mapFB {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (FB m) 896 ∧ NoWrap (FB m) 896 := by
  have h := mapF hpre hk (o := 0) (n := 896) (by decide)
  rwa [BitVec.add_zero] at h

/-- A frame word keeps its value outside a write. -/
theorem keepF {m : MachineData} (hpre : Pre m) {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    {o : Nat} (ho : o + 8 ≤ 896)
    (hX : ∀ p, X p → p.toNat < (FB m).toNat + o ∨ (FB m).toNat + o + 8 ≤ p.toNat) :
    fwd m d' o = fwd m d o := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  have e := fb_add hpre (o := o) (by omega)
  exact keepW hf (by omega) fun p hp => by rw [e]; exact hX p hp

omit [XHostV] in
theorem outV_eq (m : MachineData) {v : Nat} (h : sOf m ≤ v) :
    outV m v = outV m (sOf m) + BitVec.ofNat 64 (128 * (v - sOf m)) := by
  unfold outV
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 128 * sOf m + 128 * (v - sOf m) = 128 * v by omega]

/-- A slot's word's address. -/
theorem outV_nat {m : MachineData} (hpre : Pre m) {v : Nat} (h1 : sOf m ≤ v) (h2 : v < eOf m) {o : Nat}
    (ho : o < 128) : (outV m v + BitVec.ofNat 64 o).toNat = (outV m (sOf m)).toNat + 128 * (v - sOf m) + o := by
  have u0 := hpre.oNw
  unfold NoWrap at u0
  have h3 : 128 * (v - sOf m) + 128 ≤ 128 * (eOf m - sOf m) := by omega
  rw [outV_eq m h1, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
  omega

theorem outV_base {m : MachineData} (hpre : Pre m) {v : Nat} (h1 : sOf m ≤ v) (h2 : v < eOf m) :
    (outV m v).toNat = (outV m (sOf m)).toNat + 128 * (v - sOf m) := by
  have h := outV_nat hpre h1 h2 (o := 0) (by decide)
  rwa [BitVec.add_zero, Nat.add_zero] at h

/-- An input word: apart from the stack and the slots, it keeps the entry's value. -/
theorem keepIn {m : MachineData} (hpre : Pre m) {v : Nat} (hv : v ≤ eOf m) {d : DataMem}
    (hf : SameOutside m.dmem d (Fr m v)) {a : BitVec 64} {n o : Nat} (hn : NoWrap a n) (hT : Apart a n (T m) 984)
    (hO : Apart a n (outV m (sOf m)) (128 * (eOf m - sOf m))) (ho : o + 8 ≤ n) :
    word d (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  have u0 := hpre.oNw
  unfold NoWrap at u0 hn
  unfold Apart at hT hO
  have e := toNat_add_ofNat a o (by omega)
  refine keepW hf (by omega) fun p hp => ?_
  rw [e]
  rcases hp with hp | hp
  · rw [inRange_iff (by omega)] at hp
    omega
  · rw [inRange_iff (by omega)] at hp
    omega

/-- An environment's load of an input word, as the entry's. -/
theorem loadIn [Labels] {m : MachineData} (hpre : Pre m) {v : Nat} (hv : v ≤ eOf m) {d : MachineData}
    (hf : SameOutside m.dmem d.dmem (Fr m v)) (hk : Kept m.dmem d.dmem) {R : List (BitVec 64 × Nat)}
    {vars : Nat → BitVec 64} {ret : BitVec 64} {r : Nat} {a : BitVec 64} {n o : Nat} (hr : R[r]? = some (a, n))
    (hmap : Mapped m.dmem a n) (hn : NoWrap a n) (hT : Apart a n (T m) 984)
    (hO : Apart a n (outV m (sOf m)) (128 * (eOf m - sOf m))) (ho : o + 8 ≤ n) :
    (Sym.load r o 8).eval (Env.ofMachine d R vars ret) = word m.dmem (a + BitVec.ofNat 64 o) :=
  (load_eq hr (hmap.of_kept hk) ho).trans (keepIn hpre hv hf hn hT hO ho)

/-- `LW` lies in the stack's part `Fr` names, below the pushes and apart from the constants. -/
theorem lw_nat {m : MachineData} (hpre : Pre m) {p : BitVec 64} (h : LW m p) :
    (T m).toNat ≤ p.toNat ∧ p.toNat < (T m).toNat + 976 ∧ p.toNat + 8 ≤ (SA m).toNat ∧
      (p.toNat < (FB m).toNat + 104 ∨ (FB m).toNat + 152 ≤ p.toNat) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  unfold LW at h
  omega

theorem fix_keep {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hF : Fix m st) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem X) (hX : ∀ p, X p → LW m p)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hdf : st'.data.df = st.data.df)
    (hk : Kept st.data.dmem st'.data.dmem) : Fix m st' := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  have hw : ∀ o, o + 8 ≤ 56 →
      word st'.data.dmem (SA m + BitVec.ofNat 64 o) = word st.data.dmem (SA m + BitVec.ofNat 64 o) :=
    fun o ho => keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
      rw [toNat_add_ofNat _ _ (by omega)]; have := lw_nat hpre (hX p hp); omega
  exact ⟨hrbp.trans hF.rbp, fun i hi => (hw _ (by omega)).trans (hF.sv i hi), (hw 48 (by decide)).trans hF.ret,
    hdf.trans hF.df, hF.kept.trans hk⟩

theorem cst_keep {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hC : Cst m st) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem X) (hX : ∀ p, X p → LW m p) : Cst m st' := by
  have hc : ∀ o, 104 ≤ o → o + 8 ≤ 152 → fwd m st'.data.dmem o = fwd m st.data.dmem o :=
    fun o h1 h2 => keepF hpre hf (by omega) fun p hp => by have := lw_nat hpre (hX p hp); omega
  exact ⟨(hc 104 (by decide) (by decide)).trans hC.c104, (hc 112 (by decide) (by decide)).trans hC.c112,
    (hc 120 (by decide) (by decide)).trans hC.c120, (hc 128 (by decide) (by decide)).trans hC.c128,
    (hc 136 (by decide) (by decide)).trans hC.c136, (hc 144 (by decide) (by decide)).trans hC.c144⟩

/-- The slots stored so far keep their words outside the stack. -/
theorem prog_keep {m : MachineData} (hpre : Pre m) {v : Nat} (hv : v ≤ eOf m) {d d' : DataMem} (hP : Prog m d v)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ p, X p → (T m).toNat ≤ p.toNat ∧ p.toNat < (T m).toNat + 984) : Prog m d' v := by
  intro v' g1 g2 w hw
  have tO := (sep hpre).tO
  have u0 := hpre.oNw
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  unfold Apart at tO
  unfold NoWrap at u0
  have e := outV_nat hpre g1 (Nat.lt_of_lt_of_le g2 hv) (o := 8 * w) (by omega)
  have : 128 * (v' - sOf m) + 128 ≤ 128 * (eOf m - sOf m) := by omega
  rw [keepW hf (by rw [e]; omega) fun p hp => by have := hX p hp; rw [e]; omega]
  exact hP v' g1 g2 w hw

/-- `Base` but RSP, as at a call. -/
structure BaseC (m : MachineData) (v : Nat) (st : MachineState) : Prop where
  rbx : st.data.regs.get64 .rbx = colsP m
  fix : Fix m st
  cst : Cst m st
  frame : SameOutside m.dmem st.data.dmem (Fr m v)
  done : Prog m st.data.dmem v

omit [XHostV] in
theorem basec_of {m : MachineData} {v : Nat} {st : MachineState} (h : Base m v st) : BaseC m v st :=
  ⟨h.rbx, h.fix, h.cst, h.frame, h.done⟩

omit [XHostV] in
theorem BaseC.base {m : MachineData} {v : Nat} {st : MachineState} (h : BaseC m v st)
    (hrsp : rspOf st.data = FB m + BitVec.ofNat 64 96) : Base m v st :=
  ⟨hrsp, h.rbx, h.fix, h.cst, h.frame, h.done⟩

theorem basec_keep {m : MachineData} (hpre : Pre m) {v : Nat} (hv : v ≤ eOf m) {st st' : MachineState}
    (hB : BaseC m v st) {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : ∀ p, X p → LW m p) (hrbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hdf : st'.data.df = st.data.df)
    (hk : Kept st.data.dmem st'.data.dmem) : BaseC m v st' := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  refine ⟨hrbx.trans hB.rbx, fix_keep hpre hB.fix hf hX hrbp hdf hk, cst_keep hpre hB.cst hf hX,
    (hB.frame.trans hf).mono fun p hp => hp.elim id fun h => .inr ?_,
    prog_keep hpre hv hB.done hf fun p hp => by have := lw_nat hpre (hX p hp); omega⟩
  have := lw_nat hpre (hX p h)
  rw [inRange_iff (by omega)]
  omega

/-- Through a callee whose frame is in `LW`. -/
theorem basec_call {m : MachineData} (hpre : Pre m) {v : Nat} (hv : v ≤ eOf m) {st st' : MachineState}
    (hB : BaseC m v st) {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X)
    (hX : ∀ p, X p → LW m p) (hsv : Saved st.data st'.data) : BaseC m v st' :=
  basec_keep hpre hv hB hf hX (hsv.1 .rbx rfl) (hsv.1 .rbp rfl) hsv.2.2 hsv.2.1

theorem base_keep {m : MachineData} (hpre : Pre m) {v : Nat} (hv : v ≤ eOf m) {st st' : MachineState}
    (hB : Base m v st) {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X) (hX : ∀ p, X p → LW m p)
    (hrsp : rspOf st'.data = FB m + BitVec.ofNat 64 96) (hrbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hdf : st'.data.df = st.data.df)
    (hk : Kept st.data.dmem st'.data.dmem) : Base m v st' :=
  (basec_keep hpre hv (basec_of hB) hf hX hrbx hrbp hdf hk).base hrsp

/-- **Item `v` stored**: its sixteen words in its slot, the rest kept but the frame. -/
theorem base_next {m : MachineData} (hpre : Pre m) {v : Nat} (g1 : sOf m ≤ v) (g2 : v < eOf m)
    {st st' : MachineState} (hB : Base m v st) {X : BitVec 64 → Prop}
    (hf : SameOutside st.data.dmem st'.data.dmem X) (hX : ∀ p, X p → LW m p ∨ InRange (outV m v) 128 p)
    (hw : ∀ w < 16, word st'.data.dmem (outV m v + BitVec.ofNat 64 (8 * w)) = expandW m v w)
    (hrsp : rspOf st'.data = FB m + BitVec.ofNat 64 96) (hrbx : st'.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hdf : st'.data.df = st.data.df)
    (hk : Kept st.data.dmem st'.data.dmem) : Base m (v + 1) st' := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  have tO := (sep hpre).tO
  have u0 := hpre.oNw
  unfold Apart at tO
  unfold NoWrap at u0
  have hb := outV_base hpre g1 g2
  have hlt : 128 * (v - sOf m) + 128 ≤ 128 * (eOf m - sOf m) := by omega
  have hO : ∀ p, InRange (outV m v) 128 p ↔
      (outV m (sOf m)).toNat + 128 * (v - sOf m) ≤ p.toNat ∧ p.toNat < (outV m (sOf m)).toNat + 128 * (v - sOf m) + 128 :=
    fun p => by rw [inRange_iff (by omega), hb]
  have hX' : ∀ p, X p → (LW m p ∧ (T m).toNat ≤ p.toNat ∧ p.toNat < (T m).toNat + 976 ∧ p.toNat + 8 ≤ (SA m).toNat ∧
      (p.toNat < (FB m).toNat + 104 ∨ (FB m).toNat + 152 ≤ p.toNat)) ∨
      ((outV m (sOf m)).toNat + 128 * (v - sOf m) ≤ p.toNat ∧
        p.toNat < (outV m (sOf m)).toNat + 128 * (v - sOf m) + 128) := fun p hp =>
    (hX p hp).elim (fun h => .inl ⟨h, lw_nat hpre h⟩) fun h => .inr ((hO p).mp h)
  have hS : ∀ o, o + 8 ≤ 56 →
      word st'.data.dmem (SA m + BitVec.ofNat 64 o) = word st.data.dmem (SA m + BitVec.ofNat 64 o) :=
    fun o ho => keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
      rw [toNat_add_ofNat _ _ (by omega)]; rcases hX' p hp with h | h <;> omega
  have hc : ∀ o, 104 ≤ o → o + 8 ≤ 152 → fwd m st'.data.dmem o = fwd m st.data.dmem o :=
    fun o g g' => keepF hpre hf (by omega) fun p hp => by rcases hX' p hp with h | h <;> omega
  have hF := hB.fix
  have hC := hB.cst
  refine ⟨hrsp, hrbx.trans hB.rbx, ⟨hrbp.trans hF.rbp, fun i hi => (hS _ (by omega)).trans (hF.sv i hi),
    (hS 48 (by decide)).trans hF.ret, hdf.trans hF.df, hF.kept.trans hk⟩,
    ⟨(hc 104 (by decide) (by decide)).trans hC.c104, (hc 112 (by decide) (by decide)).trans hC.c112,
      (hc 120 (by decide) (by decide)).trans hC.c120, (hc 128 (by decide) (by decide)).trans hC.c128,
      (hc 136 (by decide) (by decide)).trans hC.c136, (hc 144 (by decide) (by decide)).trans hC.c144⟩,
    (hB.frame.trans hf).mono fun p hp => ?_, fun v' k1 k2 w hw' => ?_⟩
  · unfold Fr
    rw [inRange_iff (by omega), inRange_iff (by omega)]
    rcases hp with hp | hp
    · unfold Fr at hp
      rw [inRange_iff (by omega), inRange_iff (by omega)] at hp
      omega
    · rcases hX' p hp with h | h <;> omega
  · rcases Nat.lt_or_ge v' v with hv' | hv'
    · have e := outV_nat hpre k1 (by omega) (o := 8 * w) (by omega)
      rw [keepW hf (by rw [e]; omega) fun p hp => by rw [e]; rcases hX' p hp with h | h <;> omega]
      exact hB.done v' k1 hv' w hw'
    · rw [show v' = v by omega]
      exact hw w hw'

end

end

end X86.Pilot.ExpandGeo
