module

public import X86.Pilot.PairValuesExit
public import X86.Pilot.PairValuesCongr
public import X86.Spec.CallFrame
public import X86.Cfg.TacKit

/-!
# `keccak_gkr::table::pair_values` (`Table_pair_values`): the frame's geometry and what a step keeps

Region 0 of every walk after the prologue is `F0` (`FB - 32`, 5664 bytes up to the pushes' aligned base). A step
writes only `Wf`: the stack from `Wb` to the frame's top, the result and the rows. `Fix.step` and `Base.step` carry
the cut facts through such a step; `eq_word` reads `eq` past RBP.
-/

namespace X86.Pilot.PairValuesKit

open X86.Sym X86.Pilot.PairValuesModel X86.Pilot.PairValuesDefs X86.Pilot.PairValuesExit

@[expose] public section

/-- Region 0: the frame from 32 below RSP. -/
def F0 (m : MachineData) : BitVec 64 := FB m - BitVec.ofNat 64 32

theorem f0_add (m : MachineData) : F0 m + BitVec.ofNat 64 32 = FB m := BitVec.sub_add_cancel _ _

theorem f0_ptr (m : MachineData) (o : Nat) : F0 m + BitVec.ofNat 64 (32 + o) = FB m + BitVec.ofNat 64 o := by
  rw [← f0_add, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The frame word at `o`, from region 0. -/
theorem f0_fwd (m : MachineData) (d : DataMem) (o : Nat) : word d (F0 m + BitVec.ofNat 64 (32 + o)) = fwd m d o := by
  unfold fwd
  rw [f0_ptr]

/-- The stack from `Wb` to the frame's top. -/
def Wl (m : MachineData) (p : BitVec 64) : Prop := (Wb m).toNat ≤ p.toNat ∧ p.toNat < (F0 m).toNat + 5664

/-- What a step may write: the stack from `Wb` to the frame's top, the result, the rows. -/
def Wf (m : MachineData) (p : BitVec 64) : Prop :=
  Wl m p ∨ InRange (outP m) 64 p ∨ InRange (rowsP m) (16 * rowsN m) p

section
variable [XHostV]

theorem geo {m : MachineData} (hpre : Pre m) :
    (F0 m).toNat = 32 * (((rspOf m).toNat - 48) / 32) - 5664 ∧ (FB m).toNat = (F0 m).toNat + 32 ∧
      (SA m).toNat = (rspOf m).toNat - 48 ∧ (Wb m).toNat = (rspOf m).toNat - 12224 ∧
      (rspOf m).toNat + 24 ≤ 2 ^ 64 := by
  have hsa := sa_nat hpre
  have hwb := wb_nat hpre
  have hs := hpre.sp
  have k0 := hpre.kNw
  unfold NoWrap at k0
  have ha := and_m32 (SA m)
  rw [hsa] at ha
  have hfb : (FB m).toNat = 32 * (((rspOf m).toNat - 48) / 32) - 5632 := by
    unfold FB
    rw [BitVec.toNat_sub, ha, BitVec.toNat_ofNat]
    omega
  have hf0 : (F0 m).toNat = 32 * (((rspOf m).toNat - 48) / 32) - 5664 := by
    unfold F0
    rw [BitVec.toNat_sub, hfb, BitVec.toNat_ofNat]
    omega
  refine ⟨hf0, by omega, hsa, hwb, by omega⟩

theorem f0_al {m : MachineData} (hpre : Pre m) : (F0 m).toNat % 32 = 0 := by
  obtain ⟨h, -⟩ := geo hpre
  have := hpre.sp
  omega

/-- The frame, mapped and not wrapping. -/
theorem f0_map {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (F0 m) 5664 ∧ NoWrap (F0 m) 5664 := by
  obtain ⟨g1, -, -, g4, g5⟩ := geo hpre
  have := hpre.sp
  exact part_ok hpre.kMap hpre.kNw hk (by omega) (by omega)

theorem eqp_nat {m : MachineData} (hpre : Pre m) : (SA m + BitVec.ofNat 64 40).toNat = (rspOf m).toNat - 8 := by
  obtain ⟨-, -, g3, -, g5⟩ := geo hpre
  have := hpre.sp
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- The saved RBP, the return address and `eq`: 32 bytes at RBP. -/
theorem eq_map {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (SA m + BitVec.ofNat 64 40) 32 ∧ NoWrap (SA m + BitVec.ofNat 64 40) 32 := by
  have e := eqp_nat hpre
  obtain ⟨-, -, -, g4, g5⟩ := geo hpre
  have := hpre.sp
  exact part_ok hpre.kMap hpre.kNw hk (by omega) (by omega)

theorem f0_eq {m : MachineData} (hpre : Pre m) : Apart (F0 m) 5664 (SA m + BitVec.ofNat 64 40) 32 := by
  have e := eqp_nat hpre
  obtain ⟨g1, -, -, -, -⟩ := geo hpre
  have := hpre.sp
  unfold Apart
  omega

theorem f0_out {m : MachineData} (hpre : Pre m) : Apart (F0 m) 5664 (outP m) 64 := by
  obtain ⟨g1, -, -, g4, -⟩ := geo hpre
  have := hpre.sp
  have h := hpre.oK
  unfold Apart at h ⊢
  omega

theorem eq_out {m : MachineData} (hpre : Pre m) : Apart (SA m + BitVec.ofNat 64 40) 32 (outP m) 64 := by
  have e := eqp_nat hpre
  obtain ⟨-, -, -, g4, -⟩ := geo hpre
  have := hpre.sp
  have h := hpre.oK
  unfold Apart at h ⊢
  omega

theorem wl_wb {m : MachineData} (hpre : Pre m) {p : BitVec 64} (h : Wl m p) : InRange (Wb m) 12224 p := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨g1, -, -, g4, -⟩ := geo hpre
  have := hpre.sp
  unfold InRange
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr h1)]
  omega

/-- A step's writes are the contract's. -/
theorem wf_wr {m : MachineData} (hpre : Pre m) {p : BitVec 64} (h : Wf m p) : Wr m p := by
  rcases h with h | h | h
  · exact .inr (.inr (wl_wb hpre h))
  · exact .inl h
  · exact .inr (.inl h)

/-- A byte from `rspOf m - 48` to `rspOf m + 24` is not written by a step. -/
theorem not_wf {m : MachineData} (hpre : Pre m) {p : BitVec 64} (h1 : (rspOf m).toNat - 48 ≤ p.toNat)
    (h2 : p.toNat < (rspOf m).toNat + 24) : ¬Wf m p := by
  obtain ⟨g1, -, -, g4, -⟩ := geo hpre
  have := hpre.sp
  have ok := hpre.oK
  have rk := hpre.rK
  have on := hpre.oNw
  have rn := hpre.rNw
  unfold Apart at ok rk
  unfold NoWrap at on rn
  rintro (⟨-, h⟩ | h | h)
  · omega
  · rw [inRange_iff hpre.oNw] at h
    omega
  · rw [inRange_iff hpre.rNw] at h
    by_cases hz : 16 * rowsN m = 0
    · omega
    · omega

/-- **`Fix` through a step.** -/
theorem Fix.step {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hx : Fix m st)
    (hf : SameOutside st.data.dmem st'.data.dmem (Wf m))
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hk : Kept st.data.dmem st'.data.dmem)
    (hdf : st'.data.df = st.data.df) : Fix m st' := by
  refine ⟨hrbp.trans hx.rbp, fun i hi => ?_, hdf.trans hx.df, fun p hp => hk p (hx.kept p hp)⟩
  rw [← hx.sv i hi]
  obtain ⟨-, -, g3, -, g5⟩ := geo hpre
  have := hpre.sp
  refine hf.word fun j hj => not_wf hpre ?_ ?_ <;>
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)] <;> omega

/-- **`Base` through a step** that keeps the frame's words 0 and 32. -/
theorem Base.step {m : MachineData} (hpre : Pre m) {st st' : MachineState} (hb : Base m st)
    (hf : SameOutside st.data.dmem st'.data.dmem (Wf m)) (hrsp : rspOf st'.data = FB m)
    (hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp) (hk : Kept st.data.dmem st'.data.dmem)
    (hdf : st'.data.df = st.data.df) (h0 : fwd m st'.data.dmem 0 = fwd m st.data.dmem 0)
    (h32 : fwd m st'.data.dmem 32 = fwd m st.data.dmem 32) : Base m st' :=
  ⟨hrsp, Fix.step hpre hb.fix hf hrbp hk hdf, (hb.frame.trans hf).mono fun _ hp => hp.elim id (wf_wr hpre),
    h0.trans hb.c0, h32.trans hb.c32⟩

/-- **`eq`'s words**, 16 past RBP, as at the entry. -/
theorem eq_word {m : MachineData} (hpre : Pre m) {d : DataMem} (hfr : SameOutside m.dmem d (Wr m)) {h : Nat}
    (hh : h < 2) : word d (SA m + BitVec.ofNat 64 40 + BitVec.ofNat 64 (16 + 8 * h)) = eqW m h := by
  have e := eqp_nat hpre
  obtain ⟨-, -, -, -, g5⟩ := geo hpre
  have := hpre.sp
  have ha : SA m + BitVec.ofNat 64 40 + BitVec.ofNat 64 (16 + 8 * h) = rspOf m + BitVec.ofNat 64 (8 + 8 * h) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat (SA m + BitVec.ofNat 64 40) _ (by omega), toNat_add_ofNat (rspOf m) _ (by omega)]
    omega
  rw [ha]
  unfold eqW
  refine hfr.word fun j hj hw => ?_
  have ok := hpre.oK
  have rk := hpre.rK
  have on := hpre.oNw
  have rn := hpre.rNw
  obtain ⟨-, -, -, g4, -⟩ := geo hpre
  unfold Apart at ok rk
  unfold NoWrap at on rn
  have hq : (rspOf m + BitVec.ofNat 64 (8 + 8 * h) + BitVec.ofNat 64 j).toNat = (rspOf m).toNat + (8 + 8 * h + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
  rcases hw with hw | hw | hw <;> unfold InRange at hw <;> rw [BitVec.toNat_sub, hq] at hw
  · omega
  · by_cases hz : 16 * rowsN m = 0
    · omega
    · omega
  · omega

/-- A walk's writes in the frame (region 0) are a step's. -/
theorem wl_f0 {m : MachineData} (hpre : Pre m) {p : BitVec 64} {lo hi : Nat} (hhi : hi ≤ 5664)
    (h1 : (F0 m).toNat + lo ≤ p.toNat) (h2 : p.toNat < (F0 m).toNat + hi) : Wl m p := by
  obtain ⟨g1, -, -, g4, -⟩ := geo hpre
  have := hpre.sp
  exact ⟨by omega, by omega⟩

/-- A walk's writes in the result. -/
theorem out_in {m : MachineData} (hpre : Pre m) {p : BitVec 64} {lo hi : Nat} (hhi : hi ≤ 64)
    (h1 : (outP m).toNat + lo ≤ p.toNat) (h2 : p.toNat < (outP m).toNat + hi) : InRange (outP m) 64 p := by
  rw [inRange_iff hpre.oNw]
  omega

/-- A byte of region 0 is on the stack a step may write. -/
theorem wl_range {m : MachineData} (hpre : Pre m) {p : BitVec 64} {lo hi : Nat} (hhi : hi ≤ 5664)
    (h : InRange (F0 m + BitVec.ofNat 64 lo) (hi - lo) p) : Wl m p := by
  obtain ⟨g1, -, -, g4, g5⟩ := geo hpre
  have := hpre.sp
  by_cases hl : lo < hi
  · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
    exact ⟨by omega, by omega⟩
  · unfold InRange at h
    omega

/-- **A walk writing only region 0** writes only `Wl`. -/
theorem f0_same {ret : BitVec 64} {m : MachineData} (hpre : Pre m) {d st' : MachineData} {R : List (BitVec 64 × Nat)}
    {S : SState}
    (hm' : Match (Env.ofMachine d R (fun _ => 0) ret) S st') (hwf : (Env.ofMachine d R (fun _ => 0) ret).WF)
    (hR : R[0]? = some (F0 m, 5664)) {lim : List (Nat × Nat × Nat)} (hww : writesWithin S lim = true)
    (hlim : lim.all (fun p => p.1 == 0 && decide (0 ≤ p.2.1) && decide (p.2.2 ≤ 5664)) = true) :
    SameOutside d.dmem st'.dmem (Wl m) :=
  (hm'.sameOutside_range hwf hww (r := 0) hR (hwf.noWrap 0 _ _ hR) hlim).mono fun _ hp =>
    wl_range hpre (lo := 0) (hi := 5664) (Nat.le_refl _) hp

/-- **A frame word a walk leaves.** -/
theorem fwd_keep {ret : BitVec 64} {m d st' : MachineData} {R : List (BitVec 64 × Nat)} {S : SState}
    (hm' : Match (Env.ofMachine d R (fun _ => 0) ret) S st') (hwf : (Env.ofMachine d R (fun _ => 0) ret).WF)
    (hR : R[0]? = some (F0 m, 5664)) (hmap : Mapped d.dmem (F0 m) 5664) (hrg : S.regions[0]? = some 5664) {o : Nat}
    (ho : 32 + o + 8 ≤ 5664) (h : loadSym S.mem 0 (32 + o) 8 = .load 0 (32 + o) 8) :
    fwd m st'.dmem o = fwd m d.dmem o := by
  rw [← f0_fwd, ← f0_fwd, hm'.word hwf hrg hR ho, h]
  exact load_eq hR hmap ho

/-- **A frame word a walk writes.** -/
theorem fwd_walk {ret : BitVec 64} {m d st' : MachineData} {R : List (BitVec 64 × Nat)} {S : SState}
    (hm' : Match (Env.ofMachine d R (fun _ => 0) ret) S st') (hwf : (Env.ofMachine d R (fun _ => 0) ret).WF)
    (hR : R[0]? = some (F0 m, 5664)) (hrg : S.regions[0]? = some 5664) {o : Nat} (ho : 32 + o + 8 ≤ 5664) :
    fwd m st'.dmem o = (loadSym S.mem 0 (32 + o) 8).eval (Env.ofMachine d R (fun _ => 0) ret) := by
  rw [← f0_fwd, hm'.word hwf hrg hR ho]

/-- RSP at `FB`, from the walk's `ptr 0 32`. -/
theorem rsp_fb {ret : BitVec 64} {m d st' : MachineData} {R : List (BitVec 64 × Nat)} {S : SState}
    (hm' : Match (Env.ofMachine d R (fun _ => 0) ret) S st') (hR : R[0]? = some (F0 m, 5664))
    (h : S.reg .rsp = some (.ptr 0 32)) : rspOf st' = FB m :=
  (X86.Cfg.reg_of hm' h).trans ((eval_ptr hR 32).trans (f0_add m))

/-- The frame's match: RSP at `FB`, region 0 aligned. -/
theorem match0 {ret : BitVec 64} {m : MachineData} (hpre : Pre m) {st : MachineData} {R : List (BitVec 64 × Nat)}
    (hrsp : rspOf st = FB m) (hR : R[0]? = some (F0 m, 5664)) :
    st.regs.get64 .rsp = (Sym.ptr 0 32).eval (Env.ofMachine st R (fun _ => 0) ret) ∧
      ((Env.ofMachine st R (fun _ => 0) ret).base 0).toNat % 2 ^ 5 = 0 := by
  refine ⟨hrsp.trans ((f0_add m).symm.trans (eval_ptr hR 32).symm), ?_⟩
  rw [Env.base_eq hR]
  exact f0_al hpre

omit [XHostV] in
/-- Words of zero bytes (`memset`'s postcondition). -/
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

/-- The 48 bytes below `FB`: a callee's red zone and return address. -/
theorem zone_map {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (FB m - BitVec.ofNat 64 48) 48 ∧ NoWrap (FB m - BitVec.ofNat 64 48) 48 ∧
      (FB m - BitVec.ofNat 64 48).toNat = (F0 m).toNat - 16 := by
  obtain ⟨g1, g2, -, g4, -⟩ := geo hpre
  have := hpre.sp
  have hz : (FB m - BitVec.ofNat 64 48).toNat = (F0 m).toNat - 16 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  obtain ⟨h1, h2⟩ := part_ok (b := FB m - BitVec.ofNat 64 48) (n := 48) hpre.kMap hpre.kNw hk (by omega) (by omega)
  exact ⟨h1, h2, hz⟩

/-- A callee's red zone (40 bytes below its return address at `FB - 8`) is on the stack a step may write. -/
theorem zone_wl {m : MachineData} (hpre : Pre m) {p : BitVec 64} (h : InRange (FB m - BitVec.ofNat 64 48) 40 p) :
    Wl m p := by
  obtain ⟨g1, g2, -, g4, -⟩ := geo hpre
  have := hpre.sp
  have hz : (FB m - BitVec.ofNat 64 48).toNat = (F0 m).toNat - 16 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [inRange_iff (by omega), hz] at h
  exact ⟨by omega, by omega⟩

/-- The rows are apart from a callee's red zone. -/
theorem rows_zone {m : MachineData} (hpre : Pre m) : Apart (rowsP m) (16 * rowsN m) (FB m - BitVec.ofNat 64 48) 48 ∧
    16 * rowsN m < 2 ^ 64 := by
  obtain ⟨g1, g2, -, g4, -⟩ := geo hpre
  have := hpre.sp
  have rk := hpre.rK
  have rn := hpre.rNw
  unfold Apart at rk ⊢
  unfold NoWrap at rn
  have hz : (FB m - BitVec.ofNat 64 48).toNat = (F0 m).toNat - 16 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [hz]
  omega

/-- The frame's words through a callee writing the rows and its red zone below `FB - 8`. -/
theorem ms_keep {m : MachineData} (hpre : Pre m) {d d' : DataMem}
    (hf : SameOutside d d' fun p => InRange (rowsP m) (16 * rowsN m) p ∨ InRange (FB m - BitVec.ofNat 64 48) 40 p)
    {o : Nat} (ho : 32 + o + 8 ≤ 5664) : fwd m d' o = fwd m d o := by
  obtain ⟨g1, g2, -, g4, -⟩ := geo hpre
  have := hpre.sp
  have rk := hpre.rK
  have rn := hpre.rNw
  unfold Apart at rk
  unfold NoWrap at rn
  have hz : (FB m - BitVec.ofNat 64 48).toNat = (F0 m).toNat - 16 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  unfold fwd
  refine hf.word fun i hi h => ?_
  have hq : (FB m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (FB m).toNat + (o + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
  rcases h with h | h
  · rw [inRange_iff hpre.rNw, hq] at h
    omega
  · rw [inRange_iff (by omega), hq, hz] at h
    omega

/-- A frame word outside a callee's output `[FB + lo, FB + lo + n)`. -/
theorem range_keep {m : MachineData} (hpre : Pre m) {d d' : DataMem} {lo n : Nat} (hn : lo + n ≤ 5632)
    (hf : SameOutside d d' (InRange (FB m + BitVec.ofNat 64 lo) n)) {o : Nat} (ho : o + 8 ≤ lo ∨ lo + n ≤ o)
    (ho' : o + 8 ≤ 5632) : fwd m d' o = fwd m d o := by
  obtain ⟨g1, g2, -, g4, -⟩ := geo hpre
  have := hpre.sp
  unfold fwd
  refine hf.word fun j hj h => ?_
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
    BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)] at h
  omega

/-- A callee's output in the frame is on the stack a step may write. -/
theorem range_wl {m : MachineData} (hpre : Pre m) {lo n : Nat} (hn : lo + n ≤ 5632) {p : BitVec 64}
    (h : InRange (FB m + BitVec.ofNat 64 lo) n p) : Wl m p := by
  obtain ⟨g1, g2, -, g4, -⟩ := geo hpre
  have := hpre.sp
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
  exact ⟨by omega, by omega⟩

/-- A frame word past a walk that writes only the return address below `FB`. -/
theorem ret_keep {m : MachineData} (hpre : Pre m) {d d' : DataMem}
    (hf : SameOutside d d' (InRange (F0 m + BitVec.ofNat 64 24) (32 - 24))) {o : Nat} (ho : o + 8 ≤ 5632) :
    fwd m d' o = fwd m d o := by
  obtain ⟨g1, g2, -, g4, -⟩ := geo hpre
  have := hpre.sp
  unfold fwd
  refine hf.word fun j hj h => ?_
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
    BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)] at h
  omega

end

end

end X86.Pilot.PairValuesKit
