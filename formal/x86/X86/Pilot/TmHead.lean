module

public import X86.Pilot.TmKit
public import X86.Pilot.AllocZeroed
public import X86.Pilot.RustAlloc
public meta import X86.Code.F.Try_map_cffc5a46
public meta import X86.Sym

/-!
# `Try_map`: a turn's head

The slice's length checked (`8 n` within `isize::MAX - 7`, `ovf_true`), then `__rust_alloc(8 n, 8)` (`AL`), or for an
empty slice the dangling 8 straight to the call to `stack_offsets` (`MP`).
-/

namespace X86.Pilot.TryMap

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Try_map_cffc5a46 X86.Pilot.TmWalks

@[expose] public section

def raL : Label := X86.Code.F.Rustc_rust_alloc_f38707ec.sym

/-- The overflow test passes for `8 n ≤ isize::MAX - 7`. -/
theorem ovf_true [Labels] {env : Env} (h : 8 * (env.load 1 8 8).toNat ≤ K) : ovf.eval env = true := by
  unfold K at h
  have hc : (BitVec.ofNat 64 9223372036854775800).toNat = 9223372036854775800 := rfl
  have hx : (BinOp.apply .mul .W64 (env.load 1 8 8) (BitVec.ofNat 64 8)).toNat = 8 * (env.load 1 8 8).toNat := by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  have hu : (!CmpOp.apply .ult .W64 (BinOp.apply .mul .W64 (env.load 1 8 8) (BitVec.ofNat 64 8))
      (BitVec.ofNat 64 9223372036854775800) && !CmpOp.apply .eq .W64 (BinOp.apply .mul .W64 (env.load 1 8 8)
      (BitVec.ofNat 64 8)) (BitVec.ofNat 64 9223372036854775800)) = false := by
    rcases Nat.lt_or_eq_of_le h with hlt | heq
    · have e : CmpOp.apply .ult .W64 (BinOp.apply .mul .W64 (env.load 1 8 8) (BitVec.ofNat 64 8))
          (BitVec.ofNat 64 9223372036854775800) = true := by
        simp only [CmpOp.apply, low_W64, BitVec.ult, hx, hc, decide_eq_true_eq]
        exact hlt
      rw [e]
      rfl
    · have e : CmpOp.apply .eq .W64 (BinOp.apply .mul .W64 (env.load 1 8 8) (BitVec.ofNat 64 8))
          (BitVec.ofNat 64 9223372036854775800) = true := by
        simp only [CmpOp.apply, low_W64, beq_iff_eq]
        exact BitVec.eq_of_toNat_eq (by rw [hx, hc]; exact heq)
      rw [e, Bool.not_true, Bool.and_false]
  have hv : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (env.load 1 8 8) (BitVec.ofNat 64 61))
      (BitVec.ofNat 64 0) = true := by
    simp only [CmpOp.apply, low_W64, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 61) = 61 from rfl]
    rw [show (env.load 1 8 8).ushiftRight 61 = env.load 1 8 8 >>> 61 from rfl, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    omega
  simp only [ovf, m8, K, SBool.eval, Sym.eval]
  refine (AllocZeroed.orflags _ _ _ _).trans ?_
  rw [hu, hv]
  rfl

variable [AllocModel] [XHostV]

/-- **A turn's head**: to `__rust_alloc` and back, or (an empty slice) to the call to `stack_offsets`. -/
theorem headStep {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (MallocKit.NonNull RustAlloc.Post)) {m : MachineData}
    (hpre : Pre m) {i : Nat} (st : MachineState) (hH : H k m i st) :
    Eventually (stepX) (fun st' => AL k m i st' ∨ MP k m i st') st := by
  have hk := hH.inv.cf.kept
  have hlt := hH.lt
  have hn8 := hpre.n8 i hlt
  obtain ⟨hB, hW, h0, w0, wG, b0, -, -, -, a0, aW, aG⟩ := geo hpre
  have hBW := B_W hpre
  obtain ⟨hBm, hBn⟩ := frame_ok hpre hk
  have eA : (arrOf m + BitVec.ofNat 64 (16 * i)).toNat = (arrOf m).toNat + 16 * i :=
    toNat_add_ofNat _ _ (by omega_only [a0, hlt])
  have aM : Mapped st.data.dmem (arrOf m + BitVec.ofNat 64 (16 * i)) 16 :=
    (hpre.aMap.shift (by omega_only [hlt])).of_kept hk
  have aN : NoWrap (arrOf m + BitVec.ofNat 64 (16 * i)) 16 := by unfold NoWrap; omega_only [eA, a0, hlt]
  have hBn' := hBn
  have aN' := aN
  unfold NoWrap at hBn' aN'
  let E := Env.ofMachine st.data [(B m, 216), (arrOf m + BitVec.ofNat 64 (16 * i), 16)] (fun _ => 0)
    (Host.addrOf (k + 28)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩, ⟨aM, aN⟩] [hBn', aN', eA, hB, hW, h0, hBW, aW, hlt]
  have hm : Match E S13 st.data := by
    match_with using [S13] [hH.rsp, hH.rbx, hH.rcx] []
    refine alias_nat (o := 0) rfl ?_
    show (st.data.regs.get64 .r14).toNat = _
    rw [hH.r14]
    simp only [Nat.add_zero]
    exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm
  -- the slice's words, as at the entry
  have hnx : ∀ o, o < 48 → ¬Xf m (arrOf m + BitVec.ofNat 64 o) := fun o ho hx => by
    have e3 : (arrOf m + BitVec.ofNat 64 o).toNat = (arrOf m).toNat + o := toNat_add_ofNat _ _ (by omega_only [a0, ho])
    rcases hx with h | h | h
    · rw [inW hpre (by omega_only []), e3] at h; omega_only [h, aW, ho]
    · rw [inRange_iff (by omega_only [b0]), e3] at h; omega_only [h, aG, ho]
    · have := hpre.aMap o ho
      rw [h] at this
      exact absurd this (by decide)
  have hA : ∀ o, o + 8 ≤ 16 → E.load 1 o 8 = word m.dmem (arrOf m + BitVec.ofNat 64 (16 * i + o)) := by
    intro o ho
    rw [load_eq (r := 1) rfl aM (by omega_only [ho]), add_ofNat_add]
    refine hH.inv.fr.word fun u hu => ?_
    rw [show arrOf m + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 o + BitVec.ofNat 64 u =
      arrOf m + BitVec.ofNat 64 (16 * i + o + u) by rw [add_ofNat_add, add_ofNat_add]]
    exact hnx _ (by omega_only [hlt, ho, hu])
  have hl8 : E.load 1 8 8 = BitVec.ofNat 64 (nT m i) := (hA 8 (by decide)).trans (by
    unfold nT nW; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have hl0 : E.load 1 0 8 = bpT m i := hA 0 (by decide)
  have hov : ovf.eval E = true := ovf_true (by rw [hl8, BitVec.toNat_ofNat]; omega_only [hn8])
  have hK : nT m i * 8 < 2 ^ 64 := by unfold K at hn8; omega_only [hn8]
  ok_split w13_ok with hr0 hkp1 hbx1 hsp1 h131 h121 hw1 hww1 hrg1 hrg2 hkp3 hbx3 hdi3 hsi3 hsp3 h123 h153 hra3
    hww3 hrg3
  walk_open hp w13 hwf hH.pc hm [hl8] [hK] as st1 hm1 hc1 hpc1
  · -- the overflow test: excluded
    exfalso
    have h1 : (SBool.not ovf).eval E = true := hc1.1
    simp only [SBool.eval, hov] at h1
    exact absurd h1 (by decide)
  · -- an empty slice: to the call
    have hn0 : nT m i = 0 := by leaf_only hc1 [hl8] [hK]
    obtain ⟨hI1, -⟩ := Inv.walk hpre (by omega) hH.inv hm1 hwf hww1 rfl (by decide)
      (by simp [wordsAvoid, ws]) (by simp)
    have hw24 := hm1.word hwf (r := 0) (o := 24) (sz := 216) (by rw [hrg1]; rfl) rfl (by decide)
    rw [hw1] at hw24
    have hnW : nW m i = 0 := BitVec.eq_of_toNat_eq (by unfold nT at hn0; rw [hn0]; rfl)
    refine .done _ (.inr ⟨hpc1, hlt, hI1, (reg_of hm1 hsp1).trans (eval_ptr rfl 8),
      (reg_all hm1 hkp1 (by simp)).trans hH.rbp, (reg_all hm1 hkp1 (by simp)).trans hH.r14,
      (reg_of hm1 hbx1).trans (eval_ptr rfl 32), (reg_of hm1 h121).trans hnW.symm, .inl ⟨hn0, hw24⟩,
      fun h => absurd hn0 h⟩)
  · -- `__rust_alloc(8 n, 8)`
    have hn0 : nT m i ≠ 0 := by leaf_only hc1 [hl8] [hK]
    obtain ⟨hI1, hf1⟩ := Inv.walk hpre (by omega) hH.inv hm1 hwf hww3 rfl (by decide)
      (by simp [wordsAvoid, ws]) (by simp)
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hk1m : Kept m.dmem st1.data.dmem := hI1.cf.kept
    have hsp : rspOf st1.data = B m := (reg_of hm1 hsp3).trans (ptr0 rfl)
    have hrs : (rspOf st1.data).toNat = (B m).toNat := by rw [hsp]
    have hal : RustAlloc.alignOf st1.data = 8 := by
      unfold RustAlloc.alignOf; rw [reg, reg_of hm1 hsi3]; rfl
    have hsz : RustAlloc.sizeOf st1.data = 8 * nT m i := by
      unfold RustAlloc.sizeOf
      rw [reg, reg_of hm1 hdi3]
      show (BinOp.apply .mul .W64 (E.load 1 8 8) (BitVec.ofNat 64 8)).toNat = _
      rw [hl8, mulN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hK, Nat.mul_comm]
    have eRW : RustAlloc.W st1.data = W m + BitVec.ofNat 64 136 := by
      apply BitVec.eq_of_toNat_eq
      unfold RustAlloc.W
      rw [toNat_below (by omega_only [hrs, hBW]), toNat_add_ofNat _ _ (by omega_only [w0]), hrs]
      omega_only [hBW]
    have eRn : (W m + BitVec.ofNat 64 136).toNat = (W m).toNat + 136 := toNat_add_ofNat _ _ (by omega_only [w0])
    obtain ⟨rM, rN⟩ := part_ok hpre.wMap hpre.wNw hk1m (b := W m + BitVec.ofNat 64 136) (n := stack + 40)
      (by omega_only [eRn]) (by omega_only [eRn, hBW])
    have hP : RustAlloc.Pre st1.data :=
      ⟨by rw [hal]; decide, by omega_only [hrs, hBW], by rw [eRW]; exact rM, by rw [eRW]; exact rN,
        by rw [eRW]; unfold Apart; omega_only [eRn, wG], hI1.cf.df.trans hpre.df⟩
    let X : BitVec 64 → Prop := fun q => st1.data.dmem.get? q = none ∨ InRange base size q ∨
      InRange (W m) (stack + 168) q
    have hQX : ∀ d', MallocKit.NonNull RustAlloc.Post st1.data d' →
        SameOutside st1.data.dmem d'.dmem X ∧ Saved st1.data d' := fun d' ⟨⟨_, hnz, hsv⟩, hax⟩ => by
      obtain ⟨hF, -, -, hfr⟩ := hnz hax
      refine ⟨hfr.mono fun q h => ?_, hsv⟩
      rcases h with h | h | h
      · obtain ⟨u, hu, rfl⟩ := inR_ex h
        exact .inl (hF.2.1 u hu)
      · exact .inr (.inl h)
      · rw [eRW, inRange_iff (by omega_only [eRn, w0]), eRn] at h
        exact .inr (.inr ((inW hpre (by omega_only [])).mpr (by omega_only [h])))
    have hXfr : ∀ q, (B m).toNat ≤ q.toNat → q.toNat < (B m).toNat + 216 → ¬X q := fun q h1 h2 hx => by
      rcases hx with h | h | h
      · have := frame_map hpre hk1m ⟨h1, h2⟩
        rw [h] at this; exact absurd this (by decide)
      · rw [inRange_iff (by omega_only [b0])] at h; omega_only [h, h1, h2, hBW, w0, wG]
      · rw [inW hpre (by omega_only [])] at h; omega_only [h, h1, hBW]
    refine CallFrame.step hI1.cf hpc1 hra hP hQX (fun q hq j hj => ?_)
      fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ (.inl ?_)
    · have ho := ws_off hq
      have e := ws_nat hpre (o := q.1) (j := j) (by omega)
      exact hXfr _ (by omega) (by omega)
    obtain ⟨hf2, -⟩ := hQX _ hq
    obtain ⟨⟨-, hnz, hsv⟩, hax⟩ := hq
    obtain ⟨hF, -, hadd, -⟩ := hnz hax
    rw [hsz] at hF hadd
    have hk2 : Kept st1.data.dmem st2.data.dmem := hsv.2.1
    have hS : ∀ t < i, ∀ u < 32, ¬X (slot m t + BitVec.ofNat 64 u) := fun t ht u hu => by
      have e := ws_nat hpre (o := 64 + 32 * t) (j := u) (by omega)
      exact hXfr _ (by unfold slot; omega) (by unfold slot; omega)
    have hblk : ∀ t < i, blkW m st2.data.dmem t = blkW m st1.data.dmem t := fun t ht =>
      hf2.word fun u hu => by
        rw [slot, ← add_ofNat_add, ← add_ofNat_add]
        have := hS t ht (8 + u) (by omega)
        rwa [slot, ← add_ofNat_add] at this
    refine ⟨hpc2, hlt, hI1.keep hcf2 hf2 (fun q h => ?_) hS (fun t ht hn u hu h => ?_) hk2,
      by rw [rsp_back (o := 0) (by rw [hsp]; exact (BitVec.add_zero _).symm) hsp2],
      by rw [hcs2 _ rfl]; exact (reg_all hm1 hkp3 (by simp)).trans hH.rbp,
      by rw [hcs2 _ rfl]; exact (reg_all hm1 hkp3 (by simp)).trans hH.r14,
      by rw [hcs2 _ rfl]; exact (reg_of hm1 hbx3).trans (eval_ptr rfl 32),
      by rw [hcs2 _ rfl, reg_of hm1 h123]; exact (hA 8 (by decide)),
      by rw [hcs2 _ rfl, reg_of hm1 h153]; exact hl0, hn0, hax,
      ⟨hF.1, hF.2.2.1, hF.2.2.2, hadd.1, fun u hu => noneOfKept hk1m (hF.2.1 u hu),
        fun t ht hn => ?_⟩⟩
    · rcases h with h | h | h
      · exact .inr (.inr (noneOfKept hk1m h))
      · exact .inr (.inl h)
      · exact .inl (inW_mono' hpre h)
    · have hl := hI1.lay t ht
      rcases h with h | h | h
      · have := hl.blk_map hn hu
        unfold blkW slot at h
        rw [h] at this; exact absurd this (by decide)
      · exact hl.blk_notG hn hu h
      · exact hl.blk_notW hpre hn hu (by omega) h
    · rw [hblk t ht]
      exact freshApart hF.2.1 hF.1 ((hI1.lay t ht).2.2.2.2.1 hn).2.2.2.1 (by omega) (by omega)

end

end X86.Pilot.TryMap
