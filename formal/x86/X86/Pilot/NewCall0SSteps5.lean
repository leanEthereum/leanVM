module

public import X86.Pilot.NewCall0SKit3
import all X86.Pilot.NewCall0W3
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): `Enc`'s `update`s of `PK.seed`, the address and the message

`s831`: `PK.seed` (the tuple) absorbed by the hasher at 1216; `s835`: the address at 208; `s843`: the message at 784
absorbed by the clone at 2240. Each by `upd_call` from its walk to the call, the cut by `xe_next`.
-/

namespace X86.Pilot.NewCall0SSteps5

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit2 X86.Pilot.NewCall0SKit3 X86.Pilot.HasherModel
  X86.Pilot.NewCall0SBytes X86.Pilot.NewCall0W3

@[expose] public section

theorem adrs_split (l a b c d e : Nat) : be32 l ++ (adrs l a b c d e).drop 4 = adrs l a b c d e := by
  simp [adrs, be32]

variable [AllocModel] [XHost] {m : MachineData}

omit [AllocModel] [XHost] in
/-- A walk writing its return slot and a callee writing from `SP m + o` (`o ≥ 1216`) or under the frame keep the
frame below 1216. -/
theorem lo_call {o c e : Nat} (ho : 1216 ≤ o) {q : BitVec 64}
    (h : WY m [(0, 8, 16)] q ∨ ((R m).toNat + 16 + o ≤ q.toNat ∧ q.toNat < (R m).toNat + 16 + o + c ∨
      (R m).toNat - e ≤ q.toNat ∧ q.toNat < (R m).toNat + 8)) : Lo m q := by
  unfold Lo
  rcases h with ⟨r, hr, h1, h2⟩ | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    dsimp only at h1 h2
    omega
  · omega

omit [XHost] in
/-- A walk writing its return slot writes `StkY`. -/
theorem stk_ret (hpre : Pre m) {q : BitVec 64} (h : WY m [(0, 8, 16)] q) : StkY m q := by
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨r, hr, h1, h2⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  dsimp only at h1 h2
  refine ⟨by omega, by omega, by omega, fun o ho => ?_⟩
  have : 832 ≤ o := by simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
  omega

/-- **Absorbing `PK.seed`** (831 to 835). -/
theorem s831 {k : Nat} (hp : Placed code k)
    (hup : Spec (Labels.label HashTh.updL) HasherUpdate.Pre HasherUpdate.Post) : S831 k := by
  intro m hpre hP i d0 l st hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨tM, tN, tZ', tB, tO'⟩ := hP.tM i hX.sh.sb.rng.1 hX.sh.sb.rng.2
  unfold Apart at tZ'
  obtain ⟨hwf, hm⟩ := ematch hpre hX.sh hX.ek (Host.addrOf (k + 835)).toBitVec
  obtain ⟨hmR, -⟩ := mapR hpre hX.sh.sb.cf.kept
  ok_split w831_ok with kp bx dx si di sp r12 r14 ra ww rg
  walk_open hp w831 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 8, 16)]) := frR hm1 hwf ww (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  have hkm : Kept m.dmem st1.data.dmem := hX.sh.sb.cf.kept.trans hk1
  have h72 : (Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 835)).toBitVec).load 0 72 8 =
      sT m i := by
    rw [load_eq (r := 0) rfl hmR (by decide), ← sp_r m 56]
    exact hX.ek.lf.ws (56, sT m i) (by simp)
  have hsl : (sgOf m i l).length = 16 := by rw [← hX.ek.lf.sg]; exact bytesOf_length _ _ _
  have e0 : tO m i 0 = sT m i := by rw [tO, BitVec.add_zero]
  have hT := tuple_lo hpre hP hX.sh.sb hf1 (fun q hq => wy_stk hpre (by decide) hq) (o := 0) (n := 16) (by decide)
  rw [e0] at hT
  refine upd_call (o := 1216) (a := sT m i) (len := 16) hpre hP hX.sh hf1 (fun q hq => stk_ret hpre hq) hk1 hm1.df
    ((reg_of hm1 sp).trans (eval_ptr rfl 8)) (by decide) (by decide) (by decide)
    ((reg_of hm1 di).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm)) ((reg_of hm1 si).trans h72)
    (by rw [reg_of hm1 dx]; rfl) (fun j hj => hkm _ (tM j (by omega))) (by omega) ?_ ?_
    (hv_walk hpre hf1 hX.h1 (by decide)) hup hpc1 fun st2 hpc2 _ hsh hv2 hcs hf2 => .done _
      (xe_next hpre hX hpc2 hsh (hf1.trans hf2) (fun q hq => lo_call (o := 1216) (by decide) hq)
        (by rw [hcs .r14 rfl, reg_of hm1 r14]
            exact (eval_ptr rfl 224).trans ((sp_r m 208).symm.trans hX.ek.r14.symm))
        (by rw [hcs .r15 rfl]; exact reg_all hm1 kp (q := .r15) (by simp))
        (by rw [hcs .rbp rfl]; exact reg_all hm1 kp (q := .rbp) (by simp))
        (by rw [hcs .r12 rfl, reg_of hm1 r12]
            exact (eval_ptr rfl 1232).trans ((sp_r m 1216).symm.trans hX.ek.r12.symm))
        (by rw [hcs .rbx rfl, reg_of hm1 bx]
            exact (eval_ptr rfl 2256).trans ((sp_r m 2240).symm.trans hX.ek.rbx.symm))
        (by rw [hcs .r13 rfl]; exact reg_all hm1 kp (q := .r13) (by simp)) (by decide) (by decide) ?_
        (fun h => absurd h (by decide)))
  · unfold Apart
    rw [sp_r, r_off hpre (by omega)]
    omega
  · unfold Apart
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · rw [hT, List.take_zero, List.nil_append] at hv2
    rw [(encI_take hsl).1]
    exact hv2

/-- **Absorbing the address** (835 to 839). -/
theorem s835 {k : Nat} (hp : Placed code k)
    (hup : Spec (Labels.label HashTh.updL) HasherUpdate.Pre HasherUpdate.Post) : S835 k := by
  intro m hpre hP i d0 l st hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨hwf, hm⟩ := ematch hpre hX.sh hX.ek (Host.addrOf (k + 839)).toBitVec
  ok_split w835_ok with kp bx dx si di sp r12 r14 ra ww rg
  walk_open hp w835 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 8, 16)]) := frR hm1 hwf ww (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  have hkm : Kept m.dmem st1.data.dmem := hX.sh.sb.cf.kept.trans hk1
  have hsl : (sgOf m i l).length = 16 := by rw [← hX.ek.lf.sg]; exact bytesOf_length _ _ _
  have hD : (SP m + BitVec.ofNat 64 208).toNat = (R m).toNat + 224 := by
    rw [sp_r, r_off hpre (by omega)]
  have hb : bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 208) 32 = adrs l (trS m i l) 7 (lfS m i l) 0 0 := by
    rw [bytes_walk hpre hf1 (by decide), show 32 = 4 + 28 from rfl, bytesOf_add, BitVec.add_assoc,
      ← BitVec.ofNat_add, hX.ad4 (by decide), hX.ad, adrs_split]
  refine upd_call (o := 1216) (a := SP m + BitVec.ofNat 64 208) (len := 32) hpre hP hX.sh hf1
    (fun q hq => stk_ret hpre hq) hk1 hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 8)) (by decide) (by decide)
    (by decide) ((reg_of hm1 di).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm))
    ((reg_of hm1 si).trans ((eval_ptr rfl 224).trans (sp_r m 208).symm)) (by rw [reg_of hm1 dx]; rfl)
    (part_ok hpre.kMap hpre.kNw hkm (by omega) (by omega)).1 (by omega) ?_ ?_
    (hv_walk hpre hf1 hX.h1 (by decide)) hup hpc1 fun st2 hpc2 _ hsh hv2 hcs hf2 => .done _
      (xe_next hpre hX hpc2 hsh (hf1.trans hf2) (fun q hq => lo_call (o := 1216) (by decide) hq)
        (by rw [hcs .r14 rfl, reg_of hm1 r14]
            exact (eval_ptr rfl 224).trans ((sp_r m 208).symm.trans hX.ek.r14.symm))
        (by rw [hcs .r15 rfl]; exact reg_all hm1 kp (q := .r15) (by simp))
        (by rw [hcs .rbp rfl]; exact reg_all hm1 kp (q := .rbp) (by simp))
        (by rw [hcs .r12 rfl, reg_of hm1 r12]
            exact (eval_ptr rfl 1232).trans ((sp_r m 1216).symm.trans hX.ek.r12.symm))
        (by rw [hcs .rbx rfl, reg_of hm1 bx]
            exact (eval_ptr rfl 2256).trans ((sp_r m 2240).symm.trans hX.ek.rbx.symm))
        (by rw [hcs .r13 rfl]; exact reg_all hm1 kp (q := .r13) (by simp)) (by decide) (by decide) ?_
        (fun h => absurd h (by decide)))
  · unfold Apart
    rw [sp_r, r_off hpre (by omega), hD]
    omega
  · unfold Apart
    rw [hD, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · rw [hb, (encI_take hsl).1] at hv2
    rw [(encI_take hsl).2.1]
    exact hv2

/-- **Absorbing the message** into the clone (843 to 847). -/
theorem s843 {k : Nat} (hp : Placed code k)
    (hup : Spec (Labels.label HashTh.updL) HasherUpdate.Pre HasherUpdate.Post) : S843 k := by
  intro m hpre hP i d0 l st hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨hwf, hm⟩ := ematch hpre hX.sh hX.ek (Host.addrOf (k + 847)).toBitVec
  ok_split w843_ok with kp bx dx si di sp r12 r14 ra ww rg
  walk_open hp w843 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 8, 16)]) := frR hm1 hwf ww (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  have hkm : Kept m.dmem st1.data.dmem := hX.sh.sb.cf.kept.trans hk1
  have hsl : (sgOf m i l).length = 16 := by rw [← hX.ek.lf.sg]; exact bytesOf_length _ _ _
  have hD : (SP m + BitVec.ofNat 64 784).toNat = (R m).toNat + 800 := by
    rw [sp_r, r_off hpre (by omega)]
  have hb : bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 784) 16 = sgOf m i l := by
    rw [bytes_walk hpre hf1 (by decide), hX.ek.lf.sg]
  have hv1 := hv_walk hpre hf1 hX.h1 (by decide)
  refine upd_call (o := 2240) (a := SP m + BitVec.ofNat 64 784) (len := 16) hpre hP hX.sh hf1
    (fun q hq => stk_ret hpre hq) hk1 hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 8)) (by decide) (by decide)
    (by decide) ((reg_of hm1 di).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm))
    ((reg_of hm1 si).trans ((eval_ptr rfl 800).trans (sp_r m 784).symm)) (by rw [reg_of hm1 dx]; rfl)
    (part_ok hpre.kMap hpre.kNw hkm (by omega) (by omega)).1 (by omega) ?_ ?_
    (hv_walk hpre hf1 (hX.h2 (by decide)) (by decide)) hup hpc1 fun st2 hpc2 _ hsh hv2 hcs hf2 => .done _
      (xe_next hpre hX hpc2 hsh (hf1.trans hf2) (fun q hq => lo_call (o := 2240) (by decide) hq)
        (by rw [hcs .r14 rfl, reg_of hm1 r14]
            exact (eval_ptr rfl 224).trans ((sp_r m 208).symm.trans hX.ek.r14.symm))
        (by rw [hcs .r15 rfl]; exact reg_all hm1 kp (q := .r15) (by simp))
        (by rw [hcs .rbp rfl]; exact reg_all hm1 kp (q := .rbp) (by simp))
        (by rw [hcs .r12 rfl, reg_of hm1 r12]
            exact (eval_ptr rfl 1232).trans ((sp_r m 1216).symm.trans hX.ek.r12.symm))
        (by rw [hcs .rbx rfl, reg_of hm1 bx]
            exact (eval_ptr rfl 2256).trans ((sp_r m 2240).symm.trans hX.ek.rbx.symm))
        (by rw [hcs .r13 rfl]; exact reg_all hm1 kp (q := .r13) (by simp)) (by decide) (by decide) ?_
        (fun _ => ?_))
  · unfold Apart
    rw [sp_r, r_off hpre (by omega), hD]
    omega
  · unfold Apart
    rw [hD, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · refine HasherVal.congr hv1 hf2 fun j hj hq => ?_
    rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add, r_off hpre (by omega)] at hq
    omega
  · rw [hb, (encI_take hsl).2.1] at hv2
    rw [(encI_take hsl).2.2.1]
    exact hv2

end

end X86.Pilot.NewCall0SSteps5
