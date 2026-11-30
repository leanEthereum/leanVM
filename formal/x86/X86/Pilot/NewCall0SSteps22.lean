module

public import X86.Pilot.NewCall0SSteps21
public import X86.Pilot.NewCall0SSteps14
public import X86.Pilot.NewCall0SSteps20
import all X86.Pilot.NewCall0W3
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): a layer's one-time key leaf

`s959`: the leaf's address at 208 (layer `l`, the layer's tree and leaf, type 1), then `th(seed, ADRS, ends)` over the
chains' ends at 2240 into 1280 (`th_callS`).
-/

namespace X86.Pilot.NewCall0SSteps22

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.ADCallees X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit2 X86.Pilot.NewCall0SKit6 X86.Pilot.NewCall0SKit7
  X86.Pilot.NewCall0SKit12 X86.Pilot.NewCall0SKit13 X86.Pilot.NewCall0SBytes X86.Pilot.NewCall0SSteps7
  X86.Pilot.NewCall0SSteps13 X86.Pilot.NewCall0SSteps14 X86.Pilot.NewCall0W3

@[expose] public section

theorem bytes_adrs4 (d : DataMem) (a : BitVec 64) :
    bytesOf d a 32 = bytesOf d a 4 ++ bytesOf d (a + BitVec.ofNat 64 4) 4 ++ bytesOf d (a + BitVec.ofNat 64 8) 8 ++
      bytesOf d (a + BitVec.ofNat 64 16) 4 ++ bytesOf d (a + BitVec.ofNat 64 20) 4 ++
      bytesOf d (a + BitVec.ofNat 64 24) 8 := by
  rw [← bytesOf_add d a 4 4, ← bytesOf_add d a 8 8, ← bytesOf_add d a 16 4, ← bytesOf_add d a 20 4,
    ← bytesOf_add d a 24 8]

/-- **An address from its fields**: the layer and the zero word apart, the last two words together. -/
theorem adrs_eq4 {d : DataMem} {a : BitVec 64} {L T t K A B : Nat} (h0 : bytesOf d a 4 = be32 L)
    (h1 : bytesOf d (a + BitVec.ofNat 64 4) 4 = [0, 0, 0, 0]) (h2 : bytesOf d (a + BitVec.ofNat 64 8) 8 = be64 T)
    (h3 : bytesOf d (a + BitVec.ofNat 64 16) 4 = be32 t) (h4 : bytesOf d (a + BitVec.ofNat 64 20) 4 = be32 K)
    (h5 : bytesOf d (a + BitVec.ofNat 64 24) 8 = be32 A ++ be32 B) : bytesOf d a 32 = adrs L T t K A B := by
  rw [bytes_adrs4, h0, h1, h2, h3, h4, h5]
  simp only [adrs, List.append_assoc]

theorem t1 : (List.range 4).map (byteOf (BitVec.ofNat 64 16777216)) = be32 1 := by decide

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

omit [AllocModel] in
/-- The first `n` chain ends as one list. -/
theorem en_flat {l : Nat} {d : DataMem} {a : BitVec 64} : ∀ n, EnAt m i l d a n →
    bytesOf d a (16 * n) = (List.range n).flatMap fun c => chainS m.dmem (sT m i) l c (dgt (enL m i l) c)
  | 0, _ => by simp [bytesOf]
  | n + 1, h => by
    rw [show 16 * (n + 1) = 16 * n + 16 by omega, bytesOf_add, en_flat n (fun c hc => h c (by omega)), h n (by omega),
      List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- **A layer's leaf** (959 to 974). -/
theorem s959 {k : Nat} (hp : Placed code k)
    (hth : Spec (Labels.label X86.Code.F.Hash_th.sym) HashTh.Pre HashTh.Post) : S959 k := by
  intro m hpre hP i d0 l st hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hkm := hX.sh.sb.cf.kept
  obtain ⟨hmR, hnR⟩ := mapR hpre hkm
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 974)).toBitVec
  have hwf : E.WF := env0 hpre hkm _
  have hm : Match E S959 st.data := by
    have h0 : Match E (init [3392] [(.r12, .ptr 0 1232), (.r14, .ptr 0 2256), (.r15, .ptr 0 192),
        (.rbx, .ptr 0 2256), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.lk.r12.trans (sp_r m 1216)).trans (eval_ptr rfl 1232).symm,
        (hX.lk.r14.trans (sp_r m 2240)).trans (eval_ptr rfl 2256).symm,
        (hX.lk.r15.trans (sp_r m 176)).trans (eval_ptr rfl 192).symm,
        (hX.lk.rbx.trans (sp_r m 2240)).trans (eval_ptr rfl 2256).symm,
        hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w959_ok with kp ax bx cx dx si di sp r8 r12 r14 r15 ra l48 l44 l40 l32 l28 l24 ww rg
  walk_open hp w959 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 8, 16), (0, 224, 256)]) :=
    frR hm1 hwf ww (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  obtain ⟨hmR1, -⟩ := mapR hpre (hkm.trans hk1)
  have w72 : E.load 0 72 8 = sT m i := by
    rw [load_eq (r := 0) rfl hmR (by decide), show R m + BitVec.ofNat 64 72 = SP m + BitVec.ofNat 64 56 from
      (sp_r m 56).symm]
    exact hX.lk.ck.lf.ws (56, sT m i) List.mem_cons_self
  have fld : ∀ off w, w ≤ 8 → off + w ≤ 3392 → bytesOf st1.data.dmem (R m + BitVec.ofNat 64 off) w =
      (List.range w).map (byteOf ((loadSym w959.S0.mem 0 off w).eval E)) := fun off w hw ho => by
    rw [bytes_wordN hw (mapped_shift hmR1 ho), match_wordN hm1 hwf (r := 0) (by rw [rg]; rfl) rfl ho hw]
  have ra : ∀ o, SP m + BitVec.ofNat 64 208 + BitVec.ofNat 64 o = R m + BitVec.ofNat 64 (224 + o) := fun o => by
    rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]
  have n4 : ∀ o, o + 4 ≤ 3392 → (List.range 4).map (byteOf (E.load 0 o 4)) =
      bytesOf st.data.dmem (R m + BitVec.ofNat 64 o) 4 := fun o ho => by
    rw [load_eqN (r := 0) rfl hmR ho]
    exact (bytes_wordN (by decide) (mapped_shift hmR ho)).symm
  have hAd : bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 208) 32 =
      adrs l (trL m.dmem (sT m i) l) 1 (lfL m.dmem (sT m i) l) 0 0 := by
    refine adrs_eq4 ?_ ?_ ?_ ?_ ?_ ?_
    · rw [sp_r, fld 224 4 (by decide) (by decide), l24]
      have e := hX.lk.ck.kf.ly
      rw [sp_r] at e
      exact (n4 88 (by decide)).trans e
    · rw [ra, fld 228 4 (by decide) (by decide), l28]
      exact NewCall0SSteps20.z4
    · rw [ra, fld 232 8 (by decide) (by decide), l32]
      show (List.range 8).map (byteOf (E.load 0 32 8)) = _
      rw [load_eq (r := 0) rfl hmR (by decide)]
      have e := hX.lk.ck.kf.tr
      rw [sp_r] at e
      exact (bytes8 (mapped_shift hmR (o := 32) (by decide))).symm.trans e
    · rw [ra, fld 240 4 (by decide) (by decide), l40]
      exact t1
    · rw [ra, fld 244 4 (by decide) (by decide), l44]
      have e := hX.lk.ck.kf.lf
      rw [sp_r] at e
      exact (n4 104 (by decide)).trans e
    · rw [ra, fld 248 8 (by decide) (by decide), l48]
      exact NewCall0SSteps21.z8
  have hEn : bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 2240) 1024 =
      (List.range 64).flatMap fun c => chainS m.dmem (sT m i) l c (dgt (enL m i l) c) := by
    rw [bytes_walk hpre hf1 (by decide)]
    exact en_flat 64 hX.en
  refine th_callS (oo := 1280) (oa := 208) (ms := SP m + BitVec.ofNat 64 2240) (n := 1024) hpre hP hX.sh hf1
    (fun q hq => stk_wy hpre (by decide) (by decide) hq) hk1 hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 8))
    (by decide) (by decide) (by decide) (by decide) (by rw [sp_r]; exact mapped_shift hmR1 (by decide))
    (by rw [sp_r, r_off hpre (by decide)]; omega) (.inl (by rw [sp_r, r_off hpre (by decide)]; omega))
    ((reg_of hm1 di).trans ((eval_ptr rfl 1296).trans (sp_r m 1280).symm)) ((reg_of hm1 si).trans w72)
    ((reg_of hm1 dx).trans ((eval_ptr rfl 224).trans (sp_r m 208).symm))
    ((reg_of hm1 cx).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)) (reg_of hm1 r8) hth hpc1
    fun st2 hpc2 hsh2 hout hcs hf2 => .done _ ?_
  have hfA : SameOutside st.data.dmem st2.data.dmem (WZ m [(0, 8, 16), (0, 224, 256), (0, 1296, 1312)]) :=
    (hf1.trans hf2).mono fun q hq => by
      rcases hq with hq | hq
      · exact wz_of_wy (by decide) hq
      · rcases hq with hq | hq
        · exact .inl ⟨(0, 1296, 1312), by simp, by dsimp only; omega, by dsimp only; omega⟩
        · exact .inr (.inl (by omega))
  refine ⟨hpc2, hsh2, ⟨⟨lf_wz hpre hfA hX.lk.ck.lf (by decide) (by decide),
    kf_wz hpre hfA hX.lk.ck.kf (by decide) (by decide) (by decide), hX.lk.ck.cw,
    dg_wz hpre hfA (by decide) hX.lk.ck.dg,
    ws_wz hpre hfA hX.lk.ck.ws (by simp only [List.all_cons, List.all_nil, Bool.and_true]; decide),
    by rw [bytes_wz hpre hfA (by decide)]; exact hX.lk.ck.cb⟩,
    (hcs .r12 rfl).trans ((reg_of hm1 r12).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm)),
    (hcs .r14 rfl).trans ((reg_of hm1 r14).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)),
    (hcs .r15 rfl).trans ((reg_of hm1 r15).trans ((eval_ptr rfl 192).trans (sp_r m 176).symm)),
    (hcs .rbx rfl).trans ((reg_of hm1 bx).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm))⟩,
    by rw [hout, hAd, hEn]; rfl⟩

end

end X86.Pilot.NewCall0SSteps22
