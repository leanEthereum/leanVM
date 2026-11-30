module

public import X86.Pilot.NewCall0SSteps30
public import X86.Pilot.NewCall0SSteps14
public import X86.Pilot.NewCall0SCopy
import all X86.Pilot.NewCall0SW654
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): `sp_counter`'s `exponent_bytes`

`s974`: the codeword's sum checked (the word 128 at 64 known to the walk, `w974d`), the digits copied from 320 to
1216, the leaf from 1280 to 144, the counter's bytes from 136 to 320, then `exponent_bytes` of the counter into the
vector at 2240 (`fi_callS`). The copies through byte assemblies are `copyY` facts on the walk's state.
-/

namespace X86.Pilot.NewCall0SSteps31

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit7 X86.Pilot.NewCall0SKit18 X86.Pilot.NewCall0SSteps7
  X86.Pilot.NewCall0SSteps13 X86.Pilot.NewCall0SSteps14 X86.Pilot.NewCall0SSteps30 X86.Pilot.NewCall0SCopy
  X86.Pilot.NewCall0SW654

@[expose] public section

variable [AllocModel] {m : MachineData} {i : Nat} {d0 : DataMem}

omit [AllocModel] in
/-- A walk's copy in the frame, at `SP m`'s offsets. -/
theorem cpyF [Labels] {d d1 : MachineData} {vars : Nat → BitVec 64} {ret : BitVec 64} {S : SState}
    (hm : Match (Env.ofMachine d [(R m, 3392)] vars ret) S d1) {o s n : Nat}
    (h : copyY S.mem 0 (16 + o) 0 (16 + s) n = true) (hn : 16 + o + n ≤ 3392) :
    ∀ j < n, d1.dmem.get? (SP m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
      some ((d.dmem.get? (SP m + BitVec.ofNat 64 s + BitVec.ofNat 64 j)).getD 0) := by
  intro j hj
  have e : ∀ x, SP m + BitVec.ofNat 64 x + BitVec.ofNat 64 j = R m + BitVec.ofNat 64 (16 + x + j) := fun x => by
    rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e, e]
  exact Match.copyY hm h rfl hn rfl hj

omit [AllocModel] in
/-- Digits copied byte by byte. -/
theorem cpy_dg {d d' : DataMem} {a a' : BitVec 64} {e : List UInt8}
    (h : ∀ j < 64, d'.get? (a' + BitVec.ofNat 64 j) = some ((d.get? (a + BitVec.ofNat 64 j)).getD 0))
    (hd : DgAt d a e) : DgAt d' a' e := fun j hj => by rw [h j hj, hd j hj]; rfl

variable [XHost]

/-- **`exponent_bytes` of the counter** (974 to 1019). -/
theorem s974 {k : Nat} (hp : Placed code k)
    (hfi : Spec (Labels.label X86.Code.F.From_iter.sym) FromIterGp.Pre FromIterGp.Post) : S974 k := by
  intro m hpre hP i d0 l st hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hkm := hX.sh.sb.cf.kept
  obtain ⟨hmR, hnR⟩ := mapR hpre hkm
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1019)).toBitVec
  have hwf : E.WF := env0 hpre hkm _
  have w64 : word st.data.dmem (R m + BitVec.ofNat 64 80) = BitVec.ofNat 64 128 := by
    rw [show R m + BitVec.ofNat 64 80 = SP m + BitVec.ofNat 64 64 from (sp_r m 64).symm]
    exact hX.lk.ck.ws (64, _) List.mem_cons_self
  have hm : Match E S974d st.data := by
    have h0 : Match E (init [3392] [(.r12, .ptr 0 1232), (.r14, .ptr 0 2256), (.r15, .ptr 0 192),
        (.rbx, .ptr 0 2256), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.lk.r12.trans (sp_r m 1216)).trans (eval_ptr rfl 1232).symm,
        (hX.lk.r14.trans (sp_r m 2240)).trans (eval_ptr rfl 2256).symm,
        (hX.lk.r15.trans (sp_r m 176)).trans (eval_ptr rfl 192).symm,
        (hX.lk.rbx.trans (sp_r m 2240)).trans (eval_ptr rfl 2256).symm,
        hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5]))
      |>.withKnownBytes fun j hj => ?_
    rw [Env.base_eq (b := R m) (n := 3392) rfl, show R m + BitVec.ofNat 64 (80 + j) =
      R m + BitVec.ofNat 64 80 + BitVec.ofNat 64 j by rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
    show st.data.dmem.get? (R m + BitVec.ofNat 64 80 + BitVec.ofNat 64 j) = _
    rw [get?_of_word (NewCall0SBytes.mapped_shift hmR (o := 80) (k := 8) (by decide)) hj, w64]
    rfl
  ok_split w974d_ok with kp ax bx cx dx si di bp sp r12 r13 r14 r15 ra ww rg
  have hcp := w974_cp
  simp only [Bool.and_eq_true] at hcp
  obtain ⟨⟨c1, c2⟩, c3⟩ := hcp
  walk_open hp w974d hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 8, 16), (0, 160, 176), (0, 272, 321), (0, 336, 340),
      (0, 448, 455), (0, 912, 961), (0, 1024, 1040), (0, 1232, 1296)]) :=
    frR hm1 hwf ww (r := 0) rfl (by decide)
  let stv : MachineState := { st with data := { st.data with dmem := st1.data.dmem } }
  have hshv : SH m i d0 (hsOf m i l) stv :=
    sh_stack hpre hX.sh (st' := stv) hf (fun q hq => stk_wy hpre (by decide) (by decide) hq) (hm1.kept hwf) rfl
      hX.sh.sb.rsp
  have hb : bytesOf stv.data.dmem (SP m + BitVec.ofNat 64 320) 4 = be32 (ctS m i l) :=
    (cpy_bytes (cpyF hm1 (o := 320) (s := 136) c3 (by decide))).trans hX.lk.ck.cb
  refine fi_callS (o := 2240) (s := 320) (n := 4) hfi hpre hP hshv (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (st1 := st1) (fun _ _ => rfl) (Kept.refl _) hm1.df
    ((reg_of hm1 sp).trans (eval_ptr rfl 8)) ((reg_of hm1 di).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm))
    ((reg_of hm1 si).trans ((eval_ptr rfl 336).trans (sp_r m 320).symm))
    ((reg_of hm1 dx).trans ((eval_ptr rfl 340).trans (sp_r m (320 + 4)).symm)) hpc1
    fun st2 hpc2 hsh2 hV hD hcs hfk => .done _ ?_
  rw [hb] at hV
  have hk2 : SameOutside st1.data.dmem st2.data.dmem (WZ m [(0, 8, 16), (0, 16 + 2240, 16 + 2240 + 24)]) :=
    fko_wz hpre hfk
  have hfA : SameOutside st.data.dmem st2.data.dmem (WZ m [(0, 8, 16), (0, 160, 176), (0, 272, 321), (0, 336, 340),
      (0, 448, 455), (0, 912, 961), (0, 1024, 1040), (0, 1232, 1296), (0, 2256, 2280)]) :=
    (hf.trans hk2).mono fun q hq => by
      rcases hq with hq | hq
      · exact wz_of_wy (by decide) hq
      · rcases hq with hq | hq
        · exact wz_of_wy (by decide) hq
        · exact .inr hq
  have R : ∀ q, calleeSaved q = true → st2.data.regs.get64 q = st1.data.regs.get64 q := fun q hq => hcs q hq
  have hleaf : bytesOf st2.data.dmem (SP m + BitVec.ofNat 64 144) 16 = lfB m i l := by
    rw [bytes_wz hpre hk2 (by decide), cpy_bytes (cpyF hm1 (o := 144) (s := 1280) c2 (by decide))]
    exact hX.lf
  have hdg : DgAt st2.data.dmem (SP m + BitVec.ofNat 64 1216) (enL m i l) :=
    dg_wz hpre hk2 (by decide) (cpy_dg (cpyF hm1 (o := 1216) (s := 320) c1 (by decide)) hX.lk.ck.dg)
  refine ⟨hpc2, hsh2, ⟨lf_wz hpre hfA hX.lk.ck.lf (by decide) (by decide),
    kf_wz hpre hfA hX.lk.ck.kf (by decide) (by decide) (by decide), hX.lk.ck.cw,
    ws_wz hpre hfA hX.lk.ck.ws (by simp only [List.all_cons, List.all_nil, Bool.and_true]; decide), hleaf, hdg,
    (R .rbp rfl).trans (reg_of hm1 bp)⟩,
    ⟨(R .r13 rfl).trans ((reg_of hm1 r13).trans ((eval_ptr rfl 1247).trans (sp_r m 1231).symm)),
    (R .r14 rfl).trans ((reg_of hm1 r14).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)),
    (R .r15 rfl).trans ((reg_of hm1 r15).trans ((eval_ptr rfl 192).trans (sp_r m 176).symm)),
    (R .r12 rfl).trans ((reg_of hm1 r12).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm))⟩, hV, hD,
    (R .rbx rfl).trans ((reg_of hm1 bx).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm))⟩

end

end X86.Pilot.NewCall0SSteps31
