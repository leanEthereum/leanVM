module

public import X86.Pilot.NewCall0SSteps18
public import X86.Pilot.PathRange
import all X86.Pilot.NewCall0W4
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): the chain values' loop exit

`s1074`: after chain value `c`'s push, the next value (back to 1067) or, after the 64th, `path_range(l)`.
-/

namespace X86.Pilot.NewCall0SSteps24

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.ADCallees X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit2 X86.Pilot.NewCall0SKit7 X86.Pilot.NewCall0SKit8
  X86.Pilot.NewCall0SSteps5 X86.Pilot.NewCall0SSteps7 X86.Pilot.NewCall0SSteps13

@[expose] public section

theorem pr_size : ((X86.Code.image.find ".Lanon.2a5b96b8005186808ee6a69cd09d91e1.1").map fun p => usizes p.1) =
    some 24 := by decide +kernel

theorem pr_range {l : Nat} (hl : l < 3) : PathRange.startH l = sL l ∧ PathRange.finH l = sL l + hL l := by
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;> decide

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **The next chain value or `path_range`** (1074 to 1067 or 1079). -/
theorem s1074 {k : Nat} (hp : Placed code k)
    (hpr : Spec (Labels.label X86.Code.F.Scheme_path_range.sym) PathRange.Pre PathRange.Post) : S1074 k := by
  intro m hpre hP i d0 ⟨l, c⟩ st hX
  dsimp only at hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hkm := hX.sh.sb.cf.kept
  obtain ⟨hmR, hnR⟩ := mapR hpre hkm
  have hc := hX.lt
  have hl3 := hX.lf.lt
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1079)).toBitVec
  have hwf : E.WF := env0 hpre hkm _
  have hm : Match E NewCall0W4.S1074 st.data := by
    have h0 : Match E (init [3392] [(.r15, .ptr 0 112), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.r15.trans (sp_r m 96)).trans (eval_ptr rfl 112).symm,
        hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  have hbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (16 * (c + 1)) := hX.rbx
  have h16 : 16 * (c + 1) ≤ 1024 := by omega
  ok_split NewCall0W4.w1074_ok with kp0 sp0 r150 mem0 rg0 kp di sp r14 r15 ra ww rg
  walk_open hp NewCall0W4.w1074 hwf hX.pc hm [hbx] [h16] as st1 hm1 hc1 hpc1
  · -- The next value.
    have hne : 16 * (c + 1) ≠ 1024 := by leaf_only hc1 [hbx] [h16]
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    exact .done _ (.inl ⟨hpc1, sh_dmem hX.sh he hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 16)),
      by rw [he]; exact hX.lf, by rw [he]; exact hX.kf, hX.cw, by rw [he]; exact hX.ws, by rw [he]; exact hX.leaf,
      by omega, (reg_all hm1 kp0 (q := .rbx) (by simp)).trans hbx,
      (reg_all hm1 kp0 (q := .r12) (by simp)).trans hX.r12, (reg_of hm1 r150).trans ((eval_ptr rfl 112).trans
        (sp_r m 96).symm)⟩)
  · -- `path_range(l)`.
    have heq : 16 * (c + 1) = 1024 := by leaf_only hc1 [hbx] [h16]
    have hf1 : SameOutside st.data.dmem st1.data.dmem (WY m [(0, 8, 16)]) := frR hm1 hwf ww (r := 0) rfl (by decide)
    have hk1 := hm1.kept hwf
    have hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8 := (reg_of hm1 sp).trans (eval_ptr rfl 8)
    have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
    have hdi : st1.data.regs.get64 .rdi = BitVec.ofNat 64 l := by
      rw [reg_of hm1 di]
      show E.load 0 144 8 = _
      rw [load_eq (r := 0) rfl hmR (by decide), show R m + BitVec.ofNat 64 144 = SP m + BitVec.ofNat 64 128 from
        (sp_r m 128).symm]
      exact hX.kf.ws (128, _) List.mem_cons_self
    have hZ := ADEqT.apart_img pr_size (by decide) (by decide) hP.imgK (r := (Z m, stack + KS + 8))
      List.mem_cons_self hpre.kNw (by show 0 < stack + KS + 8; omega)
    have hnw := hP.prNw
    unfold Apart at hZ
    dsimp only at hZ
    unfold NoWrap at hnw
    have hpre1 : PathRange.Pre st1.data := by
      refine ⟨by rw [hdi, BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hl3,
        name_walk hpre hP hX.sh.sb hf1 pr_size (by decide)
        (Loaded.bytesAt hP.img (by decide +kernel)) rfl, hP.prNw, ?_, ?_, ?_⟩
      · rw [hsp1]
        exact (part_ok hpre.kMap hpre.kNw (hkm.trans hk1) (by omega) (by omega)).1
      · rw [hsp1]
        unfold NoWrap
        omega
      · rw [hsp1]
        unfold Apart
        show _ ∨ _
        rw [hR8]
        unfold PathRange.lab PathRange.hL
        omega
    refine call_leaf hpc1 hpr hpre1 fun st2 hpc2 hsp2 hQ => ?_
    obtain ⟨hax, hdx, hd2, hsv⟩ := hQ
    rw [hdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show l < 2 ^ 64 by omega), (pr_range hl3).1] at hax
    rw [hdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show l < 2 ^ 64 by omega), (pr_range hl3).2] at hdx
    have hsp : rspOf st2.data = SP m := by
      rw [hsp2, hsp1, BitVec.add_assoc]
      rfl
    have hfA : SameOutside st.data.dmem st2.data.dmem (WZ m [(0, 8, 16)]) := fun q hq => by
      rw [hd2]
      exact hf1 q fun h => hq (wz_of_wy (by decide) h)
    have hc63 : c + 1 = 64 := by omega
    rw [hc63] at hX
    refine .done _ (.inr ⟨hpc2, sh_stack hpre hX.sh (fun q hq => (hd2 ▸ hf1 q hq)) (fun q hq => stk_ret hpre hq)
      (by rw [hd2]; exact hk1) (hsv.2.2.trans hm1.df) hsp,
      lf_wz hpre hfA hX.lf (by decide) (by decide), kf_wz hpre hfA hX.kf (by decide) (by decide) (by decide), hX.cw,
      ws_wz hpre hfA hX.ws (by simp only [List.all_cons, List.all_nil, Bool.and_true]; decide),
      by rw [bytes_wz hpre hfA (by decide)]; exact hX.leaf, hax, hdx,
      (hsv.1 .r14 rfl).trans (reg_of hm1 r14),
      (hsv.1 .r15 rfl).trans ((reg_of hm1 r15).trans ((eval_ptr rfl 112).trans (sp_r m 96).symm))⟩)

end

end X86.Pilot.NewCall0SSteps24
