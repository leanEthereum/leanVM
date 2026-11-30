module

public import X86.Pilot.NewCall0XSteps1
public import X86.Pilot.NewCall0XKit2
import all X86.Pilot.NewCall0W5
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's path head

`s1344`: the bottom digest a codeword (its tag at 80), so the leaf's copies: the digits to 320, the leaf to 378, to
the path's head at level 1.
-/

namespace X86.Pilot.NewCall0XSteps3

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0XSteps1 X86.Pilot.NewCall0W5

private theorem w1344_cp :
    (NewCall0XCopy.copyX w1344.S1.mem 0 336 0 272 58 && NewCall0XCopy.copyX w1344.S1.mem 0 394 0 650 16) = true := by
  decide +kernel

@[expose] public section

theorem curB_zero (m : MachineData) (i : Nat) :
    curB m i 0 = leafB m.dmem (xT m i) 0 (idxN m.dmem (xT m i)) (dgB m.dmem (xT m i)) := by
  simp only [curB, rootN, List.range_zero, List.foldl_nil]

variable [AllocModel] [XHost]

/-- **To the path's head** (1344 to 1367 at level 1). -/
theorem s1344 {k : Nat} (hp : Placed code k) : S1344 k := by
  intro m hpre _ i d0 _ st _ hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  obtain ⟨hmR, -⟩ := mapR hpre hX.xh.xb.cf.kept
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1180)).toBitVec
  have hwf : E.WF := env0 hpre hX.xh.xb.cf.kept _
  have hm : Match E S1344 st.data := by
    have h0 : Match E (init [3392] [(.r12, .ptr 0 1232), (.r13, .ptr 0 1247), (.rbx, .ptr 0 2256),
        (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.r12.trans (sp_r m 1216)).trans (eval_ptr rfl 1232).symm,
        (hX.r13.trans (sp_r m 1231)).trans (eval_ptr rfl 1247).symm,
        (hX.rbx.trans (sp_r m 2240)).trans (eval_ptr rfl 2256).symm, hX.xh.xb.rsp.trans (eval_ptr rfl 16).symm,
        trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  have h96 : E.load 0 96 1 = BitVec.ofNat 64 1 := by
    rw [load1, Env.base_eq (b := R m) (n := 3392) rfl]
    show BitVec.ofNat 64 ((st.data.dmem.get? (R m + BitVec.ofNat 64 96)).getD 0).toNat = _
    rw [← sp_r m 80, hX.tag]
    rfl
  have ld : ∀ o, o + 8 ≤ 3376 → E.load 0 (16 + o) 8 = word st.data.dmem (SP m + BitVec.ofNat 64 o) :=
      fun o ho => by
    rw [load_eq (r := 0) rfl hmR (by omega), sp_r]
  have hws := hX.ws
  ok_split w1344_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25
    b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29
  ok_split w1344_cp with cp1 cp2
  walk_open hp w1344 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true] at hc1
    rw [h96] at hc1
    exact absurd hc1 (by decide)
  · have hf1 := frR hm1 hwf b28 (r := 0) rfl (by decide)
    have hsp1 : rspOf st1.data = SP m := (reg_of hm1 b5).trans (eval_ptr rfl 16)
    have hlv1 := live_walk hpre hf1 (by decide)
    refine .done _ ⟨hpc1, ⟨xb_walk hpre hX.xh.xb hm1 hwf b28 rfl (by decide) hsp1,
      hat_walk hpre hX.xh.xb hX.xh.h hf1 (by decide) hlv1⟩, ws_walk hpre hX.ws hf1 rfl, Nat.le_refl _,
      by decide, hX.ok, ?_, ?_, reg_of hm1 b2, (reg_of hm1 b3).trans ((eval_ptr rfl 394).trans (sp_r m 378).symm),
      ?_, ?_, ?_, (reg_of hm1 b6).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm),
      (reg_of hm1 b7).trans ((eval_ptr rfl 1247).trans (sp_r m 1231).symm)⟩
    · have c := hX.cw1
      unfold CwAt at c ⊢
      rw [sp_r] at c ⊢
      exact cw_copy hm1 (sz := 3392) rfl cp1 (by decide) c
    · rw [sp_r, bytes_copy hm1 (sz := 3392) rfl cp2 (by decide), Nat.sub_self, curB_zero, ← hX.leaf, sp_r]
      rfl
    · rw [reg_of hm1 b8]
      show E.load 0 (16 + 88) 8 = _
      rw [ld 88 (by decide), hws (88, xT m i + BitVec.ofNat 64 64) (by simp [tbF])]
      simp only [sibA, lsO]
    · rw [reg_of hm1 b9]
      show E.load 0 (16 + 24) 8 = _
      exact (ld 24 (by decide)).trans (hws (24, BitVec.ofNat 64 (idxN m.dmem (xT m i))) (by simp [tbF, tbT]))
    · rw [reg_of hm1 b4]
      show E.load 0 (16 + 72) 8 = _
      exact (ld 72 (by decide)).trans (hws (72, xT m i + BitVec.ofNat 64 16) (by simp [tbF]))

end

end X86.Pilot.NewCall0XSteps3
