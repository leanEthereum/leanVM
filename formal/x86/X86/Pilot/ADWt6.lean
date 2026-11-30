module

public import X86.Pilot.ADWt5
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s weights: `axpy` (485 to 493)
-/

namespace X86.Pilot.ADWt

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.SampleVecModel X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **`axpy` of the claim's table into the weights** (485 to 493). -/
theorem step485 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {n i : Nat}
    {st : MachineState} (hA : A485 k K m n i st) : Eventually stepX (A493 k K m n i) st := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hv40 := hpre.v40
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 493)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hm : Match E S485 st.data := by match_with using [S485] [hrsp] []
  ok_split w485_ok with k0 bx0 cx0 dx0 si0 di0 sp0 r80 r90 ra0 ww0 rg0
  walk_open hp w485 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)]) := frR hm1 hwf ww0 (r := 0) rfl (by decide)
  have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 sp0).trans (ptr0 rfl)
  have hld : ∀ o, o + 8 ≤ 1000 → E.load 0 (o + 8) 8 = word st.data.dmem (fa m o) := fun o ho => by
    rw [load_eq (r := 0) rfl hR.1 (by omega), r0_fa m rfl]
  have hN := wt_len hpre hA.wt
  have hNl : 2 ^ (vars m - 10) ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) (by omega)
  have hN0 : 0 < 2 ^ (vars m - 10) := Nat.two_pow_pos _
  have hdi1 : reg st1.data .rdi = ptrAt st.data.dmem (fa m 80) := by
    refine (reg_of hm1 di0).trans ?_
    show E.load 0 (0 + 8) 8 = _
    rw [hld 0 (by decide)]
    exact hA.ws (0, ptrAt st.data.dmem (fa m 80)) (by simp [ws5])
  have hsi1 : reg st1.data .rsi = BitVec.ofNat 64 (2 ^ (vars m - 10)) := by
    refine (reg_of hm1 si0).trans ?_
    show E.load 0 (8 + 8) 8 = _
    rw [hld 8 (by decide), ← hN]
    exact hA.ws (8, BitVec.ofNat 64 (lenAt st.data.dmem (fa m 80))) (by simp [ws5])
  have hr81 : reg st1.data .r8 = ptrAt st.data.dmem (fa m 256) := by
    refine (reg_of hm1 r80).trans ?_
    show E.load 0 (264 + 8) 8 = _
    rw [hld 264 (by decide)]; unfold ptrAt; rw [fa_off]
  have hbx1 : st1.data.regs.get64 .rbx = ptrAt st.data.dmem (fa m 256) := by
    refine (reg_of hm1 bx0).trans ?_
    show E.load 0 (264 + 8) 8 = _
    rw [hld 264 (by decide)]; unfold ptrAt; rw [fa_off]
  have h91 : reg st1.data .r9 = BitVec.ofNat 64 (2 ^ (vars m - 10)) := by
    refine (reg_of hm1 r90).trans ?_
    show E.load 0 (272 + 8) 8 = _
    rw [hld 272 (by decide), ← hA.el]
    unfold lenAt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, fa_off]
  have hE1 : Env0 K m st1.data := (env0_body hpre hA.bd).lo hpre hf1 (lim_lo hpre (by decide)) hk1 hm1.df
  have himg1 := img_lo hpre (img_body hpre hA.bd) hf1 (lim_lo hpre (by decide))
  -- `y`: the weights' block; `x`: the table's.
  obtain ⟨hyM, hyN, ey, hyW, hyB⟩ := el_part hpre hA.hp (v := fa m 80) (by simp [hs5, hs3]) (o := 0)
    (n := 16 * 2 ^ (vars m - 10)) (by omega) (by omega)
  rw [BitVec.add_zero] at hyM hyN ey hyB
  have hv80 := hA.hp.vec (fa m 80) (by simp [hs5, hs3])
  have hc80 : capAt st.data.dmem (fa m 80) ≠ 0 := by have := hv80.le; omega
  have hle80 : 2 ^ (vars m - 10) ≤ capAt st.data.dmem (fa m 80) := by have := hv80.le; omega
  have eb80 : blkR st.data.dmem (fa m 80) 16 = (ptrAt st.data.dmem (fa m 80), capAt st.data.dmem (fa m 80) * 16) := by
    unfold blkR blkAt; rw [ite_eq_right hc80]
  have hvE := hA.ev
  have hcE : capAt st.data.dmem (fa m 256) ≠ 0 := by have := hvE.le; have := hA.el; omega
  have hleE : 2 ^ (vars m - 10) ≤ capAt st.data.dmem (fa m 256) := by have := hvE.le; have := hA.el; omega
  obtain ⟨-, -, hME, hNE, -, -⟩ := hvE.own hcE
  have ebE : blkR st.data.dmem (fa m 256) 16 = (ptrAt st.data.dmem (fa m 256), capAt st.data.dmem (fa m 256) * 16) := by
    unfold blkR blkAt; rw [ite_eq_right hcE]
  have hNE' := hNE
  unfold NoWrap at hNE'
  have aEW := ex_fix hA.hp (x := blkR st.data.dmem (fa m 256) 16) (List.mem_cons_self ..)
    (r := (W K m, stack + K + 8)) (by simp [fixL])
  have aEA := ex_fix hA.hp (x := blkR st.data.dmem (fa m 256) 16) (List.mem_cons_self ..)
    (r := (rspOf m + 8#64, 16)) (by simp [fixL])
  have aEy := hs_ex hA.hp (v := fa m 80) (by simp [hs5, hs3]) (x := blkR st.data.dmem (fa m 256) 16)
    (List.mem_cons_self ..)
  have hnE := hA.hp.new _ (List.mem_append_right _ (List.mem_cons_self ..))
  rw [ebE] at aEW aEA aEy hnE
  rw [eb80] at aEy
  have aEW' := aEW (by dsimp only; omega) (by show stack + K + 8 ≠ 0; omega)
  have aEA' := aEA (by dsimp only; omega) (by simp)
  have aEy' := aEy (by dsimp only; omega) (by dsimp only; omega)
  dsimp only at aEW' aEA' aEy'
  unfold Apart at aEW' aEA' aEy'
  refine call_leaf hpc1 hc.ax (ax_pre2 hpre hE1 hsp1 hN0 (by omega) hsi1 h91 (by rw [hdi1]; exact hyM.of_kept hk1)
    (by rw [hdi1]; exact hyN) (by rw [hr81]; exact fun j hj => hk1 _ (hME j (by omega)))
    (by rw [hr81]; unfold NoWrap; omega)
    (by rw [hdi1, hr81]; unfold Apart; omega) (by rw [hdi1]; omega) (by rw [hr81]; omega)
    (by rw [hdi1]; exact hyB) (fun j hj => by
      rw [hr81]
      by_cases hsb : InRange (sBlk m).1 (sBlk m).2 (ptrAt st.data.dmem (fa m 256) + BitVec.ofNat 64 j)
      · exact .inl ⟨sBlk m, List.mem_singleton_self _, hsb⟩
      · exact .inr (hnE j (by dsimp only; omega) hsb))) fun st2 hpc2 hsp2 hq => .done _ ?_
  exact ax_post2 hpre hA hf1 hk1 hm1.df hsp1 hdi1 hr81 hsi1 (reg_of hm1 cx0) (reg_of hm1 dx0) hbx1
    (reg_all hm1 k0 (by simp)) (reg_all hm1 k0 (by simp)) (reg_all hm1 k0 (by simp)) himg1 hpc2 hsp2 hq

end

end

end X86.Pilot.ADWt
