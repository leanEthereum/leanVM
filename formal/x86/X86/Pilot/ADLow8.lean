module

public import X86.Pilot.ADLow7
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s low weights: `axpy` (286 to 302)
-/

namespace X86.Pilot.ADLow

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind
open X86.Pilot.SampleVecModel X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **`axpy` of the power and the table into claim `i`'s block** (286 to 302). -/
theorem step286 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) {n i : Nat}
    {P : BitVec 64 × Nat} {st : MachineState} (hA : A286 k K m n i P st) : Eventually stepX (A302 k K m n i P) st := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hi := hA.lt
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 302)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hm : Match E S286 st.data := by match_with using [S286] [hrsp] []
  ok_split w286_ok with b1 b2 b3 b4 b5 c1 c2 c3 c4 c5 c6 c7 k2 ax2 bx2 cx2 dx2 si2 di2 sp2 r82 r92 rt2 m82 ww2 rg2
  have hld : ∀ o, o + 8 ≤ 1032 → E.load 0 o 8 = word st.data.dmem (R0 m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hR.1 ho
  have hl24 : E.load 0 24 8 = BitVec.ofNat 64 (1024 * nc m) := by
    rw [hld _ (by decide), r0_fa m (o := 16) rfl]
    exact hA.ws _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hl8 : E.load 0 8 8 = BitVec.ofNat 64 (1024 * nc m + 1024 - 1024 * i) := by
    rw [hld _ (by decide), r0_fa m (o := 0) rfl]; exact hA.ws _ (List.mem_cons_self ..)
  have hbp := hA.rbp
  have hncl : 1024 * nc m + 1024 < 18446744073709551616 := by have := hpre.c2; have := hpre.n32; omega
  refine walk_then hp w286 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · have h := c286a E (a := 1024 * i) (b := 1024 * nc m) (by omega) (by omega) hbp hl24 hc1.1
    simp [show 1024 * i < 1024 * nc m by omega] at h
  · have h := c286b E (c := 1024 * nc m + 1024 - 1024 * i) (by omega) (by omega) hl8 hc1.1
    simp [show ¬(1024 * nc m + 1024 - 1024 * i - 1024 < 1023) by omega,
      show ¬(1024 * nc m + 1024 - 1024 * i - 1024 = 1023) by omega] at h
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 16)]) :=
    frR hm1 hwf ww2 (r := 0) rfl (by decide)
  have hlim : ∀ q, InLim m [(0, 0, 16)] q → (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 16 :=
    fun q ⟨p, hp, x, y⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at x y; omega
  have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 sp2).trans (ptr0 rfl)
  have hw1 : ∀ o, o + 8 ≤ 1032 →
      word st1.data.dmem (R0 m + BitVec.ofNat 64 o) = (loadSym w286.S2.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz' := 1032) (by rw [rg2]; rfl) rfl ho
  have hdi1 : reg st1.data .rdi = ptrAt st.data.dmem (fa m 104) + BitVec.ofNat 64 (16384 * i) :=
    (reg_of hm1 di2).trans (by
      show E.load 0 16 8 = _
      rw [hld _ (by decide), r0_fa m (o := 8) rfl]
      exact hA.ws _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hp256 : E.load 0 272 8 = ptrAt st.data.dmem (fa m 256) := by
    rw [hld _ (by decide), r0_fa m (o := 264) rfl, show fa m 264 = fa m 256 + BitVec.ofNat 64 8 from
      (fa_off m 256 8).symm]; rfl
  have hr81 : reg st1.data .r8 = ptrAt st.data.dmem (fa m 256) := (reg_of hm1 r82).trans hp256
  have hbx1 : st1.data.regs.get64 .rbx = ptrAt st.data.dmem (fa m 256) := (reg_of hm1 bx2).trans hp256
  have hr91 : reg st1.data .r9 = BitVec.ofNat 64 1024 := (reg_of hm1 r92).trans (by
    show E.load 0 280 8 = _
    rw [hld _ (by decide), r0_fa m (o := 272) rfl, show fa m 272 = fa m 256 + BitVec.ofNat 64 16 from
      (fa_off m 256 16).symm]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)]
    exact hA.el)
  have hsi1 : reg st1.data .rsi = BitVec.ofNat 64 1024 := (reg_of hm1 si2).trans rfl
  have hcx1 : reg st1.data .rcx = st.data.regs.get64 .r12 := reg_of hm1 cx2
  have hdx1 : reg st1.data .rdx = st.data.regs.get64 .rbx := reg_of hm1 dx2
  have hE1 : Env0 K m st1.data := (env0_body hpre hA.bd).lo hpre hf1 (lim_lo hpre (by decide)) hk1 hm1.df
  have himg1 := img_lo hpre (img_body hpre hA.bd) hf1 (lim_lo hpre (by decide))
  -- The low weights' block of claim `i`.
  have hlen := lw_len hpre hA.lw
  obtain ⟨hM, hN, hB, hWo, h0⟩ := lw_blk hpre hA.hp hA.sm hlen (by omega)
  have hN' := hN
  unfold NoWrap at hN'
  have eY : (ptrAt st.data.dmem (fa m 104) + BitVec.ofNat 64 (16384 * i)).toNat =
      (ptrAt st.data.dmem (fa m 104)).toNat + 16384 * i := toNat_add_ofNat _ _ (by omega)
  have hyM := part_ok hM hN hk1 (b := ptrAt st.data.dmem (fa m 104) + BitVec.ofNat 64 (16384 * i)) (n := 16384)
    (by rw [eY]; omega) (by rw [eY]; omega)
  have hy0 : ∀ j < 16384, m.dmem.get? (ptrAt st.data.dmem (fa m 104) + BitVec.ofNat 64 (16384 * i) +
      BitVec.ofNat 64 j) = none := fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h0 _ (by omega)
  -- The table's block.
  have hvE := hA.ev
  have hleE := hvE.le
  have hlE := hA.el
  have hcE : capAt st.data.dmem (fa m 256) ≠ 0 := by omega
  obtain ⟨-, -, hME, hNE, -, -⟩ := hvE.own hcE
  have ebE : blkR st.data.dmem (fa m 256) 16 = (ptrAt st.data.dmem (fa m 256), capAt st.data.dmem (fa m 256) * 16) := by
    unfold blkR blkAt; rw [ite_eq_right hcE]
  have hNE' := hNE
  unfold NoWrap at hNE'
  have hxM := part_ok hME hNE hk1 (b := ptrAt st.data.dmem (fa m 256)) (n := 16384) (Nat.le_refl _) (by omega)
  have hx0 : ∀ j < 16384, m.dmem.get? (ptrAt st.data.dmem (fa m 256) + BitVec.ofNat 64 j) = none := fun j hj => by
    have := ex_none hpre hA.hp (by simp [hs3]) hA.sm (x := blkR st.data.dmem (fa m 256) 16) (List.mem_cons_self ..)
      (by rw [ebE]; exact hNE) (i := j) (by rw [ebE]; dsimp only; omega)
    rwa [ebE] at this
  have hv104 := hA.hp.vec (fa m 104) (by simp [hs3])
  have hle104 := hv104.le
  have hc104 : capAt st.data.dmem (fa m 104) ≠ 0 := by omega
  have eb104 : blkR st.data.dmem (fa m 104) 16 =
      (ptrAt st.data.dmem (fa m 104), capAt st.data.dmem (fa m 104) * 16) := by
    unfold blkR blkAt; rw [ite_eq_right hc104]
  have hyx := hs_ex hA.hp (v := fa m 104) (by simp [hs3]) (x := blkR st.data.dmem (fa m 256) 16)
    (List.mem_cons_self ..)
  rw [eb104, ebE] at hyx
  have hyx' := hyx (by dsimp only; omega) (by dsimp only; omega)
  dsimp only at hyx'
  unfold Apart at hyx'
  have aEW := ex_fix hA.hp (x := blkR st.data.dmem (fa m 256) 16) (List.mem_cons_self ..)
    (r := (W K m, stack + K + 8)) (by simp [fixL])
  have aEA := ex_fix hA.hp (x := blkR st.data.dmem (fa m 256) 16) (List.mem_cons_self ..)
    (r := (rspOf m + 8#64, 16)) (by simp [fixL])
  rw [ebE] at aEW aEA
  have aEW' := aEW (by dsimp only; omega) (by show stack + K + 8 ≠ 0; omega)
  have aEA' := aEA (by dsimp only; omega) (by simp)
  dsimp only at aEW' aEA'
  unfold Apart at aEW' aEA'
  have hyx2 : Apart (reg st1.data .rdi) 16384 (reg st1.data .r8) 16384 := by
    rw [hdi1, hr81]; unfold Apart; rw [eY]
    omega_only [hyx', hleE, hlE, hlen, hle104, hi]
  have hyW2 : (reg st1.data .rdi).toNat + 16384 ≤ (W K m).toNat ∨ (rspOf m).toNat + 8 ≤ (reg st1.data .rdi).toNat := by
    rw [hdi1, eY]
    omega_only [hWo, hi]
  have hxW2 : (reg st1.data .r8).toNat + 16384 ≤ (W K m).toNat ∨ (rspOf m).toNat + 8 ≤ (reg st1.data .r8).toNat := by
    rw [hr81]
    omega_only [aEW', aEA', hw, h1, h8, hleE, hlE]
  have hp1 : FieldAxpy.Pre st1.data := ax_pre hpre hE1 hsp1 hsi1 hr91 (by rw [hdi1]; exact hyM.1)
    (by rw [hdi1]; exact hyM.2) (by rw [hr81]; exact hxM.1) (by rw [hr81]; exact hxM.2) hyx2 hyW2 hxW2
    (by rw [hdi1]; exact hy0) (by rw [hr81]; exact hx0)
  refine call_leaf hpc1 hc.ax hp1 fun st2 hpc2 hsp2 hq => .done _ (ax_post hpre hA hf1 hk1 hm1.df hsp1 hdi1 hr81
    hsi1 hcx1 hdx1 hbx1 (reg_all hm1 k2 (by simp)) (reg_all hm1 k2 (by simp)) (reg_all hm1 k2 (by simp))
    (reg_all hm1 k2 (by simp)) ?_ himg1 hpc2 hsp2 hq)
  rw [hw1 8 (by decide), m82]
  show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709550592) (E.load 0 8 8) = _
  rw [hl8]
  exact ax_w0 hi
end

end

end X86.Pilot.ADLow
