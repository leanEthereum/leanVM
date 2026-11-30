module

public import X86.Pilot.LayoutOfFinKit
public import X86.Pilot.LayoutOfFinWalks
import all X86.Pilot.LayoutOfFinWalks

/-!
# `cpu::layout::layout_of`: from block 56 to the scan's head

The vector at frame 144 set empty (capacity 0, dangling 8, length 0), the scan's registers (`stepF362`, to `SC 0`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfFinWalks
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

variable [XHost] [AllocModel]

/-- A walk writing frame offsets `[lo, hi)` (region offsets) keeps a block fresh at `d0`. -/
theorem fresh_lim {m : MachineData} (hpre : Pre m) {d0 : DataMem} (hk0 : Kept m.dmem d0) {p : BitVec 64} {n : Nat}
    (hp : ∀ i < n, d0.get? (p + BitVec.ofNat 64 i) = none) {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun q => decide (q.2.2 ≤ 960)) = true) :
    ∀ i < n, ¬∃ x ∈ lim, (Fb m).toNat + x.2.1 ≤ (p + BitVec.ofNat 64 i).toNat ∧
      (p + BitVec.ofNat 64 i).toNat < (Fb m).toNat + x.2.2 := fun i hi =>
  lim_miss hpre hk0 hl (hp i hi)

/-- **From block 56 to the scan's head.** -/
theorem stepF362 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (h : At56' k m st) : Eventually (stepX) (fun st' => ∃ d0, SC k m d0 (reg st.data .rbp) 0 st') st := by
  obtain ⟨h56, d0, hfx, hq0⟩ := h
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hk := h56.cf.kept
  have hk0 := hfx.k0
  let E := Env.ofMachine st.data [(Fb m, 960)] (fun _ => 0) 0
  have hwf : E.WF := wf0 hpre hk
  have hrsp : st.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, h56.rsp, fb16]
  have hal := fb_al hpre
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hal]
  walk_open hp f362 hwf h56.pc hm [] [] as st1 hm1 hc1 hpc1
  ok_split f362_ok with a1kp a1ax a1bx a1cx a1dx a1si a1sp a1r12 a1r13 a1r15 a1w0 a1w1 a1w2 a1ww a1rg
  have f1 := frR hm1 hwf a1ww (r := 0) rfl (by decide)
  have hlv : ∀ x, live st1.data.dmem x = live st.data.dmem x := MallocKit.live_eq f1 fun i hi hx => by
    have hwG := hpre.wG
    have hbw := AllocModel.base_nw
    unfold Apart at hwG
    unfold NoWrap at hbw
    obtain ⟨p, hp', a, b⟩ := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    subst hp'
    dsimp only at a b
    rw [toNat_add_ofNat _ _ (by omega)] at a b
    omega
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := h56.kb
  have hkp := a1kp
  have hbp : reg st1.data .rbp = reg st.data .rbp := reg_all hm1 hkp (by simp)
  have hww : ∀ o, o + 8 ≤ 944 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
      (loadSym f362.S0.mem 0 (o + 16) 8).eval E := fun o ho => by
    rw [← Fb_add]; exact hm1.word hwf (r := 0) (sz := 960) (by rw [a1rg]; rfl) rfl (by omega)
  have w144 : word st1.data.dmem (F m + 144#64) = 0 := (hww 144 (by omega)).trans (by rw [a1w0]; rfl)
  have w152 : word st1.data.dmem (F m + BitVec.ofNat 64 152) = 8#64 := (hww 152 (by omega)).trans (by rw [a1w1]; rfl)
  have w160 : word st1.data.dmem (F m + BitVec.ofNat 64 160) = 0 := (hww 160 (by omega)).trans (by rw [a1w2]; rfl)
  have hcap : capAt st1.data.dmem (F m + 144#64) = 0 := by unfold capAt; rw [w144]; rfl
  have hptr : PushKit.ptrAt st1.data.dmem (F m + 144#64) = 8#64 := by unfold PushKit.ptrAt; rw [off2]; exact w152
  have hlen : lenAt st1.data.dmem (F m + 144#64) = 0 := by unfold lenAt; rw [off2, w160]; rfl
  have hkl : 16 * (ksOf m).length = 16 * nCols := by rw [ks_len]
  have hfr : ∀ i < 16 * nCols, ¬∃ x ∈ [((0 : Nat), (160 : Nat), (184 : Nat))], (Fb m).toNat + x.2.1 ≤
      (reg st.data .rbp + BitVec.ofNat 64 i).toNat ∧ (reg st.data .rbp + BitVec.ofNat 64 i).toNat <
      (Fb m).toNat + x.2.2 := fresh_lim hpre hk0 hq0 (by decide)
  refine .done _ ⟨d0, hpc1, by decide, ⟨((reg_of hm1 a1sp).trans (eval_ptr rfl 16)).trans (fb16 m),
    KFix.walk hpre hfx hm1 hwf a1ww (by decide) (avoid_of (ws_off' m) (by omega) rfl)
      (by simp [wordsAvoid, wsh, fws]; intro x hx; omega), hq0, ?_,
    ⟨q1, q4, hq0, q3.of_kept (hm1.kept hwf), q5, (hlv _).trans q2⟩,
    h56.ks.keep f1 (by rw [hkl]; exact hfr), ?_, by rw [hlen]; rfl,
    ((reg_of hm1 a1r12).trans (eval_ptr rfl 160)).trans (Fb_add m 144), hbp, ?_⟩,
    (reg_of hm1 a1cx).trans (by rw [Nat.mul_zero, BitVec.add_zero]; rfl),
    (reg_of hm1 a1bx).trans (by rw [Nat.mul_zero, BitVec.add_zero]; rfl),
    (reg_all hm1 hkp (by simp)).trans h56.r14, reg_of hm1 a1si, (reg_of hm1 a1dx).trans rfl,
    (reg_of hm1 a1r13).trans rfl, (reg_of hm1 a1ax).trans hptr.symm⟩
  · rw [f1.word fun i hi hx => by
      obtain ⟨p, hp', a, b⟩ := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      subst hp'
      dsimp only at a b
      rw [off2, toNat_add_ofNat _ _ (by omega)] at a b
      omega]
    exact h56.fw (64, BitVec.ofNat 64 nCols) (by simp)
  · rw [hcap, hptr]
    exact ⟨Nat.zero_le _, by decide, fun _ => rfl, fun h => absurd rfl h, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  · refine (reg_of hm1 a1r15).trans ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .rbp) (st.data.regs.get64 .r14) = _
    rw [show st.data.regs.get64 .r14 = _ from h56.r14]
    simp only [BinOp.apply, low_W64, ext_W64]

end

end X86.Pilot.LayoutOf
