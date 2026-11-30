module

public import X86.Pilot.LayoutOfFinKit2
public import X86.Pilot.LayoutOfKappaLoop2
import all X86.Pilot.LayoutOfFinWalks

/-!
# `cpu::layout::layout_of`: a column of `placements_of`' scan

From the scan's head at column `j`: past the last column to 400 (`SX`), a `None` to the next column, a `Some` to its
push (`P392`) directly or through `grow_one` (`stepSC`, the latter given as `GrowOk`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfFinWalks
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

/-- `RawVec<usize>::grow_one`'s label. -/
def goL : Label :=
  "_RNvMs7_NtCsaWpKMZoDXGk_5alloc7raw_vecINtB5_6RawVecRNtNtCskJOmfFTGJj7_8verifier6merkle10MerklePathE8grow_oneBR_"

theorem fsW_off (d : DataMem) (m : MachineData) : ∀ p ∈ fsWk d m, 64 ≤ p.1 ∧ p.1 + 8 ≤ 168 := by
  intro p hp
  simp only [fsWk, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> simp

variable [XHost] [AllocModel]

/-- The scan's environment: the frame and column `j`'s kappa entry. -/
abbrev EC (m : MachineData) (q : BitVec 64) (j : Nat) (st : MachineState) (ret : BitVec 64) : Env :=
  Env.ofMachine st.data [(Fb m, 960), (q + BitVec.ofNat 64 (16 * j), 16)] (fun _ => 0) ret

/-- **The push through `grow_one`**, from its call leaf (proved apart). -/
def GrowOk (k : Nat) : Prop :=
  ∀ m, Pre m → ∀ (d0 : DataMem) (q : BitVec 64) (j : Nat) (kk : BitVec 64) (st st1 : MachineState),
    SC k m d0 q j st → j < nCols → entIs (ksOf m) j kk →
    (EC m q j st (Host.addrOf (k + 389)).toBitVec).WF →
    Match (EC m q j st (Host.addrOf (k + 389)).toBitVec) f375.S3 st1.data →
    Stop.Ok (EC m q j st (Host.addrOf (k + 389)).toBitVec) k st1
      (.call goL 389) →
    (cmt (ksOf m) j).length = capAt st.data.dmem (F m + 144#64) →
    (EC m q j st (Host.addrOf (k + 389)).toBitVec).load 1 8 8 = kk →
    Eventually (stepX) (P392 k m d0 q j kk) st1

/-- **A column of the scan.** -/
theorem stepSC {k : Nat} (hp : Placed code k) (hg : GrowOk k) {m : MachineData} (hpre : Pre m) {d0 : DataMem}
    {q : BitVec 64} {j : Nat} (st : MachineState) (h : SC k m d0 q j st) :
    Eventually (stepX) (fun st' => (j < nCols ∧ SC k m d0 q (j + 1) st') ∨ (∃ kk, P392 k m d0 q j kk st') ∨
      SX k m d0 q st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hsf := h.sf
  have hk := hsf.fx.cf.kept
  have hk0 := hsf.fx.k0
  have hnc : nCols = 158 := rfl
  have hqn := hsf.kb.nw
  unfold NoWrap at hqn
  have hq0 : q ≠ 0 := hsf.kb.ne
  have hq1 : q.toNat ≠ 0 := fun e => hq0 (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
  have hrsp : st.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, hsf.rsp, fb16]
  have hal := fb_al hpre
  have hrcx : st.data.regs.get64 .rcx = q + BitVec.ofNat 64 (16 * j) := h.rcx
  have hr15 : st.data.regs.get64 .r15 = q + BitVec.ofNat 64 (16 * nCols) := hsf.r15
  rcases Nat.lt_or_ge j nCols with hj | hj
  · obtain ⟨hFm, hFn⟩ := frameM hpre hk
    have a2 := fresh_ap hsf.q0 hsf.kb.nw (by decide) (frameM hpre hk0).1 (by decide)
    unfold Apart at a2
    unfold NoWrap at hFn
    have heq : (q + BitVec.ofNat 64 (16 * j)).toNat = q.toNat + 16 * j := toNat_add_ofNat _ _ (by omega)
    have hmq : Mapped st.data.dmem (q + BitVec.ofNat 64 (16 * j)) 16 := hsf.kb.map.shift (by omega)
    have hnq : NoWrap (q + BitVec.ofNat 64 (16 * j)) 16 := by unfold NoWrap; omega
    let E := EC m q j st (Host.addrOf (k + 389)).toBitVec
    have hwf : E.WF := by env_with [⟨hFm, hFn⟩, ⟨hmq, hnq⟩] [heq, a2, hj, hnc, hqn, hFn]
    have hrcx' : st.data.regs.get64 .rcx = q + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 0 := by
      rw [BitVec.add_zero]; exact hrcx
    have hm : Match E S375 st.data := by match_with using [S375] [hrsp, hrcx'] [hal]
    have hjl : j < (ksOf m).length := by rw [ks_len]; exact hj
    have hne : CmpOp.apply .eq .W64 (st.data.regs.get64 .rcx) (st.data.regs.get64 .r15) = false := by
      rw [hrcx, hr15, eqN]
      have h1 : (q + BitVec.ofNat 64 (16 * nCols)).toNat = (q.toNat + 16 * nCols) % 2 ^ 64 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 16 * nCols) (by rw [hnc]; decide)]
      rw [heq, h1]
      simp only [decide_eq_false_iff_not]
      rcases Nat.lt_or_ge (q.toNat + 16 * nCols) (2 ^ 64) with h2 | h2
      · rw [Nat.mod_eq_of_lt h2]; omega
      · rw [show q.toNat + 16 * nCols = (q.toNat + 16 * nCols - 2 ^ 64) + 2 ^ 64 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
        omega
    ok_split f375_ok with a0kp a0sp a0mem a0rg a1kp a1bx a1cx a1sp a1mem a1rg a2kp a2bx a2r14 a2sp a2w40 a2ww a2rg
      a3kp a3di a3bx a3r14 a3sp a3ra a3w32 a3w40 a3ww a3rg
    have hld : ∀ o, o + 8 ≤ 944 → E.load 0 (o + 16) 8 = word st.data.dmem (F m + BitVec.ofNat 64 o) := fun o ho => by
      rw [load_eq (r := 0) rfl hFm (by omega), Fb_add]
    have l176 : E.load 0 160 8 = word st.data.dmem (F m + 144#64) := hld 144 (by omega)
    have hn : (cmt (ksOf m) j).length ≤ capAt st.data.dmem (F m + 144#64) := hsf.cv.le
    have hr13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (cmt (ksOf m) j).length := h.r13
    have hcap64 : capAt st.data.dmem (F m + 144#64) < 2 ^ 64 := (word st.data.dmem _).isLt
    -- The words a leaf keeps: a frame walk below 40 or above 48 (region offsets).
    have keep40 : ∀ (S : SState) (st1 : MachineState), Match E S st1.data →
        writesWithin S [(0, 40, 48)] = true → ∀ o, 48 ≤ o + 16 → o + 8 ≤ 944 →
        word st1.data.dmem (F m + BitVec.ofNat 64 o) = word st.data.dmem (F m + BitVec.ofNat 64 o) :=
      fun S st1 hm1 hww o h1 h2 => (frR hm1 hwf hww (r := 0) rfl (by decide)).word fun i hi hx => by
        obtain ⟨p, hp', a, b⟩ := hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
        subst hp'
        dsimp only at a b
        rw [off2, toNat_add_ofNat _ _ (by omega)] at a b
        omega
    have wr0 : ∀ (S : SState), S.mem = [] → writesWithin S [(0, 40, 48)] = true := fun S hS => by
      rw [writesWithin, hS]; rfl
    rcases ks_cases hsf.ks hjl with ⟨hcm, w0⟩ | ⟨v, hcm, w0, w8, hev⟩
    · have l10 : E.load 1 0 4 = BitVec.ofNat 64 0 := by
        rw [load_eqN (r := 1) rfl hmq (by omega), BitVec.add_zero]
        exact wordN4' (hmq.mono (by omega)) (by omega) w0
      walk_open hp f375 hwf h.pc hm [l10] [] as st1 hm1 hc1 hpc1
      · have hc0 := hc1.of_mem (c := SBool.cmp .eq .W64 (.reg .rcx) (.reg .r15)) (b := true) (by simp)
        have hc : CmpOp.apply .eq .W64 (st.data.regs.get64 .rcx) (st.data.regs.get64 .r15) = true := hc0
        rw [hne] at hc; exact absurd hc (by decide)
      · have hww : writesWithin f375.S1 [] = true := by rw [writesWithin, a1mem]; rfl
        have hf := FSk.walk hpre hsf (R := [(Fb m, 960), (q + BitVec.ofNat 64 (16 * j), 16)]) rfl hm1 hwf hww
          (by decide) (by decide) (avoid_of (ws_off' m) (by omega) rfl) (avoid_of (fws_off' m) (by omega) rfl)
          (avoid_of (fsW_off _ m) (by omega) rfl) (((reg_of hm1 a1sp).trans (eval_ptr rfl 16)).trans (fb16 m))
          (reg_all hm1 a1kp (by simp)) (reg_all hm1 a1kp (by simp)) (reg_all hm1 a1kp (by simp))
        have hw152 := keep40 _ st1 hm1 (wr0 _ a1mem) 152 (by omega) (by omega)
        have hrc : reg st1.data .rcx = q + BitVec.ofNat 64 (16 * (j + 1)) := by
          refine (reg_of hm1 a1cx).trans ?_
          show BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 16) = _
          rw [hrcx]; simp only [BinOp.apply, low_W64, ext_W64]
          rw [off2]; congr 2
        have hrb : reg st1.data .rbx = q + BitVec.ofNat 64 (16 * (j + 1)) := by
          refine (reg_of hm1 a1bx).trans ?_
          show BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 16) = _
          rw [hrcx]; simp only [BinOp.apply, low_W64, ext_W64]
          rw [off2]; congr 2
        refine .done _ (.inl ⟨hj, hpc1, by omega, by rw [hcm]; exact hf, hrc, hrb,
          (reg_all hm1 a1kp (by simp)).trans h.r14, (reg_all hm1 a1kp (by simp)).trans h.rsi,
          by rw [hcm]; exact (reg_all hm1 a1kp (by simp)).trans h.rdx,
          by rw [hcm]; exact (reg_all hm1 a1kp (by simp)).trans h.r13, ?_⟩)
        refine ((reg_all hm1 a1kp (q := .rax) (by simp)).trans h.rax).trans ?_
        unfold PushKit.ptrAt; rw [off2]; exact hw152.symm
      · have hc : ((SBool.cmp .eq .W32 (.load 1 0 4) (.lit 1)).not).eval E = false := hc1.of_mem (by simp)
        rw [tagC l10 (by omega)] at hc; exact absurd hc (by decide)
      · have hc : ((SBool.cmp .eq .W32 (.load 1 0 4) (.lit 1)).not).eval E = false := hc1.of_mem (by simp)
        rw [tagC l10 (by omega)] at hc; exact absurd hc (by decide)
    · have l10 : E.load 1 0 4 = BitVec.ofNat 64 1 := by
        rw [load_eqN (r := 1) rfl hmq (by omega), BitVec.add_zero]
        exact wordN4' (hmq.mono (by omega)) (by omega) w0
      have l18 : E.load 1 8 8 = v := by rw [load_eq (r := 1) rfl hmq (by omega), off2]; exact w8
      walk_open hp f375 hwf h.pc hm [l10] [] as st1 hm1 hc1 hpc1
      · have hc0 := hc1.of_mem (c := SBool.cmp .eq .W64 (.reg .rcx) (.reg .r15)) (b := true) (by simp)
        have hc : CmpOp.apply .eq .W64 (st.data.regs.get64 .rcx) (st.data.regs.get64 .r15) = true := hc0
        rw [hne] at hc; exact absurd hc (by decide)
      · have hc : ((SBool.cmp .eq .W32 (.load 1 0 4) (.lit 1)).not).eval E = true := hc1.of_mem (by simp)
        rw [tagC l10 (by omega)] at hc; exact absurd hc (by decide)
      · have hc : ((SBool.cmp .eq .W64 (.reg .r13) (.load 0 160 8)).not).eval E = true := hc1.of_mem (by simp)
        have hroom : (cmt (ksOf m) j).length < capAt st.data.dmem (F m + 144#64) := by
          have h2 : CmpOp.apply .eq .W64 (st.data.regs.get64 .r13) (E.load 0 160 8) = false := by
            have h' : (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .r13) (E.load 0 160 8))) = true := hc
            simpa using h'
          rw [hr13, l176, eqN] at h2
          have h3 := of_decide_eq_false h2
          unfold capAt at hn ⊢
          rw [lt64 (by have := hsf.cv.c63; unfold capAt at this; omega)] at h3
          omega
        have hf := FSk.walk hpre hsf (R := [(Fb m, 960), (q + BitVec.ofNat 64 (16 * j), 16)]) rfl hm1 hwf a2ww
          (by decide) (by decide) (avoid_of (ws_off' m) (by omega) rfl) (avoid_of (fws_off' m) (by omega) rfl)
          (avoid_of (fsW_off _ m) (by omega) rfl) (((reg_of hm1 a2sp).trans (eval_ptr rfl 16)).trans (fb16 m))
          (reg_all hm1 a2kp (by simp)) (reg_all hm1 a2kp (by simp)) (reg_all hm1 a2kp (by simp))
        have hw152 := keep40 _ st1 hm1 a2ww 152 (by omega) (by omega)
        have hw144 := keep40 _ st1 hm1 a2ww 144 (by omega) (by omega)
        refine .done _ (.inr (.inl ⟨v, hpc1, hj, hev, hf, ?_, ?_, ?_, (reg_of hm1 a2r14).trans l18,
          (reg_all hm1 a2kp (by simp)).trans h.rsi, (reg_all hm1 a2kp (by simp)).trans h.rdx,
          (reg_all hm1 a2kp (by simp)).trans h.r13, ?_⟩))
        · unfold capAt; rw [show F m + 144#64 = F m + BitVec.ofNat 64 144 from rfl, hw144]; exact hroom
        · rw [show F m + 24#64 = F m + BitVec.ofNat 64 24 from rfl, ← Fb_add,
            hm1.word hwf (r := 0) (sz := 960) (by rw [a2rg]; rfl) rfl (by omega), a2w40]
          exact h.r14
        · refine (reg_of hm1 a2bx).trans ?_
          show BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (BitVec.ofNat 64 16) = _
          rw [hrcx]; simp only [BinOp.apply, low_W64, ext_W64]
          rw [off2]; congr 2
        · refine ((reg_all hm1 a2kp (q := .rax) (by simp)).trans h.rax).trans ?_
          unfold PushKit.ptrAt; rw [off2]; exact hw152.symm
      · have hc : ((SBool.cmp .eq .W64 (.reg .r13) (.load 0 160 8)).not).eval E = false := hc1.of_mem (by simp)
        have hfull : (cmt (ksOf m) j).length = capAt st.data.dmem (F m + 144#64) := by
          have h2 : CmpOp.apply .eq .W64 (st.data.regs.get64 .r13) (E.load 0 160 8) = true := by
            have h' : (!(CmpOp.apply .eq .W64 (st.data.regs.get64 .r13) (E.load 0 160 8))) = false := hc
            simpa using h'
          rw [hr13, l176, eqN] at h2
          have h3 := of_decide_eq_true h2
          unfold capAt
          rw [lt64 (by have := hsf.cv.c63; unfold capAt at this; omega)] at h3
          exact h3
        exact (hg m hpre d0 q j v st st1 h hj hev hwf hm1 hpc1 hfull l18).mono fun _ h => .inr (.inl ⟨v, h⟩)
  · -- Past the last column.
    have hjn : j = nCols := by have := h.jle; omega
    subst hjn
    let E := Env.ofMachine st.data [(Fb m, 960)] (fun _ => 0) 0
    have hwf : E.WF := wf0 hpre hk
    have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hal]
    ok_split f375x_ok with a1kp a1sp a1mem a1rg
    walk_open hp f375x hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
    · have hww : writesWithin f375x.S0 [] = true := by rw [writesWithin, a1mem]; rfl
      have hf := FSk.walk hpre hsf (R := [(Fb m, 960)]) rfl hm1 hwf hww (by decide) (by decide)
        (avoid_of (ws_off' m) (by omega) rfl) (avoid_of (fws_off' m) (by omega) rfl)
        (avoid_of (fsW_off _ m) (by omega) rfl) (((reg_of hm1 a1sp).trans (eval_ptr rfl 16)).trans (fb16 m))
        (reg_all hm1 a1kp (by simp)) (reg_all hm1 a1kp (by simp)) (reg_all hm1 a1kp (by simp))
      have hca : cmt (ksOf m) nCols = committed (ksOf m) := by rw [← ks_len m, cmt_all]
      rw [hca] at hf
      refine .done _ (.inr (.inr ⟨hpc1, hf, (reg_all hm1 a1kp (by simp)).trans h.r14, ?_, ?_⟩))
      · rw [← hca]; exact (reg_all hm1 a1kp (by simp)).trans h.rdx
      · rw [← hca]; exact (reg_all hm1 a1kp (by simp)).trans h.r13
    · exfalso
      have hc : CmpOp.apply .eq .W64 (st.data.regs.get64 .rcx) (st.data.regs.get64 .r15) = false := hc1.1
      rw [hrcx, hr15, eqN] at hc
      exact absurd hc (by simp)

end

end X86.Pilot.LayoutOf
