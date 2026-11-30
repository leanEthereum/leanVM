module

public import X86.Pilot.LayoutOfTurnS245c

/-!
# `cpu::layout::layout_of`: the first `table_blocks`, the call

From past the last count column (262, `C262`) to the first `table_blocks(push, t, tau, rows, row)` (`stepT262`, to
`TB1`): the count columns' `Vec<Vec<Coord>>` header at frame 144 (`cntCs`), `&flushes` (frame 32) as the stack
argument, the arguments from the frame and `rows`.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfTurnWalks (nCc ccE ccS tbL T262 ok262 t262_ok famW tc3)
open X86.Code.F.Layout_layout_of (code jumps)

@[expose] public section

/-- The count columns' coordinates. -/
def cntCs (t : Nat) : List (List Coord) := (List.range (nCc t)).map fun c => [colC t c]

theorem cntCs_len (t : Nat) : (cntCs t).length = nCc t := by simp [cntCs]

variable [XHost] [AllocModel]

/-- **At the first `table_blocks`** (back at 280): the three `Vec<Vec<Coord>>`s (push 32, pulled 80, count 144), the
arguments `out = F + 272`, `t`, `tau`, `rows[t]`, the row; `&flushes` the stack argument. -/
structure TB1 (k : Nat) (m : MachineData) (t : Nat) (d0 : DataMem) (p : BitVec 64) (st : MachineState) : Prop where
  ok : ∃ env, Stop.Ok env k st (.call tbL 280)
  fs : FSC m t d0 (hs3 m) st
  rsp : rspOf st.data = F m - 8#64
  cb : CB d0 st.data.dmem p (nCc t)
  ap : CBap m st.data.dmem p (nCc t)
  w504 : word st.data.dmem (F m + 504#64) = BitVec.ofNat 64 (nCc t)
  w512 : word st.data.dmem (F m + 512#64) = p
  cnt : VVAt m d0 st.data.dmem (hs3 m) (F m + 144#64) (cntCs t)
  w144 : word st.data.dmem (F m + 144#64) = BitVec.ofNat 64 (nCc t)
  w152 : word st.data.dmem (F m + 152#64) = p
  w0 : word st.data.dmem (F m) = F m + 32#64
  rdi : reg st.data .rdi = F m + 272#64
  rsi : reg st.data .rsi = BitVec.ofNat 64 t
  rdx : reg st.data .rdx = BitVec.ofNat 64 (tauOf m t)
  rcx : reg st.data .rcx = rowW m t
  r8 : reg st.data .r8 = rowP m st.data.dmem
  r9 : reg st.data .r9 = BitVec.ofNat 64 (widths.getD t 0)
  rbp : reg st.data .rbp = BitVec.ofNat 64 t
  r12 : reg st.data .r12 = BitVec.ofNat 64 (tauOf m t)
  rbx : reg st.data .rbx = rowW m t
  r14 : reg st.data .r14 = rowP m st.data.dmem
  r15 : reg st.data .r15 = BitVec.ofNat 64 (widths.getD t 0)

/-- `rows`' words as at the entry. -/
theorem rows_w {m : MachineData} (hpre : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (Wr m)) {t : Nat}
    (ht : t < 6) : word d (rowsP m + BitVec.ofNat 64 (8 * t)) = rowW m t := by
  unfold rowW
  refine hf.word fun i hi => ?_
  rw [off2]
  intro hx
  rcases hx with hx | hx | hx | hx
  · exact not_inRange_of_apart hpre.rO hpre.rNw hpre.oNw (by omega) hx
  · exact not_inRange_of_apart (hpre.rW.mono (Nat.le_refl _) (by omega)) hpre.rNw (hpre.wNw.mono (by omega))
      (by omega) hx
  · exact not_inRange_of_apart hpre.rG hpre.rNw AllocModel.base_nw (by omega) hx
  · have := hpre.rMap (8 * t + i) (by omega); rw [hx] at this; exact absurd this (by decide)

/-- **The first `table_blocks`**, the call. -/
theorem stepT262 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t : Nat} {d0 : DataMem}
    {p : BitVec 64} (st : MachineState) (h : C262 k m t d0 p st) : Eventually stepX (TB1 k m t d0 p) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have ht6 := h.fs.t6
  have hn := nCc_pos ht6
  have hk := h.fs.fx.cf.kept
  have hk0 := h.fs.fx.k0
  obtain ⟨⟨c, S, s⟩, hw, hok⟩ :=
    famW (n := 6) (f := fun t => run code jumps tc3 262 (T262 t)) (P := ok262) t262_ok ht6
  ok_split (show _ from by unfold ok262 at hok; exact hok) with a0c a0s a1bx a1cx a1dx a1r12 a1si a1bp a1di a1sp
    a1r8 a1r9 a1r14 a1r15 a1r13 a1ra a1m16 a1m160 a1m168 a1m176 a1ww a1rg
  change c = [] at a0c
  change s = _ at a0s
  subst a0c a0s
  obtain ⟨hFm, hFn⟩ := frameM hpre hk
  have hfr : SameOutside m.dmem st.data.dmem (Wr m) := (h.fs.fx.bd.fr.trans h.fs.fx.fr).mono fun a ha =>
    ha.elim id fun hx => (miss_Xk hpre h.fs.fx.bd h.fs.fx.k0 a hx).2.2.2
  have hrm : Mapped st.data.dmem (rowsP m) 48 := hpre.rMap.of_kept hk
  have hrn : NoWrap (rowsP m) 48 := hpre.rNw
  have a1 : Apart (rowsP m) 48 (W m) (wN + 8) := hpre.rW
  have hFn' := hFn
  have hrn' := hrn
  unfold Apart at a1
  unfold NoWrap at hFn' hrn'
  let E := Env.ofMachine st.data [(Fb m, 960), (rowsP m, 48)] (fun _ => 0) (Host.addrOf (k + 280)).toBitVec
  have hwf : E.WF := by env_with [⟨hFm, hFn⟩, ⟨hrm, hrn⟩] [a1, g0, g2, g3, g5, hFn', hrn']
  have hrsp : st.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, h.rsp, fb16]
  have hr13 : st.data.regs.get64 .r13 = Fb m + BitVec.ofNat 64 176 := by rw [Fb_add]; exact h.fs.r13
  have hrbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 t := h.rbp
  have hal := fb_al hpre
  have hL : ∀ o, o + 8 ≤ 944 → E.load 0 (o + 16) 8 = word st.data.dmem (F m + BitVec.ofNat 64 o) := fun o ho => by
    rw [load_eq rfl hFm (by omega), Fb_add]
  have hfw := h.fs.fx.fw
  have hm : Match E (T262 t) st.data := by
    match_with using [T262] [hrsp, hr13, hrbp] [hal]
    show E.load 0 144 8 = E.base 1 + BitVec.ofInt 64 0
    rw [hL 128 (by omega), Env.base_eq (b := rowsP m) (n := 48) rfl, hfw (128, rowsP m) (by simp [fws])]
    exact (BitVec.add_zero _).symm
  walk_open hp hw hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  have hfx1 : TFix m t d0 st1 := TFix.walkR hpre h.fs.fx rfl hm1 hwf a1ww (by decide)
    (by simp [wordsAvoid, wsh, ws]) (by simp [wordsAvoid, wsh, fws]; intro x hx; omega) (by decide)
  have f1 := frR hm1 hwf a1ww (r := 0) rfl (by decide)
  have hXb : ∀ a : BitVec 64, (∃ q ∈ [((0 : Nat), (8 : Nat), (24 : Nat)), (0, 160, 184)],
      (Fb m).toNat + q.2.1 ≤ a.toNat ∧ a.toNat < (Fb m).toNat + q.2.2) →
      ((F m).toNat - 8 ≤ a.toNat ∧ a.toNat < (F m).toNat + 8) ∨
        ((F m).toNat + 144 ≤ a.toNat ∧ a.toNat < (F m).toNat + 168) := fun a ⟨q, hq, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp only at h1 h2
    · exact .inl (by omega)
    · exact .inr (by omega)
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold NoWrap at hwn
  have hXm : ∀ o, o + 8 ≤ 944 → 8 ≤ o → (o + 8 ≤ 144 ∨ 168 ≤ o) → ∀ i < 8, ¬(∃ q ∈ [((0 : Nat), (8 : Nat), (24 : Nat)),
      (0, 160, 184)], (Fb m).toNat + q.2.1 ≤ (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat ∧
      (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat < (Fb m).toNat + q.2.2) := fun o ho h8 h1 i hi hx => by
    have := hXb _ hx
    rw [off2, toNat_add_ofNat _ _ (by omega)] at this
    omega
  have hlv : ∀ q, live st1.data.dmem q = live st.data.dmem q := MallocKit.live_eq f1 fun i hi hx => by
    have := hpre.wG
    unfold Apart at this
    have hbw := AllocModel.base_nw
    unfold NoWrap at hbw
    have h2 := hXb _ hx
    rw [toNat_add_ofNat _ _ (by omega)] at h2
    omega
  have hX : XOk m st.data.dmem (fun a => ∃ q ∈ [((0 : Nat), (8 : Nat), (24 : Nat)), (0, 160, 184)],
      (Fb m).toNat + q.2.1 ≤ a.toNat ∧ a.toNat < (Fb m).toNat + q.2.2) := fun a ha => by
    refine .inl (win_some hpre ?_)
    rw [inRange_iff (by omega)]
    rcases hXb a ha with h1 | h1 <;> omega
  have wk : ∀ o, o + 8 ≤ 944 → 8 ≤ o → (o + 8 ≤ 144 ∨ 168 ≤ o) → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
      word st.data.dmem (F m + BitVec.ofNat 64 o) := fun o ho h8 h1 => f1.word (hXm o ho h8 h1)
  have hW : ∀ o, o + 8 ≤ 944 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
      (loadSym S.mem 0 (o + 16) 8).eval E := fun o ho => by
    rw [← Fb_add]; exact hm1.word hwf (r := 0) (sz := 960) (by rw [a1rg]; rfl) rfl (by omega)
  have hh : ∀ v ∈ hs3 m, capAt st1.data.dmem v = capAt st.data.dmem v ∧
      ptrAt st1.data.dmem v = ptrAt st.data.dmem v := by
    intro v hv
    simp only [hs3, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;>
      exact ⟨by unfold capAt; rw [wk _ (by omega) (by omega) (by omega)],
        by unfold PushKit.ptrAt; rw [off2, wk _ (by omega) (by omega) (by omega)]⟩
  have hfs : FSC m t d0 (hs3 m) st1 := h.fs.keepX f1 hX hh
    (fun o ho => hXm o (by simp [fcW] at ho; omega) (by simp [fcW] at ho; omega) (by simp [fcW] at ho; omega))
    (fun q _ => hlv q) (hm1.kept hwf) hfx1 (((reg_of hm1 a1r13).trans (eval_ptr rfl 176)).trans (Fb_add m 160))
  have hrc : rowC m st1.data.dmem = rowC m st.data.dmem := by
    unfold rowC; rw [wk 344 (by omega) (by omega) (by omega)]
  have hrp : rowP m st1.data.dmem = rowP m st.data.dmem := wk 352 (by omega) (by omega) (by omega)
  have hcb : CB d0 st1.data.dmem p (nCc t) :=
    ⟨h.cb.ne, h.cb.nw, h.cb.f0, h.cb.map.of_kept (hm1.kept hwf), h.cb.rg, (hlv p).trans h.cb.lv⟩
  have hel : ∀ c < nCc t, VCAt m d0 st1.data.dmem (hs3 m) (p + BitVec.ofNat 64 (24 * c)) [colC t c] := fun c hc => by
    refine (h.el c hc).keep f1 hX hk0 hrp hrc hh fun i hi => ?_
    rw [off2]
    exact hX.missB hk0 h.cb.f0 h.cb.nw h.cb.rg h.cb.map _ (by omega)
  have w144 : word st1.data.dmem (F m + 144#64) = BitVec.ofNat 64 (nCc t) := by
    rw [hW 144 (by omega), a1m160]; exact (hL 504 (by omega)).trans h.w504
  have w152 : word st1.data.dmem (F m + 152#64) = p := by
    rw [hW 152 (by omega), a1m168]; exact (hL 512 (by omega)).trans h.w512
  have w160 : word st1.data.dmem (F m + 160#64) = BitVec.ofNat 64 (nCc t) := by
    rw [hW 160 (by omega), a1m176]; exact h.r15
  have hn64 : nCc t < 2 ^ 64 := by omega
  have hcnt : VVAt m d0 st1.data.dmem (hs3 m) (F m + 144#64) (cntCs t) := by
    have hc : capAt st1.data.dmem (F m + 144#64) = nCc t := by unfold capAt; rw [w144]; exact lt64 hn64
    have hq : ptrAt st1.data.dmem (F m + 144#64) = p := by unfold PushKit.ptrAt; rw [off2]; exact w152
    refine ⟨by unfold lenAt; rw [off2, w160, cntCs_len]; exact lt64 hn64, by rw [hc, cntCs_len]; exact Nat.le_refl _,
      by rw [hc]; omega, fun z => absurd z (by omega), fun _ => ?_, fun i hi => ?_⟩
    · rw [hc, hq, Nat.mul_comm]
      exact ⟨hcb.ne, hcb.lv, hcb.map, hcb.nw, hcb.rg, hcb.f0⟩
    · rw [hq]
      rw [cntCs_len] at hi
      have : (cntCs t)[i]'(by rw [cntCs_len]; exact hi) = [colC t i] := by simp [cntCs]
      rw [this]
      exact hel i hi
  have hr14 : reg st1.data .r14 = rowP m st.data.dmem := by
    refine (reg_of hm1 a1r14).trans ?_
    exact hL 352 (by omega)
  have hr15 : reg st1.data .r15 = BitVec.ofNat 64 (widths.getD t 0) := by
    refine (reg_of hm1 a1r15).trans ?_
    exact (hL 360 (by omega)).trans h.fs.row.len
  have hr12 : reg st1.data .r12 = BitVec.ofNat 64 (tauOf m t) := by
    refine (reg_of hm1 a1r12).trans ?_
    show E.load 0 (472 + 8 * t) 8 = _
    rw [show 472 + 8 * t = (456 + 8 * t) + 16 by omega]
    refine (hL _ (by omega)).trans ?_
    exact hfw (456 + 8 * t, BitVec.ofNat 64 (tauOf m t)) (by
      simp only [fws, List.mem_append, List.mem_map, List.mem_range]; exact .inr ⟨t, ht6, rfl⟩)
  have hrbx : reg st1.data .rbx = rowW m t := by
    refine (reg_of hm1 a1bx).trans ?_
    show E.load 1 (8 * t) 8 = _
    rw [load_eq rfl hrm (by omega)]
    exact rows_w hpre hfr ht6
  refine .done _ ⟨⟨E, hpc1⟩, hfs, ((reg_of hm1 a1sp).trans (eval_ptr rfl 8)).trans (fb8 hpre), hcb,
    ⟨fun v hv => ?_, by rw [hrc, hrp]; exact h.ap.2⟩,
    (wk 504 (by omega) (by omega) (by omega)).trans h.w504, (wk 512 (by omega) (by omega) (by omega)).trans h.w512,
    hcnt, w144, w152, ?_, ((reg_of hm1 a1di).trans (eval_ptr rfl 288)).trans (Fb_add m 272), reg_of hm1 a1si, ?_, ?_,
    by rw [hrp]; exact (reg_of hm1 a1r8).trans (hL 352 (by omega)), ?_, reg_of hm1 a1bp, hr12, hrbx,
    by rw [hrp]; exact hr14, hr15⟩
  · have e := hh v (by
      simp only [hs1, List.mem_cons, List.not_mem_nil, or_false] at hv
      simp only [hs3, List.mem_cons, List.not_mem_nil, or_false]
      rcases hv with h1 | h1 <;> simp [h1])
    rw [e.1, e.2]
    exact h.ap.1 v hv
  · have := hW 0 (by omega)
    rw [BitVec.add_zero] at this
    rw [this, a1m16]
    exact (eval_ptr rfl 48).trans (Fb_add m 32)
  · exact (reg_of hm1 a1dx).trans (by rw [← hr12]; exact (reg_of hm1 a1r12).symm)
  · exact (reg_of hm1 a1cx).trans (by rw [← hrbx]; exact (reg_of hm1 a1bx).symm)
  · exact (reg_of hm1 a1r9).trans (by rw [← hr15]; exact (reg_of hm1 a1r15).symm)

end

end X86.Pilot.LayoutOf
