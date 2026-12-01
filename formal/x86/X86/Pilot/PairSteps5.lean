module

public import X86.Pilot.PairSteps4

/-!
# `keccak_gkr::table::Summand::pair`: a turn

The turn's walk from the turn loop's head: ten traps refuted (`trapU`, `trap7`, `trapA`, `trapN` against `TV`), and
the `k` loop's first head (`kh_of`, from `turnOk`).
-/

namespace X86.Pilot.PairSteps5

open X86.Sym X86.Code.F.Pair_5591b055 X86.Pilot.PairWalks X86.Pilot.PairModel X86.Pilot.PairInv X86.Pilot.PairSteps
open X86.Pilot.PairSteps2 X86.Pilot.PairSteps4
open X86.Pilot.Along (along)

@[expose] public section

/-! ## The traps -/

theorem trapU [Labels] {E : Env} {X Y : Sym} (h : SBool.eval E (.cmp .ult .W64 X Y) = true)
    (hl : (Y.eval E).toNat ≤ (X.eval E).toNat) : False := by
  have h' : CmpOp.apply .ult .W64 (X.eval E) (Y.eval E) = true := h
  rw [ult_false hl] at h'
  exact absurd h' (by decide)

theorem trap7 [Labels] {E : Env} {X Y : Sym}
    (h : SBool.eval E (.or (.cmp .ult .W64 (.bin .sub .W64 X Y) (.lit 7)) (.cmp .eq .W64 (.bin .sub .W64 X Y) (.lit 7)))
      = true) (hl : (Y.eval E).toNat + 8 ≤ (X.eval E).toNat) : False := by
  have h' : (CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (X.eval E) (Y.eval E)) (BitVec.ofNat 64 7) ||
      CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (X.eval E) (Y.eval E)) (BitVec.ofNat 64 7)) = true := h
  rw [le7_false hl] at h'
  exact absurd h' (by decide)

theorem trapA [Labels] {E : Env} {X : Sym} {n : Nat}
    (h : SBool.eval E (.and (.not (.cmp .ult .W64 X (.lit n))) (.not (.cmp .eq .W64 X (.lit n)))) = true)
    (hl : (X.eval E).toNat < n) (hn : n < 2 ^ 64) : False := by
  have h' : (!CmpOp.apply .ult .W64 (X.eval E) (BitVec.ofNat 64 n) &&
      !CmpOp.apply .eq .W64 (X.eval E) (BitVec.ofNat 64 n)) = true := h
  rw [ult_true (by rw [lt64 hn]; exact hl)] at h'
  simp at h'

theorem trapN [Labels] {E : Env} {X : Sym} {n : Nat} (h : SBool.eval E (.not (.cmp .ult .W64 X (.lit n))) = true)
    (hl : (X.eval E).toNat < n) (hn : n < 2 ^ 64) : False := by
  have h' : (!CmpOp.apply .ult .W64 (X.eval E) (BitVec.ofNat 64 n)) = true := h
  rw [ult_true (by rw [lt64 hn]; exact hl)] at h'
  exact absurd h' (by decide)

section
variable [XHostV]

/-! ## The `k` loop's first head -/

/-- One word's six blocks after the turn's walk. -/
theorem blk {E : Env} (w : Nat) (hw : w < 16) :
    loadSym wM.S10.mem 0 (352 + 8 * w) 8 = .load 1 (8 * w) 8 ∧
    loadSym wM.S10.mem 0 (480 + 8 * w) 8 = .bin .xor .W64 (.load 1 (8 * w) 8) (.load 3 (8 * w) 8) ∧
    loadSym wM.S10.mem 0 (608 + 8 * w) 8 = .load 2 (8 * w) 8 ∧
    loadSym wM.S10.mem 0 (736 + 8 * w) 8 = .bin .xor .W64 (.load 2 (8 * w) 8) (.load 4 (8 * w) 8) ∧
    loadSym wM.S10.mem 0 (1504 + 8 * w) 8 = .load 5 (8 * w) 8 ∧ (loadSym wM.S10.mem 0 (1632 + 8 * w) 8).eval E = 0 := by
  have hok := wM_ok
  unfold turnOk at hok
  ok_split hok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 hb a14 a15
  have h := List.all_eq_true.mp hb w (List.mem_range.mpr hw)
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, isZ_eval E h.2⟩

omit [XHostV] in
theorem xor0 (x y : BitVec 64) : x ^^^ (if (0 : Nat) = 0 then 0 else y) = x := by
  simp

omit [XHostV] in
theorem xor1 (x y : BitVec 64) : x ^^^ (if (1 : Nat) = 0 then 0 else y) = x ^^^ y := by
  simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]

/-- **The turn's blocks**, from the walk's words. -/
theorem blocks_of {kk : Nat} {m : MachineData} (hpre : Pre m) {t : Nat} {st st' : MachineState} (hH : MH kk m t st)
    (hwf : (Env.ofMachine st.data (RM m t) (fun _ => 0) 0).WF)
    (hm' : Match (Env.ofMachine st.data (RM m t) (fun _ => 0) 0) wM.S10 st'.data) : Blocks m t st'.data.dmem := by
  have hl := hH.lt
  have pA := posA_lt hl (e := 7) (by decide)
  have pB := posB_lt hl (e := 7) (by decide)
  have pC := posC_lt hl (e := 7) (by decide)
  have hok := wM_ok
  unfold turnOk at hok
  ok_split hok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 l168 l176 l184 a11 a12 rg
  let E := Env.ofMachine st.data (RM m t) (fun _ => 0) 0
  have hw : ∀ o, o + 8 ≤ 2304 → word st'.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wM.S10.mem 0 o 8).eval E :=
    fun o ho => hm'.word hwf (r := 0) (sz := 2304) (by rw [rg]; rfl) rfl ho
  obtain ⟨hmG, -⟩ := mapG hpre hH.fix.kept
  have hld : ∀ o, o + 8 ≤ 2304 → (Sym.load 0 o 8).eval E = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have L1 : ∀ e < 8, ∀ h < 2, E.load 1 (8 * (2 * e + h)) 8 = elW m.dmem (lowP m) (posB t + e) h := fun e he h hh =>
    ldIn hpre hH.fix hpre.lMap hpre.lNw hpre.lK (by omega) rfl he hh
  have L2 : ∀ e < 8, ∀ h < 2, E.load 2 (8 * (2 * e + h)) 8 = elW m.dmem (lowP m) (posC t + e) h := fun e he h hh =>
    ldIn hpre hH.fix hpre.lMap hpre.lNw hpre.lK (by omega) rfl he hh
  have L3 : ∀ e < 8, ∀ h < 2, E.load 3 (8 * (2 * e + h)) 8 = elW m.dmem (highP m) (posB t + e) h := fun e he h hh =>
    ldIn hpre hH.fix hpre.hMap hpre.hNw hpre.hK (by omega) rfl he hh
  have L4 : ∀ e < 8, ∀ h < 2, E.load 4 (8 * (2 * e + h)) 8 = elW m.dmem (highP m) (posC t + e) h := fun e he h hh =>
    ldIn hpre hH.fix hpre.hMap hpre.hNw hpre.hK (by omega) rfl he hh
  have L5 : ∀ e < 8, ∀ h < 2, E.load 5 (8 * (2 * e + h)) 8 = elW m.dmem (cP m) (posA t + e) h := fun e he h hh =>
    ldIn hpre hH.fix hpre.cMap hpre.cNw hpre.cK (by omega) rfl he hh
  have xr : ∀ a b : Sym, (Sym.bin .xor .W64 a b).eval E = a.eval E ^^^ b.eval E := fun a b => by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  refine ⟨fun k hk e he h hh => ?_, fun k hk e he h hh => ?_, fun e he h hh => ?_, fun e he h hh => ?_, ?_, ?_, ?_⟩
  · obtain ⟨b1, b2, -, -, -, -⟩ := blk (E := E) (2 * e + h) (by omega)
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · rw [show 352 + 128 * 0 + 16 * e + 8 * h = 352 + 8 * (2 * e + h) by omega, hw _ (by omega), b1]
      show E.load 1 _ 8 = _
      rw [L1 e he h hh]
      unfold xW
      rw [xor0]
    · rw [show 352 + 128 * 1 + 16 * e + 8 * h = 480 + 8 * (2 * e + h) by omega, hw _ (by omega), b2, xr]
      show E.load 1 _ 8 ^^^ E.load 3 _ 8 = _
      rw [L1 e he h hh, L3 e he h hh]
      unfold xW
      rw [xor1]
  · obtain ⟨-, -, b3, b4, -, -⟩ := blk (E := E) (2 * e + h) (by omega)
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · rw [show 608 + 128 * 0 + 16 * e + 8 * h = 608 + 8 * (2 * e + h) by omega, hw _ (by omega), b3]
      show E.load 2 _ 8 = _
      rw [L2 e he h hh]
      unfold yW
      rw [xor0]
    · rw [show 608 + 128 * 1 + 16 * e + 8 * h = 736 + 8 * (2 * e + h) by omega, hw _ (by omega), b4, xr]
      show E.load 2 _ 8 ^^^ E.load 4 _ 8 = _
      rw [L2 e he h hh, L4 e he h hh]
      unfold yW
      rw [xor1]
  · obtain ⟨-, -, -, -, b5, -⟩ := blk (E := E) (2 * e + h) (by omega)
    rw [show 1504 + 16 * e + 8 * h = 1504 + 8 * (2 * e + h) by omega, hw _ (by omega), b5]
    exact L5 e he h hh
  · obtain ⟨-, -, -, -, -, b6⟩ := blk (E := E) (2 * e + h) (by omega)
    rw [show 1632 + 16 * e + 8 * h = 1632 + 8 * (2 * e + h) by omega, hw _ (by omega), b6]
  · have hT := tv hpre hH 0
    rw [hw 184 (by decide), l184]
    show BinOp.apply .add .W64 ((Sym.load 0 96 8).eval E) (BinOp.apply .shl .W64
      ((Sym.bin .add .W64 (.reg .r10) (.load 0 160 8)).eval E) (BitVec.ofNat 64 4)) = _
    rw [hld 96 (by decide), hH.fix.aW, hT.a, shl4, lt64 (by omega)]
    simp only [BinOp.apply, low_W64, ext_W64]
  · rw [hw 168 (by decide), l168]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (st.data.regs.get64 .r10) = _
    rw [hH.r10, addN, Nat.add_comm]
  · rw [hw 176 (by decide), l176]
    show BinOp.apply .sub .W64 (st.data.regs.get64 .r9) (BitVec.ofNat 64 1) = _
    rw [hH.r9, subN _ (by omega) (by omega), show 8 - t % 8 - 1 = 7 - t % 8 by omega]

/-- **The `k` loop's first head**, from the turn's last leaf. -/
theorem kh_of {kk : Nat} {m : MachineData} (hpre : Pre m) {t : Nat} {st st' : MachineState} (hH : MH kk m t st)
    (hwf : (Env.ofMachine st.data (RM m t) (fun _ => 0) 0).WF)
    (hm' : Match (Env.ofMachine st.data (RM m t) (fun _ => 0) 0) wM.S10 st'.data)
    (hpc' : st'.pc = Host.addrOf (kk + 154)) : KH kk m t 0 st' := by
  have hok := wM_ok
  unfold turnOk at hok
  ok_split hok with sp r8 a3 a4 ax dx r12 r13 r14 kr a11 a12 a13 a14 ww rg
  have hf := frR hm' hwf ww (r := 0) (b := G m) (sz := 2304) rfl (by decide)
  have hkr : ∀ q ∈ [Reg64.rbp, .r15, .rbx], st'.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp kr q hq))
  have hacc := accKeep hpre hf (fun p hp => outLim (o := 992) (n := 512) (by decide) hp) hH.acc
  refine ⟨hpc', hH.lt, by decide, fix_walk hpre hH.fix hf (by decide) (hkr .rbp (by simp)) hm'.df (hm'.kept hwf),
    (hm'.regs .rsp _ sp).trans (eval_ptr rfl 64), ?_, (hm'.regs .rdx _ dx).trans (eval_ptr rfl 352),
    (hm'.regs .r12 _ r12).trans (eval_ptr rfl 608), (hm'.regs .r13 _ r13).trans (eval_ptr rfl 992),
    (hm'.regs .r14 _ r14).trans (eval_ptr rfl 1504), (hm'.regs .r8 _ r8).trans (eval_ptr rfl 1632),
    blocks_of hpre hH hwf hm', (keepL hpre hf (o := 88) (by decide) (by decide)).trans hH.lane,
    (keepL hpre hf (o := 160) (by decide) (by decide)).trans hH.wA,
    (keepL hpre hf (o := 152) (by decide) (by decide)).trans hH.wB,
    (keepL hpre hf (o := 144) (by decide) (by decide)).trans hH.wC, fun k' hk' e he c hc q hq => ?_⟩
  · rw [hm'.regs .rax _ ax]
    exact merge1 _
  · simp only [Nat.not_lt_zero, ↓reduceIte]
    exact hacc k' hk' e he c hc q hq

/-- **A turn**: the bounds checks pass, the blocks are built, the `k` loop's first head. -/
theorem turn {kk : Nat} (hp : Placed code kk) {m : MachineData} (hpre : Pre m) (ha : Apt m) {t : Nat}
    (st : MachineState) (hH : MH kk m t st) : Eventually (stepX) (KH kk m t 0) st := by
  have hl := hH.lt
  have hwf := wfM hpre ha hl hH.fix.kept 0
  have hm := matchM hpre hH 0
  have hT := tv hpre hH 0
  have pA := posA_lt hl (e := 7) (by decide)
  have pB := posB_lt hl (e := 7) (by decide)
  have pC := posC_lt hl (e := 7) (by decide)
  have hw := hT.w
  have hh := hT.h
  refine walk_then hp wM hwf (by walk_ret) hH.pc hm ⟨
    fun _ ⟨_, hc, _⟩ => (trapU hc.1 (by rw [hT.a, lt64 (by omega)]; omega)).elim,
    fun _ ⟨_, hc, _⟩ => (trap7 hc.1 (by rw [hT.a, lt64 (by omega)]; omega)).elim,
    fun _ ⟨_, hc, _⟩ => (trapA hc.1 (by rw [hT.b, lt64 (by omega)]; omega) (by decide)).elim,
    fun _ ⟨_, hc, _⟩ => (trapN hc.1 (by rw [hT.b, lt64 (by omega)]; omega) (by decide)).elim,
    fun _ ⟨_, hc, _⟩ => (trapA hc.1 (by rw [hT.c, lt64 (by omega)]; omega) (by decide)).elim,
    fun _ ⟨_, hc, _⟩ => (trapN hc.1 (by rw [hT.c, lt64 (by omega)]; omega) (by decide)).elim,
    fun _ ⟨_, hc, _⟩ => (trapU hc.1 (by rw [hT.b, lt64 (by omega)]; omega)).elim,
    fun _ ⟨_, hc, _⟩ => (trap7 hc.1 (by rw [hT.b, lt64 (by omega)]; omega)).elim,
    fun _ ⟨_, hc, _⟩ => (trapU hc.1 (by rw [hT.c, lt64 (by omega)]; omega)).elim,
    fun _ ⟨_, hc, _⟩ => (trap7 hc.1 (by rw [hT.c, lt64 (by omega)]; omega)).elim,
    fun st' ⟨hm', _, hpc'⟩ => .done _ (kh_of hpre hH hwf hm' hpc'), trivial⟩

end

end

end X86.Pilot.PairSteps5
