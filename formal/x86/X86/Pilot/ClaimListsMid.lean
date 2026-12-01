module

public import X86.Pilot.ClaimListsCall1

/-!
# `statement::claim_lists`'s second phase

From `Mid` (`wM`): `out`'s first vector, the second size check, then for `n2 = 0` the return (`midRet`), else
`__rust_alloc(64 n2, 1)`; from its return (`AtC`, `wC`), the second loop's head (`fromAtC`).
-/

namespace X86.Pilot.ClaimLists

open X86.Sym X86.Code.F.Statement_claim_lists_04e726e0 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
  X86.Pilot.ClaimListsOk X86.Cfg

@[expose] public section

/-- The second size check passes for `64 n < 2 ^ 63`, its bound `2 ^ 58 - 1` in RCX. -/
theorem chk2_ok [Labels] {E : Env} (L C A : Sym) (hx : 64 * (L.eval E).toNat < 2 ^ 63)
    (hc : C.eval E = 288230376151711743#64) :
    (SBool.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 C (.ite (.msb .W64 (.bin .and .W64 (.bin .shl .W64 L (.lit 6))
      (.bin .shl .W64 L (.lit 6)))) (.lit 1) (.lit 0))) (.bin .merge .W8 A (.ite (.and (.not (.cmp .ult .W64 L C))
      (.not (.cmp .eq .W64 L C))) (.lit 1) (.lit 0)))) (.lit 0)).eval E = true := by
  have hs : (BinOp.apply .shl .W64 (L.eval E) (BitVec.ofNat 64 6)).toNat = 64 * (L.eval E).toNat := by
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 6) = 6 from rfl,
      BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  have hu : (low .W64 (BinOp.apply .and .W64 (BinOp.apply .shl .W64 (L.eval E) (BitVec.ofNat 64 6))
      (BinOp.apply .shl .W64 (L.eval E) (BitVec.ofNat 64 6)))).msb = false := by
    rw [low_W64, andZ, BitVec.msb_eq_decide, hs]
    simp only [decide_eq_false_iff_not, Nat.not_le]
    omega
  have hv : (!CmpOp.apply .ult .W64 (L.eval E) (C.eval E) && !CmpOp.apply .eq .W64 (L.eval E) (C.eval E)) = false := by
    rw [hc, ultN]
    simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq]
    left
    rw [show (288230376151711743#64).toNat = 288230376151711743 from rfl]
    omega
  simp only [SBool.eval, Sym.eval]
  refine (AllocZeroed.orflags _ _ _ _).trans ?_
  rw [hu, hv]
  rfl

/-- A vector through writes that miss its block. -/
theorem Ph.keep [AllocModel] {m : MachineData} {d d' : DataMem} {p s : BitVec 64} {n : Nat} (h : Ph m d p s n)
    {Y : BitVec 64 → Prop} (hf : SameOutside d d' Y) (hY : ∀ q, InRange p (64 * n) q → ¬Y q) (hk : Kept d d') :
    Ph m d' p s n := by
  refine ⟨h.1, fun hn => ?_⟩
  obtain ⟨h0, hF, hc⟩ := h.2 hn
  refine ⟨h0, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk, hF.2.2.2⟩, fun t ht j hj => ?_⟩
  have nw := hF.1
  unfold NoWrap at nw
  rw [hf.word fun b hb hx => hY _ ?_ hx]
  · exact hc t ht j hj
  · rw [inRange_iff hF.1, toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
      toNat_add_ofNat _ _ (by omega)]
    omega

section
variable [AllocModel] [XHostV]

omit [XHostV] in
/-- A nonempty vector's block: apart from `out`, the header, the stack and the registry. -/
theorem blk_apart {m : MachineData} (hpre : Pre m) {d : DataMem} {p : BitVec 64} {n : Nat}
    (hF : Fresh m.dmem d p (64 * n)) (hn : n ≠ 0) :
    Apart p (64 * n) (outOf m) 48 ∧ Apart p (64 * n) (cl m) 48 ∧ Apart p (64 * n) (WR 176 m) (stack + 216) ∧
      Apart p (64 * n) base size :=
  ⟨AllocZeroed.fresh_apart hF (by omega) hpre.oMap (by decide) hpre.oNw,
    AllocZeroed.fresh_apart hF (by omega) hpre.cMap (by decide) hpre.cNw,
    AllocZeroed.fresh_apart hF (by omega) hpre.stk.wMap (by omega) hpre.stk.wNw, hF.2.2.2⟩

omit [XHostV] in
/-- A header word through the first phase: the caller's. -/
theorem hdr_keep {m : MachineData} (hpre : Pre m) {d : DataMem} {p : BitVec 64}
    (hph : Ph m d p (src1 m) (n1 m)) (hf : SameOutside m.dmem d (F1 m p)) {o : Nat} (ho : o + 8 ≤ 48) :
    word d (cl m + BitVec.ofNat 64 o) = word m.dmem (cl m + BitVec.ofNat 64 o) := by
  refine hf.word fun b hb hx => ?_
  have g := hpre.geo
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have cW := hpre.cW
  have cG := hpre.cG
  have cnw := hpre.cNw
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at cW cG
  unfold NoWrap at cnw b0
  have ha : (cl m + BitVec.ofNat 64 o + BitVec.ofNat 64 b).toNat = (cl m).toNat + o + b := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  rcases hx with hx | hx | hx
  · have hn : n1 m ≠ 0 := by intro h; rw [h] at hx; unfold InRange at hx; omega
    obtain ⟨-, hF, -⟩ := hph.2 hn
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    exact RustAlloc.not_fresh hF (hpre.cMap _ (by omega)) hx
  · rw [inRange_iff base_nw, ha] at hx; omega
  · rw [inRange_iff (hpre.stk.wNw.mono (by omega)), ha] at hx; omega

/-- `wM`'s environment. -/
abbrev EM (k : Nat) (m d : MachineData) : Env :=
  Env.ofMachine d [(G m, 192), (outOf m, 48), (cl m, 48)] (fun _ => 0) (Host.addrOf (k + 86)).toBitVec

/-- A walk's writes in the frame from 8 and `out`: in `Wr`'s stack and `out`. -/
def YM (m : MachineData) (q : BitVec 64) : Prop :=
  ((G m).toNat + 8 ≤ q.toNat ∧ q.toNat < (G m).toNat + 48) ∨
    ((outOf m).toNat ≤ q.toNat ∧ q.toNat < (outOf m).toNat + 48)

theorem frM {k : Nat} {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) {S : SState}
    {d' : MachineData} (hm : Match (EM k m d) S d') {lim : List (Nat × Nat × Nat)} (hww : writesWithin S lim = true)
    (hl : ∀ pr ∈ lim, pr = (0, 24, 48) ∨ pr = (0, 8, 48) ∨ pr = (1, 0, 48) ∨ pr = (1, 0, 24)) :
    SameOutside d.dmem d'.dmem (YM m) :=
  (hm.sameOutside_within (E3_wf hpre hk) hww).mono fun q ⟨pr, hpr, b, sz, hb, h1, h2⟩ => by
    rcases hl pr hpr with rfl | rfl | rfl | rfl <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    · exact .inl ⟨by dsimp only at h1; omega, h2⟩
    · exact .inl ⟨h1, h2⟩
    · exact .inr ⟨h1, h2⟩
    · exact .inr ⟨h1, by dsimp only at h2; omega⟩

omit [XHostV] in
/-- `YM` misses a nonempty block, the registry and the caller's words; it lies in `Wr`. -/
theorem YM_facts {m : MachineData} (hpre : Pre m) :
    (∀ q, YM m q → ¬InRange base size q) ∧ (∀ p1 p2 q, YM m q → Wr m p1 p2 q) ∧
      (∀ pr ∈ ws m, ∀ j < 8, ¬YM m (G m + BitVec.ofNat 64 pr.1 + BitVec.ofNat 64 j)) ∧
      (∀ d p n, Fresh m.dmem d p (64 * n) → ∀ q, InRange p (64 * n) q → ¬YM m q) := by
  have g := hpre.geo
  have gg := g.g
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have oW := hpre.oW
  have oG := hpre.oG
  have onw := hpre.oNw
  have kG := hpre.stk.wG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at oW oG kG
  unfold NoWrap at onw b0
  refine ⟨fun q hq hx => ?_, fun p1 p2 q hq => ?_, fun pr hpr j hj hx => ?_, fun d p n hF q hq hx => ?_⟩
  · rw [inRange_iff base_nw] at hx
    unfold YM at hq
    omega
  · rcases hq with hq | hq
    · exact wr_stk hpre p1 p2 (by omega) (by omega)
    · exact .inl ((inRange_iff hpre.oNw).mpr hq)
  · have ho : 152 ≤ pr.1 ∧ pr.1 ≤ 184 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl | rfl | rfl | rfl <;> simp
    unfold YM at hx
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hx
    omega
  · have hn : n ≠ 0 := by intro h; rw [h] at hq; unfold InRange at hq; omega
    obtain ⟨a1, -, a3, -⟩ := blk_apart hpre hF hn
    have nw := hF.1
    unfold NoWrap at nw
    unfold Apart at a1 a3
    unfold YM at hx
    rw [inRange_iff hF.1] at hq
    omega

/-- **`n2 = 0`**: `out`'s vectors and the return. -/
theorem midRet {k : Nat} {m : MachineData} (hpre : Pre m) {p : BitVec 64} {st st' : MachineState}
    (hM : Mid k m p st) (hn : n2 m = 0) (hm' : Match (EM k m st.data) wM.S0 st'.data)
    (hpc' : st'.pc = Int64.ofBitVec ((Sym.load 0 184 8).eval (EM k m st.data))) : Ret m st' := by
  have hk := hM.cf.kept
  have hwf := E3_wf hpre hk (ret := (Host.addrOf (k + 86)).toBitVec)
  ok_split wM_ok with hsp hpop h0 h8 h16 h24 h32 h40 hww hrg a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  have g := hpre.geo
  have gg := g.g
  have glo := g.lo
  have gtop := g.top
  have gw := g.w
  have hm0 := (stk hpre hk (b := G m) (n := 192) (by omega) (by omega)).1
  have hf := frM hpre hk hm' hww (by decide)
  have hk' := hm'.kept hwf
  obtain ⟨yG, yW, -, yB⟩ := YM_facts hpre
  have hlv : ∀ q, live st'.data.dmem q = live st.data.dmem q := live_eq hf fun j hj hx => yG _ hx
    ((inRange_iff base_nw).mpr (by
      have b0 := base_nw (self := ‹AllocModel›)
      unfold NoWrap at b0
      rw [toNat_add_ofNat _ _ (by omega)]; omega))
  have hWo : ∀ o, o + 8 ≤ 48 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
      (loadSym wM.S0.mem 1 o 8).eval (EM k m st.data) := fun o ho =>
    hm'.word hwf (r := 1) (sz := 48) (by rw [hrg]; rfl) rfl ho
  have hL : ∀ o, o + 8 ≤ 192 → (Sym.load 0 o 8).eval (EM k m st.data) =
      word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho => load_eq (r := 0) rfl hm0 ho
  have hl2 : l2 m = 0 := BitVec.eq_of_toNat_eq hn
  have hb1 : blk1 m st'.data = p := by unfold blk1; rw [hWo 8 (by decide), h8, hL 32 (by decide), hM.l32]
  have hb2 : blk2 m st'.data = 1 := by unfold blk2; rw [hWo 32 (by decide), h32]; rfl
  have e0 := hWo 0 (by decide)
  rw [BitVec.add_zero] at e0
  refine ⟨exit_ret (r := 0) rfl hm0 (o := 184) (by decide) (hM.cf.word_at (by simp [ws])) hpc',
    exit_rsp hm' rfl hsp (k := 192) ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, gg, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  unfold Post
  rw [hb1, hb2]
  refine ⟨by rw [e0, h0, hL 24 (by decide), hM.l24], by rw [hWo 16 (by decide), h16]; exact hM.r15,
    by rw [hWo 24 (by decide), h24, hl2]; rfl, by rw [hWo 40 (by decide), h40, hl2]; rfl,
    hM.ph.keep hf (fun q hq => ?_) hk', ⟨fun _ => rfl, fun h => absurd hn h⟩,
    fun _ h => absurd hn h, ⟨fun h => (hlv _).trans (hM.live1 h), fun h => absurd hn h,
      fun q h1 _ => (hlv q).trans (hM.live q h1)⟩, (hM.frame.trans hf).mono fun q hq => ?_,
    exit_saved hm' rfl hm0 hpop (fun q hq => ?_) (fun q hq hq' => ?_), hk.trans hk', hm'.df.trans hM.cf.df⟩
  · have hn1 : n1 m ≠ 0 := by intro h; rw [h] at hq; unfold InRange at hq; omega
    exact yB _ _ _ (hM.ph.2 hn1).2.1 q hq
  · rcases hq with (hq | hq | hq) | hq
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inr (.inl hq)))
    · exact .inr (.inr (.inr (.inr hq)))
    · exact yW _ _ _ hq
  · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> exact ⟨by decide, hM.cf.word_at (by simp [ws])⟩
  · have := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (by simp [pops]) hq'
    · exact hM.ks _ (by simp [kept2])
    · exact absurd (by simp [pops]) hq'
    · exact hM.ks _ (by simp [kept2])
    · exact absurd (by simp [pops]) hq'
    · exact absurd (by simp [pops]) hq'

end

end

end X86.Pilot.ClaimLists
