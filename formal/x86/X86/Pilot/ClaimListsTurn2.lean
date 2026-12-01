module

public import X86.Pilot.ClaimListsTurn1

/-!
# `statement::claim_lists`'s second copy loop

A turn from `Head2 i` (`wT2`): element `i` copied, then the head of `i + 1` or, after the last, `out`'s second vector
and the return.
-/

namespace X86.Pilot.ClaimLists

open X86.Sym X86.Code.F.Statement_claim_lists_04e726e0 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
  X86.Pilot.ClaimListsOk X86.Cfg

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- A turn's environment: the frame, `out`, the source's element `i`, the block's. -/
abbrev E2 (m : MachineData) (p : BitVec 64) (i : Nat) (d : MachineData) : Env :=
  Env.ofMachine d [(G m, 192), (outOf m, 48), (src2 m + BitVec.ofNat 64 (64 * i), 64),
    (p + BitVec.ofNat 64 (64 * i), 64)] (fun _ => 0) 0

/-- The numbers a turn needs. -/
structure N2 (m : MachineData) (p1 p : BitVec 64) (i : Nat) : Prop where
  geo : Geo m
  lt : i < n2 m
  b2 : 64 * n2 m < 2 ^ 63
  src : Src m (src2 m) (n2 m)
  pnw : p.toNat + 64 * n2 m ≤ 2 ^ 64
  si : (src2 m + BitVec.ofNat 64 (64 * i)).toNat = (src2 m).toNat + 64 * i
  pi : (p + BitVec.ofNat 64 (64 * i)).toNat = p.toNat + 64 * i
  pW : Apart p (64 * n2 m) (WR 176 m) (stack + 216)
  pG : Apart p (64 * n2 m) base size
  po : Apart p (64 * n2 m) (outOf m) 48
  ps : Apart p (64 * n2 m) (src2 m) (64 * n2 m)

theorem Head2.nums {k : Nat} {m : MachineData} (hpre : Pre m) {p1 p : BitVec 64} {i : Nat} {st : MachineState}
    (hH : Head2 k m p1 p i st) : N2 m p1 p i := by
  have hlt := hH.lt
  have hb := hpre.b2
  have hS := hpre.s2 (by omega)
  have hF := hH.fresh
  have hn : 0 < 64 * n2 m := by omega
  have h1 := hF.1
  have h2 := hS.nw
  unfold NoWrap at h1 h2
  exact ⟨hpre.geo, hlt, hb, hS, h1, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega),
    AllocZeroed.fresh_apart hF hn hpre.stk.wMap (by omega) hpre.stk.wNw, hF.2.2.2,
    AllocZeroed.fresh_apart hF hn hpre.oMap (by decide) hpre.oNw, AllocZeroed.fresh_apart hF hn hS.map hn hS.nw⟩

theorem E2_wf {k : Nat} {m : MachineData} (hpre : Pre m) {p1 p : BitVec 64} {i : Nat} {st : MachineState}
    (hH : Head2 k m p1 p i st) : (E2 m p i st.data).WF := by
  obtain ⟨⟨gg, gw, -, glo, gtop, -⟩, hlt, -, hS, pnw, si, pi, pW, -, po, ps⟩ := hH.nums hpre
  have hk := hH.cf.kept
  have sW := hS.sW
  have so := hS.so
  have snw := hS.nw
  have oW := hpre.oW
  have onw := hpre.oNw
  unfold Apart at sW so oW pW po ps
  unfold NoWrap at snw onw
  have m0 := (stk hpre hk (b := G m) (n := 192) (by omega) (by omega)).1
  have m1 := hpre.oMap.of_kept hk
  have m3 := (part_ok hS.map hS.nw hk (b := src2 m + BitVec.ofNat 64 (64 * i)) (n := 64) (by omega)
    (by omega)).1
  have m4 := (part_ok hH.fresh.2.2.1 hH.fresh.1 (Kept.refl _) (b := p + BitVec.ofNat 64 (64 * i)) (n := 64)
    (by omega) (by omega)).1
  env_auto

theorem E2_match {k : Nat} {m : MachineData} (hpre : Pre m) {p1 p : BitVec 64} {i : Nat} {st : MachineState}
    (hH : Head2 k m p1 p i st) : Match (E2 m p i st.data) ST2 st.data := by
  obtain ⟨⟨gg, gw, -, glo, gtop, gal⟩, hlt, -, hS, pnw, si, pi, -, -, -, -⟩ := hH.nums hpre
  have snw := hS.nw
  unfold NoWrap at snw
  match_auto using [ST2] [hH.rsp, hH.rbx, hH.rcx, hH.rdx, hH.r14, hH.rsi, hH.rax]

/-- A turn's writes as numbers: the frame from 40, `out`'s second vector, the block's element `i`. -/
def X2 (m : MachineData) (p : BitVec 64) (i : Nat) (q : BitVec 64) : Prop :=
  ((G m).toNat + 40 ≤ q.toNat ∧ q.toNat < (G m).toNat + 144) ∨
    ((outOf m).toNat + 24 ≤ q.toNat ∧ q.toNat < (outOf m).toNat + 48) ∨
    (p.toNat + 64 * i ≤ q.toNat ∧ q.toNat < p.toNat + 64 * i + 64)

theorem fr2 {k : Nat} {m : MachineData} (hpre : Pre m) {p1 p : BitVec 64} {i : Nat} {st : MachineState}
    (hH : Head2 k m p1 p i st) {S : SState} {d : MachineData} (hm' : Match (E2 m p i st.data) S d)
    {lim : List (Nat × Nat × Nat)} (hww : writesWithin S lim = true)
    (hl : ∀ pr ∈ lim, pr = (0, 48, 144) ∨ pr = (0, 40, 144) ∨ pr = (1, 24, 48) ∨ pr = (3, 0, 64)) :
    SameOutside st.data.dmem d.dmem (X2 m p i) :=
  (hm'.sameOutside_within (E2_wf hpre hH) hww).mono fun q ⟨pr, hpr, b, sz, hb, h1, h2⟩ => by
    have pi := (hH.nums hpre).pi
    rcases hl pr hpr with rfl | rfl | rfl | rfl <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    · exact .inl ⟨by dsimp only at h1; omega, h2⟩
    · exact .inl ⟨h1, h2⟩
    · exact .inr (.inl ⟨h1, h2⟩)
    · dsimp only at h1 h2
      rw [pi] at h1 h2
      exact .inr (.inr ⟨h1, h2⟩)

/-- The first block lies apart from every write of a turn. -/
theorem p1_apart {k : Nat} {m : MachineData} (hpre : Pre m) {p1 p : BitVec 64} {i : Nat} {st : MachineState}
    (hH : Head2 k m p1 p i st) {q : BitVec 64} (hq : InRange p1 (64 * n1 m) q) : ¬X2 m p i q := by
  intro hx
  obtain ⟨⟨gg, gw, -, glo, gtop, -⟩, hlt, -, -, pnw, -, -, -, -, -, -⟩ := hH.nums hpre
  unfold X2 at hx
  have hn1 : n1 m ≠ 0 := by intro h; rw [h] at hq; unfold InRange at hq; omega
  obtain ⟨-, hF1, -⟩ := hH.ph.2 hn1
  have hb := hpre.b1
  have a1 := AllocZeroed.fresh_apart hF1 (by omega) hpre.stk.wMap (by omega) hpre.stk.wNw
  have a2 := AllocZeroed.fresh_apart hF1 (by omega) hpre.oMap (by decide) hpre.oNw
  have a3 := hH.ap hn1
  have n1w := hF1.1
  unfold NoWrap at n1w
  unfold Apart at a1 a2 a3
  rw [inRange_iff hF1.1] at hq
  omega

/-- The first vector through a turn. -/
theorem ph1_keep {k : Nat} {m : MachineData} (hpre : Pre m) {p1 p : BitVec 64} {i : Nat} {st : MachineState}
    (hH : Head2 k m p1 p i st) {d : MachineData} (hf : SameOutside st.data.dmem d.dmem (X2 m p i))
    (hk' : Kept st.data.dmem d.dmem) : Ph m d.dmem p1 (src1 m) (n1 m) := by
  refine ⟨hH.ph.1, fun h => ?_⟩
  obtain ⟨h0, hF1, hc⟩ := hH.ph.2 h
  refine ⟨h0, ⟨hF1.1, hF1.2.1, hF1.2.2.1.of_kept hk', hF1.2.2.2⟩, fun t ht j hj => ?_⟩
  rw [hf.word fun b hb hx => p1_apart hpre hH ?_ hx]
  · exact hc t ht j hj
  · have n1w := hF1.1
    unfold NoWrap at n1w
    have := hpre.b1
    rw [inRange_iff hF1.1, toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
      toNat_add_ofNat _ _ (by omega)]
    omega

/-- The source's words at a turn: the caller's. -/
theorem src2_word {k : Nat} {m : MachineData} (hpre : Pre m) {p1 p : BitVec 64} {i : Nat} {st : MachineState}
    (hH : Head2 k m p1 p i st) {j : Nat} (hj : j < 8) :
    word st.data.dmem (src2 m + BitVec.ofNat 64 (64 * i + 8 * j)) =
      word m.dmem (src2 m + BitVec.ofNat 64 (64 * i + 8 * j)) := by
  obtain ⟨⟨gg, gw, -, glo, gtop, -⟩, hlt, -, hS, pnw, -, -, -, -, -, ps⟩ := hH.nums hpre
  have sW := hS.sW
  have sG := hS.sG
  have so := hS.so
  have snw := hS.nw
  unfold Apart at sW sG so ps
  unfold NoWrap at snw
  refine hH.frame.word fun b hb hx => ?_
  have ha : (src2 m + BitVec.ofNat 64 (64 * i + 8 * j) + BitVec.ofNat 64 b).toNat =
      (src2 m).toNat + 64 * i + 8 * j + b := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    omega
  rcases hx with hx | hx | hx | hx | hx
  · rw [inRange_iff hpre.oNw, ha] at hx; omega
  · have hn1 : n1 m ≠ 0 := by intro h; rw [h] at hx; unfold InRange at hx; omega
    obtain ⟨-, hF1, -⟩ := hH.ph.2 hn1
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    exact RustAlloc.not_fresh hF1 (hS.map (64 * i + 8 * j + b) (by omega)) hx
  · rw [inRange_iff hH.fresh.1, ha] at hx; omega
  · have b0 := base_nw (self := ‹AllocModel›)
    unfold NoWrap at b0
    rw [inRange_iff base_nw, ha] at hx; omega
  · rw [inRange_iff (hpre.stk.wNw.mono (by omega)), ha] at hx; omega

/-- **After a turn's writes**: element `i` copied; the first vector, `out`'s first, the registry and the frame
kept. -/
theorem after2 {k : Nat} {m : MachineData} (hpre : Pre m) {p1 p : BitVec 64} {i : Nat} {st : MachineState}
    (hH : Head2 k m p1 p i st) {S : SState} {d : MachineData} (hm' : Match (E2 m p i st.data) S d)
    (hel : elemOk S 2 3 = true) (hrg : S.regions = [192, 48, 64, 64])
    (hf : SameOutside st.data.dmem d.dmem (X2 m p i)) (hk' : Kept st.data.dmem d.dmem) :
    word d.dmem (outOf m) = l1 m ∧ word d.dmem (outOf m + BitVec.ofNat 64 8) = p1 ∧
      word d.dmem (outOf m + BitVec.ofNat 64 16) = l1 m ∧ Ph m d.dmem p1 (src1 m) (n1 m) ∧
      Fresh m.dmem d.dmem p (64 * n2 m) ∧ LiveOut m d.dmem p1 p ∧ Copied m d.dmem p (src2 m) (i + 1) ∧
      SameOutside m.dmem d.dmem (Wr m p1 p) := by
  obtain ⟨⟨gg, gw, -, glo, gtop, -⟩, hlt, -, hS, pnw, si, pi, pW, pG, po, -⟩ := hH.nums hpre
  have hwf := E2_wf hpre hH
  have hF := hH.fresh
  have kG := hpre.stk.wG
  have oG := hpre.oG
  have oW := hpre.oW
  have onw := hpre.oNw
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at pW pG po kG oG oW
  unfold NoWrap at b0 onw
  have hf' := hf
  unfold X2 at hf'
  have hO : ∀ o, o + 8 ≤ 24 → word d.dmem (outOf m + BitVec.ofNat 64 o) =
      word st.data.dmem (outOf m + BitVec.ofNat 64 o) :=
    fun o ho => keepW hf' (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun q hq => by
      rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hm3 := (part_ok hS.map hS.nw hH.cf.kept (b := src2 m + BitVec.ofNat 64 (64 * i)) (n := 64) (by omega)
    (by have := hS.nw; unfold NoWrap at this; omega)).1
  have hlv : ∀ q, live d.dmem q = live st.data.dmem q := live_eq hf' fun j hj hx => by
    rw [toNat_add_ofNat _ _ (by omega)] at hx
    omega
  have e0 := hO 0 (by decide)
  rw [BitVec.add_zero] at e0
  refine ⟨e0.trans hH.o0, (hO 8 (by decide)).trans hH.o8, (hO 16 (by decide)).trans hH.o16,
    ph1_keep hpre hH hf hk', ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk', hF.2.2.2⟩,
    ⟨fun h => (hlv _).trans (hH.live.1 h), fun h => (hlv _).trans (hH.live.2.1 h),
      fun q h1 h2 => (hlv q).trans (hH.live.2.2 q h1 h2)⟩, copied_succ hH.done hf' (by omega) ?_ ?_,
    (hH.frame.trans hf').mono fun q hq => ?_⟩
  · intro q h1 h2 hx
    omega
  · intro j hj
    have hx : loadSym S.mem 3 (8 * j) 8 = .load 2 (8 * j) 8 :=
      beq_iff_eq.mp (List.all_eq_true.mp hel j (List.mem_range.mpr hj))
    rw [hm'.word hwf (r := 3) (sz := 64) (by rw [hrg]; rfl) rfl (o := 8 * j) (by omega), hx]
    show (E2 m p i st.data).load 2 (8 * j) 8 = _
    rw [load_eq (r := 2) rfl hm3 (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
    exact src2_word hpre hH hj
  · rcases hq with hq | hq
    · exact hq
    · rcases hq with hq | hq | hq
      · exact .inr (.inr (.inr (.inr ((inRange_iff (hpre.stk.wNw.mono (by omega))).mpr ⟨by omega, by omega⟩))))
      · exact .inl ((inRange_iff hpre.oNw).mpr ⟨by omega, by omega⟩)
      · exact .inr (.inr (.inl ((inRange_iff hF.1).mpr ⟨by omega, by omega⟩)))

/-- **A turn of the second loop**: the next head, or the return after the last element. -/
theorem turn2 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {p1 p : BitVec 64} {i : Nat}
    (st : MachineState) (hH : Head2 k m p1 p i st) :
    Eventually (stepX) (fun st' => Head2 k m p1 p (i + 1) st' ∨ Ret m st') st := by
  have hwf := E2_wf hpre hH
  have hm := E2_match hpre hH
  have hlt := hH.lt
  have hb := hpre.b2
  have g := hpre.geo
  have gg := g.g
  have glo := g.lo
  have gtop := g.top
  have gw := g.w
  have ht : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .rdi) (.lit 1)) (.lit 0))).eval
      (E2 m p i st.data) = b → (b = true ↔ n2 m - i ≠ 1) := fun b h =>
    dec_test .rdi hH.rdi (by omega) (by omega) h
  ok_split wT2_ok with hbx hcx hdx hsi hdi hsp h12 h14 hax hks hel hw24 hw32 hww hrg hsp1 hpop1 hel1 ho24 ho32
    ho40 hww1 hrg1
  have hm0 := (stk hpre hH.cf.kept (b := G m) (n := 192) (by omega) (by omega)).1
  walk_leaves hp wT2 hwf hH.pc hm []
  · have hf := fr2 hpre hH hm' hww (by decide)
    have hk' := hm'.kept hwf
    obtain ⟨o0, o8, o16, ph, fr, lv, cp, frm⟩ := after2 hpre hH hm' hel hrg hf hk'
    have hne := (ht _ hc.1).mp rfl
    unfold X2 at hf
    have hW : ∀ o, o + 8 ≤ 40 → word st'.data.dmem (G m + BitVec.ofNat 64 o) =
        word st.data.dmem (G m + BitVec.ofNat 64 o) :=
      fun o ho => keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun q hq => by
        have pW := (hH.nums hpre).pW
        have oW := hpre.oW
        have onw := hpre.oNw
        unfold Apart at pW oW
        unfold NoWrap at onw
        rw [toNat_add_ofNat _ _ (by omega)]; omega
    refine .done _ (.inl ⟨hpc', by omega, by ra [hH.rsi], ?_, by ra [hH.r14], by ra [hH.rax], by ra [], by ra [],
      by ra [], by ra [hH.r12], by reg_auto [], fun q hq => (reg_all hm' hks hq).trans (hH.ks q hq),
      hH.cf.walk (st := st') hm' hwf hww (r := 0) (sz := 192) rfl rfl fun q hq hne b sz' hb => ?_,
      (hW 24 (by decide)).trans hH.l24, (hW 32 (by decide)).trans hH.l32, o0, o8, o16, ph, hH.p0, fr, hH.ap, lv, cp,
      frm⟩)
    · show st'.data.regs.get64 .rdi = _
      rw [reg_of hm' hdi]
      show BinOp.apply .sub .W64 (reg st.data .rdi) (BitVec.ofNat 64 1) = _
      rw [hH.rdi]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp only [show Width.W64.bits = 64 from rfl]
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact absurd rfl hne
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        have N := hH.nums hpre
        have pW := N.pW
        unfold Apart at pW ⊢
        dsimp only
        rw [N.pi]
        omega
  · have hf := fr2 hpre hH hm' hww1 (by decide)
    have hk' := hm'.kept hwf
    obtain ⟨o0, o8, o16, ph, fr, lv, cp, frm⟩ := after2 hpre hH hm' hel1 hrg1 hf hk'
    have hl : i + 1 = n2 m := by
      have := (ht _ hc.1)
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      omega
    have hWo : ∀ o, o + 8 ≤ 48 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
        (loadSym wT2.S1.mem 1 o 8).eval (E2 m p i st.data) := fun o ho =>
      hm'.word hwf (r := 1) (sz := 48) (by rw [hrg1]; rfl) rfl ho
    have hL : ∀ o, o + 8 ≤ 192 → (Sym.load 0 o 8).eval (E2 m p i st.data) =
        word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho => load_eq (r := 0) rfl hm0 ho
    have hb2 : blk2 m st'.data = p := by unfold blk2; rw [hWo 32 (by decide), ho32, hL 32 (by decide), hH.l32]
    refine .done _ (.inr ⟨exit_ret (r := 0) rfl hm0 (o := 184) (by decide) (hH.cf.word_at (by simp [ws])) hpc',
      exit_rsp hm' rfl hsp1 (k := 192) ?_, ?_⟩)
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, gg, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    unfold Post
    rw [hb2, show blk1 m st'.data = p1 from o8]
    refine ⟨o0, o16, by rw [hWo 24 (by decide), ho24, hL 24 (by decide), hH.l24], ?_, ph,
      ⟨fun h => absurd h (by omega), fun _ => ⟨hH.p0, fr, hl ▸ cp⟩⟩, fun h _ => hH.ap h, lv, frm,
      exit_saved hm' rfl hm0 hpop1 (fun q hq => ?_) (fun q hq hq' => ?_), hH.cf.kept.trans hk',
      hm'.df.trans hH.cf.df⟩
    · rw [hWo 40 (by decide), ho40]
      exact hH.r12
    · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> exact ⟨by decide, hH.cf.word_at (by simp [ws])⟩
    · have := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd (by simp [pops]) hq'
      · exact hH.ks _ (by simp [kept2])
      · exact absurd (by simp [pops]) hq'
      · exact hH.ks _ (by simp [kept2])
      · exact absurd (by simp [pops]) hq'
      · exact absurd (by simp [pops]) hq'

end

end

end X86.Pilot.ClaimLists
