module

public import X86.Pilot.AHxWeDefs

/-!
# `apply_hint`, arm 12: through `word_at`

`stepW`: from the arm's label, `w180` (its `ud2` excluded by `start + count * width <= 128`; the offset, the `Mem`,
`dest`'s tag, the `GPow` and `count` kept in the frame at 16, 24, 32, 40 and 56) and `word_at(out = frame + 72, pages,
len, fp, value)`; `A205` is the point after it returns: on `c1 < 2^28` the cell's word in the frame (tag 0), else the
box (tag 1). As arm 9's `AHxBd.stepW`.
-/

namespace X86.Pilot.AHxWe

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv
open X86.Pilot.PBits (MemAt WinN cstk8)
open X86.Pilot.AHxLimb (N mem8 geo8)
open X86.Pilot.AHxBd (match_wordN4 fh208)

@[expose] public section

/-- `w180`'s `ud2` condition is false for `start + count * width <= 128`. -/
theorem ck_ok [Labels] {E : Env} {m : MachineData} (h12 : (Sym.load 1 12 4).eval E = stW m)
    (h20 : (Sym.load 1 20 4).eval E = cnW m) (h16 : (Sym.load 1 16 4).eval E = wdW m)
    (hs32 : stOf m < 2 ^ 32) (hc32 : cnOf m < 2 ^ 32) (hw32 : wdOf m < 2 ^ 32)
    (hc : stOf m + cnOf m * wdOf m ≤ 128) :
    (SBool.not (SBool.cmp .ult .W32 (.bin .add .W32 (.load 1 12 4) (.bin .mul .W32 (.load 1 20 4) (.load 1 16 4)))
      (.lit 129))).eval E = false := by
  show (!(CmpOp.apply .ult .W32 (BinOp.apply .add .W32 ((Sym.load 1 12 4).eval E)
    (BinOp.apply .mul .W32 ((Sym.load 1 20 4).eval E) ((Sym.load 1 16 4).eval E))) (BitVec.ofNat 64 129))) = false
  rw [h12, h20, h16]
  unfold stOf at hc hs32
  unfold cnOf at hc hc32
  unfold wdOf at hc hw32
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    BitVec.toNat_add, BitVec.toNat_mul, Bool.not_eq_false', decide_eq_true_eq, Nat.mod_eq_of_lt hs32,
    Nat.mod_eq_of_lt hc32, Nat.mod_eq_of_lt hw32]
  generalize (cnW m).toNat * (wdW m).toNat = x at *
  omega

variable [AllocModel]

variable [XHostV]

/-- Back from `word_at`. -/
structure A205 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 205)
  rsp : rspOf st.data = R 208 m + BitVec.ofNat 64 8
  r15 : reg st.data .r15 = word m.dmem (MOf m + BitVec.ofNat 64 8)
  r14 : reg st.data .r14 = UnOp.apply .trunc .W32 (reg m .rsi)
  r13 : reg st.data .r13 = word m.dmem (MOf m + BitVec.ofNat 64 16)
  r12 : reg st.data .r12 = wdW m
  rbx : reg st.data .rbx = stW m
  rbp : reg st.data .rbp = atW m
  w16 : word st.data.dmem (R 208 m + BitVec.ofNat 64 16) = ofW m
  w24 : word st.data.dmem (R 208 m + BitVec.ofNat 64 24) = MOf m
  w32 : wordN st.data.dmem (R 208 m + BitVec.ofNat 64 32) 4 = tgW m
  w40 : word st.data.dmem (R 208 m + BitVec.ofNat 64 40) = reg m .rcx
  w56 : wordN st.data.dmem (R 208 m + BitVec.ofNat 64 56) 4 = cnW m
  cf : CallFrame m (R 208 m) (ApplyHint.ws m) st.data
  ok : c1 m < 2 ^ 28 → word st.data.dmem (R 208 m + BitVec.ofNat 64 72) = 0 ∧
    word st.data.dmem (R 208 m + BitVec.ofNat 64 80) = (vE m).1 ∧
    word st.data.dmem (R 208 m + BitVec.ofNat 64 88) = (vE m).2 ∧ SameOutside m.dmem st.data.dmem (Win m)
  err : 2 ^ 28 ≤ c1 m → word st.data.dmem (R 208 m + BitVec.ofNat 64 72) = 1 ∧
    BoxW m st.data (word st.data.dmem (R 208 m + BitVec.ofNat 64 80)) 6

theorem stepW {k : Nat} (hp : Placed code k) (hwa : Spec (Labels.label KWordAt.waL) WordAt.Pre WordAt.Post)
    {m : MachineData} (hpre : ApplyHint.Pre m) (hb : BP m) {st : MachineState} (ha : ArmAt k 12 m st) :
    Eventually (stepX) (A205 k m) st := by
  have hs := hpre.stk
  obtain ⟨hR, hW, h0, w0⟩ := nats hs
  obtain ⟨hBm0, hBn⟩ := frame_ok hs
  have hM := mem8 hb.mem
  obtain ⟨g1, g2, g3⟩ := geo8 hM
  have hc : cStk = 4096 := rfl
  have hsg := hs.wG
  unfold Apart at hsg
  have hBm : Mapped st.data.dmem (R 208 m) 216 := hBm0.of_kept ha.cf.kept
  have hHm : Mapped st.data.dmem (reg m .rdi) 32 := hb.hMap.of_kept ha.cf.kept
  have hMm : Mapped st.data.dmem (MOf m) 24 := (hM.hMap.mono (by decide)).of_kept ha.cf.kept
  have hMn : NoWrap (MOf m) 24 := hM.hNw.mono (by decide)
  have fM : Apart (R 208 m) 216 (MOf m) 24 :=
    apart_symm ((LogBelow.apart_in hM.hW (b := R 208 m) (k := 216) (by rw [g1, hR]; omega_only [g2])
      (by rw [g1, hR]; omega_only [g2, hc])).mono (by decide) (Nat.le_refl _))
  have hfh : Apart (R 208 m) 216 (reg m .rdi) 32 := fh208 (by have := (AHxLimb.geo hb.mem).2.2.1; omega) hb.fh
  have hhM : Apart (reg m .rdi) 32 (MOf m) 24 := hb.hM.mono (Nat.le_refl _) (by decide)
  let E := Env.ofMachine st.data [(R 208 m, 216), (reg m .rdi, 32), (MOf m, 24)] (fun _ => 0)
    (Host.addrOf (k + 205)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hBm, hBn⟩, ⟨hHm, hb.hNw⟩, ⟨hMm, hMn⟩, trivial⟩
    (.cons (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hfh
      · exact fM)
      (.cons (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hhM)
        (.cons (fun _ hx => absurd hx List.not_mem_nil) .nil)))
  have hm : Match E S180 st.data := match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
    ⟨ha.rsp.trans (eval_ptr rfl 8).symm, ha.r13.trans (ptr0 rfl).symm, ha.rbp.trans (ptr0 rfl).symm, trivial⟩
    trivial trivial trivial
  ok_split w180_ok with hbx hcx hdx hsi hdi hsp1 h8 h14 h15 h12 hbp1 h13 hra hm16 hm24 hm32 hm40 hm56 hww hrg
  have hHst : ∀ o, o + 4 ≤ 32 → wordN st.data.dmem (reg m .rdi + BitVec.ofNat 64 o) 4 =
      wordN m.dmem (reg m .rdi + BitVec.ofNat 64 o) 4 := fun o ho => ha.frame.wordN fun i hi hx => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    exact not_inRange_of_apart (apart_symm hfh) hb.hNw hBn (by omega) (AHxLimb.inF0 hBn _ hx)
  have hl4 : ∀ o, o + 4 ≤ 32 → (Sym.load 1 o 4).eval E = wordN m.dmem (reg m .rdi + BitVec.ofNat 64 o) 4 :=
    fun o ho => by
      show E.load 1 o 4 = _
      rw [load_eqN (r := 1) rfl hHm ho]
      exact hHst o ho
  walk_open hp w180 hwf ha.pc hm [] [] as st1 hm1 hc1 hpc1
  · exact absurd ((ck_ok (hl4 12 (by decide)) (hl4 20 (by decide)) (hl4 16 (by decide))
      (Print.wordN4_lt (hb.hMap.shift (o := 12) (n' := 4) (by decide)))
      (Print.wordN4_lt (hb.hMap.shift (o := 20) (n' := 4) (by decide)))
      (Print.wordN4_lt (hb.hMap.shift (o := 16) (n' := 4) (by decide))) hb.ck).symm.trans hc1.1) (by decide)
  have hk1 : Kept m.dmem st1.data.dmem := ha.cf.kept.trans (hm1.kept hwf)
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 208 m) 64) :=
    (frR hm1 hwf hww (r := 0) rfl rfl).mono fun q ⟨p, hp, h1, h2⟩ => by
      have hBn' := hBn
      unfold NoWrap at hBn'
      rw [X86.Sym.inRange_iff (by omega)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> dsimp only at h1 h2 <;> omega
  have hfm1 : SameOutside m.dmem st1.data.dmem (InRange (W 224 m) (stack + 224)) :=
    (ha.frame.trans hf1).mono fun q h =>
      h.elim (inW hs (o := 160) (n := 48) (by decide)) (inW0 hs (n := 64) (by decide))
  have hfw1 : SameOutside m.dmem st1.data.dmem (Win m) := hfm1.mono fun q h => w224_win hM h
  have hcf1 : CallFrame m (R 208 m) (ApplyHint.ws m) st1.data :=
    ha.cf.walk hm1 hwf hww (r := 0) (sz := 216) rfl rfl fun q hq hne => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> exact absurd rfl hne
  have wn : NoWrap (W (cStk - 8) m) (stack + cStk) := by have h := hM.stk.wNw; rwa [cstk8] at h
  have hFst : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n → Apart a n (W (cStk - 8) m) (stack + cStk) →
      ∀ i < n, st1.data.dmem.get? (a + BitVec.ofNat 64 i) = m.dmem.get? (a + BitVec.ofNat 64 i) :=
    fun ha' hA i hi => hfw1 _ (not_inRange_of_apart hA ha' wn hi)
  have inF : ∀ q, InRange (R 208 m + BitVec.ofNat 64 160) 48 q → InRange (R 208 m) 216 q := fun q hq => by
    have e := frame_nat hBn (o := 160) (by decide)
    have hBn' := hBn
    unfold NoWrap at hBn'
    rw [X86.Sym.inRange_iff (by omega), e] at hq
    rw [X86.Sym.inRange_iff hBn']
    omega
  have hMst : ∀ o, o + 8 ≤ 24 → word st.data.dmem (MOf m + BitVec.ofNat 64 o) =
      word m.dmem (MOf m + BitVec.ofNat 64 o) := fun o ho => ha.frame.word fun i hi hx => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    exact not_inRange_of_apart (apart_symm fM) hMn hBn (by omega) (inF _ hx)
  have hsp1' : rspOf st1.data = R 208 m := by reg_fast [] []
  have hdi1 : reg st1.data .rdi = R 208 m + BitVec.ofNat 64 72 := by
    show st1.data.regs.get64 _ = _; reg_fast [] []
  have hsi1 : reg st1.data .rsi = word m.dmem (MOf m + BitVec.ofNat 64 8) := by
    show st1.data.regs.get64 _ = _
    rw [reg_of hm1 hsi]
    exact (load_eq (r := 2) rfl hMm (by decide)).trans (hMst 8 (by decide))
  have hdx1 : reg st1.data .rdx = word m.dmem (MOf m + BitVec.ofNat 64 16) := by
    show st1.data.regs.get64 _ = _
    rw [reg_of hm1 hdx]
    exact (load_eq (r := 2) rfl hMm (by decide)).trans (hMst 16 (by decide))
  have hval : (Sym.load 1 4 4).eval E = valOf m := hl4 4 (by decide)
  have hfp : E.regs .r14 = UnOp.apply .trunc .W32 (reg m .rsi) := ha.r14
  have hfpv : (Sym.un .trunc .W32 (.reg .r14)).eval E = BitVec.ofNat 64 (fpOf m) := by
    simp only [Sym.eval, hfp, Store.trunc32]
    congr 1
    rw [BitVec.toNat_ofNat]
    unfold fpOf
    omega
  have hcx1 : reg st1.data .rcx = BitVec.ofNat 64 (fpOf m) := by
    show st1.data.regs.get64 _ = _; rw [reg_of hm1 hcx]; exact hfpv
  have h81 : reg st1.data .r8 = valOf m := by show st1.data.regs.get64 _ = _; rw [reg_of hm1 h8]; exact hval
  have hv32 : (valOf m).toNat < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 4) (n' := 4) (by decide))
  have hfp32 : fpOf m < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hcO : WordAt.cOf st1.data = c1 m := by
    unfold WordAt.cOf c1
    rw [hcx1, h81, BitVec.toNat_ofNat]
    omega
  have l96 : (W 96 st1.data).toNat = (rspOf m).toNat - 208 - (stack + 96) := by
    unfold W; rw [hsp1', toNat_below (by rw [hR]; omega_only [g2]), hR]
  have ai96 : ∀ {a : BitVec 64} {n : Nat}, Apart a n (W (cStk - 8) m) (stack + cStk) →
      Apart a n (W 96 st1.data) (stack + 104) := fun h =>
    LogBelow.apart_in h (by rw [l96, g1]; omega_only [g2]) (by rw [l96, g1]; omega_only [g2, hc])
  have hsrcF : c1 m < 2 ^ 28 → WordAt.srcC st1.data = srcE m ∧ WordAt.CellPre st1.data := fun hlt => by
    have cp := hb.cell hlt
    have hseg : WordAt.segC st1.data = segE m := by unfold WordAt.segC segE; rw [hcO]
    have hoff : WordAt.offC st1.data = offE m := by unfold WordAt.offC offE; rw [hcO]
    have hpage : WordAt.pageC st1.data = pageE m := by unfold WordAt.pageC pageE; rw [hseg, hsi1]
    have hlen : (reg st1.data .rdx).toNat = lenE m := by rw [hdx1]; rfl
    have hpw : ∀ o, o + 8 ≤ 24 → segE m < lenE m →
        word st1.data.dmem (pageE m + BitVec.ofNat 64 o) = word m.dmem (pageE m + BitVec.ofNat 64 o) :=
      fun o ho hl => by
        obtain ⟨-, pn, pW, -⟩ := cp.page hl
        exact word_congr fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hFst pn pW _ (by omega)
    have hsrc : WordAt.srcC st1.data = srcE m := by
      unfold WordAt.srcC srcE
      rw [hseg, hpage, hoff, hlen]
      by_cases hl : segE m < lenE m
      · simp only [hl, ↓reduceIte]
        rw [hpw 8 (by decide) hl]
      · simp only [hl, ↓reduceIte]
    refine ⟨hsrc, hb.lab32, fun hl => ?_, by rw [hsrc]; exact cp.sMap.of_kept hk1, by rw [hsrc]; exact cp.sNw,
      by rw [hsrc]; exact ai96 cp.sW⟩
    rw [hseg, hlen] at hl
    obtain ⟨pm, pn, pW, po⟩ := cp.page hl
    rw [hpage, hoff, hpw 16 (by decide) hl]
    exact ⟨pm.of_kept hk1, pn, ai96 pW, po⟩
  have hP : WordAt.Pre st1.data := by
    refine ⟨⟨by rw [hsp1', hR]; omega_only [g2], mapped_sub (hM.stk.wMap.of_kept hk1) hM.stk.wNw
        (by rw [l96, g1]; omega_only [g2]) (by rw [l96, g1]; omega_only [g2, hc]),
        by unfold NoWrap; rw [l96]; omega_only [g2, g3, hc],
        apart_symm (LogBelow.apart_in (apart_symm hM.stk.wG) (by rw [l96, g1]; omega_only [g2])
          (by rw [l96, g1]; omega_only [g2, hc])), (hm1.df.trans ha.cf.df).trans hM.stk.df⟩, ?_, ?_, ?_, ?_,
      fun hlt => (hsrcF (by rw [← hcO]; exact hlt)).2⟩
    · unfold WordAt.outOf; rw [hdi1]
      exact (frame_part hBm0 hBn hk1 (o := 72) (n := 24) (by decide) (by decide)).1
    · unfold WordAt.outOf; rw [hdi1]
      exact (frame_part hBm0 hBn hk1 (o := 72) (n := 24) (by decide) (by decide)).2
    · unfold WordAt.outOf Apart; rw [hdi1, frame_nat hBn (by decide), l96]; omega_only [hR, g2]
    · unfold WordAt.outOf; rw [hdi1]
      exact apart_symm (LogBelow.apart_in (apart_symm hs.wG) (by rw [frame_nat hBn (by decide), hW, hR]; omega)
        (by rw [frame_nat hBn (by decide), hW, hR]; omega))
  have n96 : NoWrap (W 96 st1.data) (stack + 96) := by unfold NoWrap; rw [l96]; omega_only [g2, g3, hc]
  have h96W : ∀ q, InRange (W 96 st1.data) (stack + 96) q → Win m q := fun q h => by
    unfold Win
    rw [X86.Sym.inRange_iff wn]
    rw [X86.Sym.inRange_iff n96] at h
    rw [l96] at h
    rw [g1]
    omega_only [h, g2, hc]
  have hOW : ∀ q, InRange (R 208 m + BitVec.ofNat 64 72) 24 q → Win m q := fun q h =>
    w224_win hM (inW hs (o := 72) (n := 24) (by decide) h)
  have hBm1 : Mapped st1.data.dmem (R 208 m) 216 := hBm0.of_kept hk1
  have a80 : R 208 m + BitVec.ofNat 64 72 + BitVec.ofNat 64 8 = R 208 m + BitVec.ofNat 64 80 := by
    rw [BitVec.add_assoc]; rfl
  have a88 : R 208 m + BitVec.ofNat 64 72 + BitVec.ofNat 64 16 = R 208 m + BitVec.ofNat 64 88 := by
    rw [BitVec.add_assoc]; rfl
  let X : BitVec 64 → Prop := fun q => InRange (R 208 m + BitVec.ofNat 64 72) 24 q ∨
    InRange (W 96 st1.data) (stack + 96) q ∨ InRange base size q ∨ st1.data.dmem.get? q = none
  have nX : ∀ t, t < 72 → ¬X (R 208 m + BitVec.ofNat 64 t) := fun t ht hx => by
    have e : (R 208 m + BitVec.ofNat 64 t).toNat = (rspOf m).toNat - 208 + t := by
      rw [frame_nat hBn (by omega), hR]
    rcases hx with hx | hx | hx | hx
    · rw [X86.Sym.inRange_iff (by rw [frame_nat hBn (by decide)]; unfold NoWrap at hBn; omega), e,
        frame_nat hBn (by decide), hR] at hx
      omega
    · rw [X86.Sym.inRange_iff n96, e, l96] at hx
      omega
    · have b0 := base_nw (self := ‹AllocModel›)
      unfold NoWrap at b0
      have hsg' := hs.wG
      unfold Apart at hsg'
      rw [X86.Sym.inRange_iff b0, e] at hx
      omega_only [hx, hsg', hW, h0, ht]
    · have := hBm1 t (by omega)
      rw [hx] at this
      exact absurd this (by decide)
  have hXof : ∀ d' : MachineData, WordAt.Post st1.data d' → SameOutside st1.data.dmem d'.dmem X := fun d' hq => by
    obtain ⟨hok, herr, -⟩ := hq
    by_cases hlt : WordAt.cOf st1.data < 2 ^ 28
    · obtain ⟨-, -, -, ofr⟩ := hok hlt
      unfold WordAt.outOf at ofr
      rw [hdi1] at ofr
      exact ofr.mono fun q h => h.elim .inl fun h => .inr (.inl h)
    · obtain ⟨-, -, -, bF, -, -, bfr⟩ := herr (Nat.le_of_not_lt hlt)
      unfold WordAt.outOf WordAt.box at bfr
      exact bfr.mono fun q h => by
        rcases h with h | h | h | h
        · exact .inl (by rwa [hdi1] at h)
        · obtain ⟨hk', he'⟩ := inRange_eq h
          rw [← he']
          exact .inr (.inr (.inr (bF.2.1 _ hk')))
        · exact .inr (.inr (.inl h))
        · exact .inr (.inl h)
  have hw1 : ∀ t, t + 8 ≤ 72 → word st1.data.dmem (R 208 m + BitVec.ofNat 64 t) =
      (loadSym w180.S1.mem 0 t 8).eval E := fun t ht =>
    hm1.word hwf (r := 0) (sz := 216) (by rw [hrg]; rfl) rfl (by omega)
  have hw16 : word st1.data.dmem (R 208 m + BitVec.ofNat 64 16) = ofW m :=
    (hw1 16 (by decide)).trans (by rw [hm16]; exact hl4 28 (by decide))
  have hw24 : word st1.data.dmem (R 208 m + BitVec.ofNat 64 24) = MOf m :=
    (hw1 24 (by decide)).trans (by rw [hm24]; exact ptr0 rfl)
  have hw32 : wordN st1.data.dmem (R 208 m + BitVec.ofNat 64 32) 4 = tgW m :=
    (match_wordN4 hm1 hwf (r := 0) (sz := 216) (by rw [hrg]; rfl) rfl (by decide)).trans
      (by rw [hm32]; exact hl4 24 (by decide))
  have hw40 : word st1.data.dmem (R 208 m + BitVec.ofNat 64 40) = reg m .rcx :=
    (hw1 40 (by decide)).trans (by rw [hm40]; exact ha.kept .rcx (by simp [keptE]))
  have hw56 : wordN st1.data.dmem (R 208 m + BitVec.ofNat 64 56) 4 = cnW m :=
    (match_wordN4 hm1 hwf (r := 0) (sz := 216) (by rw [hrg]; rfl) rfl (by decide)).trans
      (by rw [hm56]; exact hl4 20 (by decide))
  have hkw : ∀ d' : MachineData, WordAt.Post st1.data d' → ∀ t, t + 8 ≤ 72 → ∀ i < 8,
      d'.dmem.get? (R 208 m + BitVec.ofNat 64 t + BitVec.ofNat 64 i) =
        st1.data.dmem.get? (R 208 m + BitVec.ofNat 64 t + BitVec.ofNat 64 i) := fun d' hq t ht i hi =>
    (hXof d' hq (R 208 m + BitVec.ofNat 64 t + BitVec.ofNat 64 i)
      (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact nX (t + i) (by omega)))
  refine CallFrame.step hcf1 hpc1 hwa hP (X := X)
    (fun d' hq => ⟨hXof d' hq, hq.2.2⟩) (fun p hp j hj hx => ?_) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · obtain ⟨e, h1, h2⟩ := wnat hs hp hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx | hx
    · rw [X86.Sym.inRange_iff (by rw [frame_nat hBn (by decide)]; unfold NoWrap at hBn; omega), e,
        frame_nat hBn (by decide)] at hx
      omega
    · rw [X86.Sym.inRange_iff n96, e, l96] at hx
      omega
    · have b0 := base_nw (self := ‹AllocModel›)
      unfold NoWrap at b0
      rw [X86.Sym.inRange_iff b0, e] at hx
      omega
    · have := hBm1 (p.1 + j) (by omega)
      rw [hx] at this
      exact absurd this (by decide)
  · refine ⟨hpc2, by rw [hsp2, hsp1'], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcf2, fun hlt => ?_,
      fun hge => ?_⟩
    · show st2.data.regs.get64 _ = _; rw [hcs2 .r15 rfl, reg_of hm1 h15]
      exact (load_eq (r := 2) rfl hMm (by decide)).trans (hMst 8 (by decide))
    · show st2.data.regs.get64 _ = _; rw [hcs2 .r14 rfl, reg_of hm1 h14]; exact ha.r14
    · show st2.data.regs.get64 _ = _; rw [hcs2 .r13 rfl, reg_of hm1 h13]
      exact (load_eq (r := 2) rfl hMm (by decide)).trans (hMst 16 (by decide))
    · show st2.data.regs.get64 _ = _; rw [hcs2 .r12 rfl, reg_of hm1 h12]; exact hl4 16 (by decide)
    · show st2.data.regs.get64 _ = _; rw [hcs2 .rbx rfl, reg_of hm1 hbx]; exact hl4 12 (by decide)
    · show st2.data.regs.get64 _ = _; rw [hcs2 .rbp rfl, reg_of hm1 hbp1]; exact hl4 8 (by decide)
    · rw [← hw16]; exact word_congr fun i hi => hkw st2.data hq 16 (by decide) i hi
    · rw [← hw24]; exact word_congr fun i hi => hkw st2.data hq 24 (by decide) i hi
    · rw [← hw32]; exact wordN_congr fun i hi => hkw st2.data hq 32 (by decide) i (by omega)
    · rw [← hw40]; exact word_congr fun i hi => hkw st2.data hq 40 (by decide) i hi
    · rw [← hw56]; exact wordN_congr fun i hi => hkw st2.data hq 56 (by decide) i (by omega)
    · obtain ⟨hsrc, -⟩ := hsrcF hlt
      have cp := hb.cell hlt
      obtain ⟨o0, o8, o16, ofr⟩ := hq.1 (by rw [hcO]; exact hlt)
      unfold WordAt.outOf at o0 o8 o16 ofr
      rw [hdi1] at o0 o8 o16 ofr
      rw [a80, hsrc] at o8
      rw [a88, hsrc] at o16
      have hsw : ∀ o, o + 8 ≤ 24 → word st1.data.dmem (srcE m + BitVec.ofNat 64 o) =
          word m.dmem (srcE m + BitVec.ofNat 64 o) := fun o ho => word_congr fun i hi => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hFst cp.sNw cp.sW _ (by omega)
      have s0 := hsw 0 (by decide)
      rw [BitVec.add_zero] at s0
      exact ⟨o0, o8.trans s0, o16.trans (hsw 8 (by decide)), (hfw1.trans (ofr.mono fun q h =>
        h.elim (hOW q) (h96W q))).mono fun q h => h.elim id id⟩
    · obtain ⟨e0, b0', b16, bF, bA, b4, bfr⟩ := hq.2.1 (by rw [hcO]; omega)
      unfold WordAt.box WordAt.outOf at *
      rw [hdi1] at e0
      rw [hdi1, a80] at b0' b16 bF bA b4 bfr
      have hl : ∀ q, live st1.data.dmem q = live m.dmem q := live_eq hfm1 (base_out hs)
      refine ⟨e0, b0', b16, KWordAt.fresh_of hk1 bF, ⟨bA.1, fun q hq => (bA.2 q hq).trans (hl q),
          (hl _).symm.trans bA.3⟩, b4,
        (hfw1.trans (bfr.mono fun q h => ?_)).mono fun q h => h.elim (fun h => .inr (.inr h)) id⟩
      rcases h with h | h | h | h
      · exact .inr (.inr (hOW q h))
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (h96W q h))

end

end X86.Pilot.AHxWe
