module

public import X86.Pilot.AHxAlS41
public import X86.Pilot.ExecAt

/-!
# `cpu::execute::alloc`: `w41`

`step41`: from the point 41 with `L41`, `w41`'s `ud2` leaves refuted (the powers reach past `base`); without `grow`
the point 53 with `note`'s memory (`l53_none`); else `grow(m, nf - 1)` (`growPre`), at its return `L53` (`growEff`:
the `GPow`'s header, `g^base` and `next_free` outside the `Mem` and the window, kept) and `step49`.
-/

namespace X86.Pilot.AHxAl

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecScalarsModel
  X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec X86.Pilot.PutModel
  X86.Pilot.ExecPages X86.Pilot.ExtKit X86.Code.F.Execute_alloc_be46df7b X86.Pilot.AHxAlWalks X86.Cfg X86.Pilot.ExecScalarsCuts
open X86.Pilot.PBits (MemAt WinN)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBd (BoxM withMem)

@[expose] public section

/-- `walk_open` without refuting leaves: each leaf opened (`st'`, `hm'`, `hc`, `hpc'`). -/
macro "walk_open0 " hp:term:max w:term:max hwf:term:max hpc:term:max hm:term:max " as " a:ident b:ident c:ident
    d:ident : tactic => `(tactic| (
  refine walk_then $hp $w $hwf ?_ $hpc $hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true, true_and]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  repeat' apply And.intro
  all_goals
    intro $a:ident hl
    have $b:ident := hl.1
    have $c:ident := hl.2.1
    have $d:ident := hl.2.2
    clear hl
    dsimp -failIfUnchanged only at $b:ident $c:ident $d:ident))

theorem sub1_64 {x : Nat} (hx : x < 2 ^ 64) (h1 : 1 ≤ x) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (x - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

variable [AllocModel] [XHostV]

omit [XHostV] in
/-- **`grow`'s return**: `L53` at its memory. -/
theorem l53_grow {m : MachineData} (hpre : Pre m) {e : DataMem} (hL : L41 m e) {d e3 : MachineData}
    (hd : CallAt m e d) (hdi : reg d .rdi = MOf m) (hsi : reg d .rsi = BitVec.ofNat 64 (nfA m - 1))
    (hbn : bA m < nfA m) (hu : usedAt e (MOf m) ≤ nfA m - 1) (hq : ExecGrow.Post d e3) :
    L53 m e3.dmem ∧ lenW e3.dmem (gOf m) = lenW e (gOf m) ∧
      ∀ t, 8 ≤ t → t < 120 →
        e3.dmem.get? (R 112 m + BitVec.ofNat 64 t) = d.dmem.get? (R 112 m + BitVec.ofNat 64 t) := by
  have gs := hL.gs
  have hq0 := hq
  obtain ⟨hM3, hmo3, keep, frK⟩ := growEff hpre hL hd hdi hsi hbn hu hq
  have hwn := gs.mem.stk.wNw
  have gK : ∀ i < 24, e3.dmem.get? (gOf m + BitVec.ofNat 64 i) = e.get? (gOf m + BitVec.ofNat 64 i) := fun i hi =>
    have hq := inRange_add (n := 88) gs.gp.sNw (i := i) (by omega)
    keep _ (gs.gp.sMap i hi) (gs.sep _ (.inl hq)).1 (gs.sep _ (.inl hq)).2
      (not_inRange_of_apart gs.aw.hs gs.gp.sNw hwn (by omega)) (not_inRange_of_apart gs.gp.sG gs.gp.sNw base_nw
        (by omega))
  have hptr : ptrW e3.dmem (gOf m) = ptrW e (gOf m) :=
    word_congr fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact gK _ (by omega)
  have hw16 : word e3.dmem (gOf m + BitVec.ofNat 64 16) = word e (gOf m + BitVec.ofNat 64 16) :=
    word_congr fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact gK _ (by omega)
  have hlen : lenW e3.dmem (gOf m) = lenW e (gOf m) := by unfold lenW; rw [hw16]
  have hsl : slA m e3.dmem = slA m e := by unfold slA; rw [hptr]
  obtain ⟨sM, sN, sW⟩ := slot_ok gs hL.len
  have hle := gs.gp.lenle
  have hbl := hL.len
  have sK : ∀ i < 8, e3.dmem.get? (slA m e + BitVec.ofNat 64 i) = e.get? (slA m e + BitVec.ofNat 64 i) := by
    intro i hi
    have hq : InRange (ptrW e (gOf m)) (capW e (gOf m) * 8) (slA m e + BitVec.ofNat 64 i) := by
      unfold slA
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_add gs.gp.pNw (by omega)
    obtain ⟨j1, j2⟩ := inRange_eq hq
    exact keep _ (sM i hi) (gs.sep _ (.inr (.inl (.inl hq)))).1 (gs.sep _ (.inr (.inl (.inl hq)))).2 (sW i hi)
      (by rw [← j2]; exact not_inRange_of_apart gs.gp.pG gs.gp.pNw base_nw j1)
  have pK : ∀ i < 4, e3.dmem.get? (pOf m + BitVec.ofNat 64 i) = e.get? (pOf m + BitVec.ofNat 64 i) := fun i hi =>
    keep _ (gs.pM i hi) (not_inRange_of_apart hpre.pH hpre.pN hpre.mem.hNw hi) (gs.pX i hi).1 (slot_notWin hpre hi)
      (not_inRange_of_apart hpre.pG hpre.pN base_nw hi)
  obtain ⟨d1, e1, d2, e2, hX, hNC, he⟩ := hL.hist
  have gM3 : Mapped e3.dmem (gOf m) 24 := fun i hi => by rw [gK i hi]; exact gs.gp.sMap i hi
  have pM3 : Mapped e3.dmem (slA m e3.dmem) 8 := by
    rw [hsl]
    exact fun i hi => by rw [sK i hi]; exact sM i hi
  have pN3 : NoWrap (slA m e3.dmem) 8 := by rw [hsl]; exact sN
  have pW3 : ∀ i < 8, ¬WinN N m (slA m e3.dmem + BitVec.ofNat 64 i) := by rw [hsl]; exact sW
  have pv3 : word e3.dmem (slA m e3.dmem) = pv m := by rw [hsl, word_congr sK]; exact hL.pw
  have hGC : GC m e2 d e3 := ⟨fun _ _ => ⟨by rw [he]; exact hd, hdi, hsi, hq0⟩,
    fun hn => absurd ⟨hbn, by rw [he]; exact hu⟩ hn⟩
  exact ⟨⟨hM3, hmo3, gM3, pM3, pN3, pW3, pv3, (wordN_congr pK).trans hL.nf,
    ⟨d1, e1, d2, e2, d, e3, hX, hNC, hGC, rfl⟩, hL.nfle, hL.clt⟩, hlen, frK⟩


theorem step41 {k : Nat} (hp : Placed code k) (hput : PutSpec)
    (hgrow : Spec (Labels.label ExecAt.growL) ExecGrow.Pre ExecGrow.Post) {m : MachineData} (hpre : Pre m)
    {e : DataMem} (hL : L41 m e) {st : MachineState} (h : H41 k m e st) : Eventually (stepX) (Ret m) st := by
  have gs := hL.gs
  have hA := gs.mem
  obtain ⟨g1, g2, g3, g4⟩ := geo hpre.mem
  have hNc : N = 4296 := rfl
  have hwn := hA.stk.wNw
  have fr : Mapped st.data.dmem (R 112 m) 120 ∧ NoWrap (R 112 m) 120 := fr_map hA (fun q _ hs => h.kp q hs)
  obtain ⟨fM, fN⟩ := fr
  have gN : NoWrap (gOf m) 24 := hpre.gp.sNw.mono (by decide)
  have gM : Mapped st.data.dmem (gOf m) 24 := gs.gp.sMap.of_kept h.kp
  have MN : NoWrap (MOf m) 136 := hA.hNw.mono (by decide)
  have MM : Mapped st.data.dmem (MOf m) 136 := fun i hi => (hA.hMap.of_kept h.kp) i (by omega)
  have gK : ∀ i < 24, st.data.dmem.get? (gOf m + BitVec.ofNat 64 i) = e.get? (gOf m + BitVec.ofNat 64 i) :=
    fun i hi => h.so _ (not_inRange_of_apart gs.aw.hs gs.gp.sNw hwn (by omega))
  have MK : ∀ i < 136, st.data.dmem.get? (MOf m + BitVec.ofNat 64 i) = e.get? (MOf m + BitVec.ofNat 64 i) :=
    fun i hi => h.so _ (not_inRange_of_apart hA.hW hA.hNw hwn (by omega))
  have fMA : Apart (R 112 m) 120 (MOf m) 136 :=
    apart_symm ((LogBelow.apart_in hpre.mem.hW (b := R 112 m) (k := 120) (by rw [g1, g2]; omega_only [g3, hNc])
      (by rw [g1, g2]; omega_only [g3, hNc])).mono (by decide) (Nat.le_refl _))
  have gMA : Apart (gOf m) 24 (MOf m) 136 := PushKit.apart_of_out gN (by decide) (by decide) fun i hi hx =>
    (gs.sep (MOf m + BitVec.ofNat 64 i) (.inl (by unfold InRange at hx ⊢; omega))).1 (inRange_add hA.hNw (by omega))
  let E := Env.ofMachine st.data [(R 112 m, 120), (gOf m, 24), (MOf m, 136)] (fun _ => 0)
    (Host.addrOf (k + 49)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨fM, fN⟩, ⟨gM, gN⟩, ⟨MM, MN⟩, trivial⟩
    (.cons (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact fr_g hpre
      · exact fMA)
      (.cons (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact gMA)
        (.cons (fun _ hx => absurd hx List.not_mem_nil) .nil)))
  have hm : Match E S41 st.data := by
    have h0 : Match E (init [120, 24, 136] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨h.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial
        trivial
    have a1 : (Sym.reg .r15).eval E = E.base 1 + BitVec.ofInt 64 0 := h.r15.trans (by
      rw [Env.base_eq (b := gOf m) (n := 24) rfl]; exact (BitVec.add_zero _).symm)
    have a2 : (Sym.reg .rbx).eval E = E.base 2 + BitVec.ofInt 64 0 := h.rbx.trans (by
      rw [Env.base_eq (b := MOf m) (n := 136) rfl]; exact (BitVec.add_zero _).symm)
    exact (h0.withAlias a1).withAlias a2
  have hgw : ∀ o, o + 8 ≤ 24 → E.load 1 o 8 = word e (gOf m + BitVec.ofNat 64 o) := fun o ho => by
    rw [load_eq (r := 1) rfl gM ho]
    exact word_congr fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact gK _ (by omega)
  have hl16 : E.load 1 16 8 = BitVec.ofNat 64 (lenW e (gOf m)) := by
    rw [hgw 16 (by decide)]
    unfold lenW
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hu128 : E.load 2 128 8 = BitVec.ofNat 64 (usedAt e (MOf m)) := by
    have hw : word st.data.dmem (MOf m + BitVec.ofNat 64 128) = word e (MOf m + BitVec.ofNat 64 128) :=
      word_congr fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact MK _ (by omega)
    rw [load_eq (r := 2) rfl MM (by decide), hw]
    unfold usedAt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hr12 : E.regs .r12 = BitVec.ofNat 64 (bA m) := h.r12
  have hr13 : E.regs .r13 = BitVec.ofNat 64 (nfA m) := h.r13
  have hnf := hL.nfle
  have hbn' : bA m ≤ nfA m := Nat.le_add_right _ _
  have hb64 : bA m < 2 ^ 64 := by omega
  have hlen64 : lenW e (gOf m) < 2 ^ 64 := (word e (gOf m + BitVec.ofNat 64 16)).isLt
  have hu64 : usedAt e (MOf m) < 2 ^ 64 := (word e (MOf m + BitVec.ofNat 64 128)).isLt
  have cLen : (CmpOp.apply .ult .W64 (E.load 1 16 8) (E.regs .r12) ||
      CmpOp.apply .eq .W64 (E.load 1 16 8) (E.regs .r12)) = decide (lenW e (gOf m) ≤ bA m) := by
    rw [hl16, hr12, le_eval hlen64 hb64]
  have cB : CmpOp.apply .ult .W32 (E.regs .r12) (E.regs .r13) = decide (bA m < nfA m) := by
    rw [hr12, hr13, ult32 (by omega) (by omega)]
  have cU : 1 ≤ nfA m → CmpOp.apply .ult .W64 (nf1S.eval E) (E.load 2 128 8) =
      decide (nfA m - 1 < usedAt e (MOf m)) := fun h1 => by
    show CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (E.regs .r13) (BitVec.ofNat 64 1)) _ = _
    rw [hr13, sub1_64 (by omega) h1, hu128, ult_ofNat (by omega) hu64]
  have hrax : E.load 1 8 8 = ptrW e (gOf m) := hgw 8 (by decide)
  ok_split w41_a with a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 c1 c2 c3 c4 c5 c6
  walk_open0 hp w41 hwf h.pc hm as st1 hm1 hc1 hpc1
  · -- `ud2`: refuted
    have hc : (CmpOp.apply .ult .W64 (E.load 1 16 8) (E.regs .r12) ||
        CmpOp.apply .eq .W64 (E.load 1 16 8) (E.regs .r12)) = true := hc1.1
    rw [cLen] at hc
    simp only [decide_eq_true_eq] at hc
    have := hL.len
    omega
  · -- `base ≥ nf`: no `grow`
    have hc : (!CmpOp.apply .ult .W32 (E.regs .r12) (E.regs .r13)) = true := hc1.2.1
    rw [cB] at hc
    have hn : ¬bA m < nfA m := by simpa using hc
    have hf1 : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf a4).mono fun q ⟨p, hp, _⟩ => by simp at hp
    exact step53 hp hput hpre (l53_none hL fun h' => hn h'.1) ⟨hpc1, (hm1.regs .rsp _ a2).trans (eval_ptr rfl 8),
      (reg_all hm1 a3 (q := .rbx) (by simp)).trans h.rbx, (reg_all hm1 a3 (q := .r12) (by simp)).trans h.r12,
      (reg_all hm1 a3 (q := .r14) (by simp)).trans h.r14, (hm1.regs .rax _ a1).trans hrax,
      (reg_all hm1 a3 (q := .rbp) (by simp)).trans h.rbp, fun p hp => (hf1.word fun _ _ h => h).trans (h.ws p hp),
      hm1.df.trans h.df, (h.so.trans hf1).mono fun q h => h.elim id False.elim, h.kp.trans (hm1.kept hwf)⟩
  · -- `ud2`: refuted
    have hc : (CmpOp.apply .ult .W64 (E.load 1 16 8) (E.regs .r12) ||
        CmpOp.apply .eq .W64 (E.load 1 16 8) (E.regs .r12)) = true := hc1.1
    rw [cLen] at hc
    simp only [decide_eq_true_eq] at hc
    have := hL.len
    omega
  · -- `nf - 1` below `used`: no `grow`
    have hc : (!CmpOp.apply .ult .W32 (E.regs .r12) (E.regs .r13)) = false := hc1.2.2.1
    rw [cB] at hc
    have hbn : bA m < nfA m := by simpa using hc
    have hc2 : CmpOp.apply .ult .W64 (nf1S.eval E) (E.load 2 128 8) = true := hc1.2.1
    rw [cU (by omega)] at hc2
    have hu : nfA m - 1 < usedAt e (MOf m) := by simpa using hc2
    have hf1 : SameOutside st.data.dmem st1.data.dmem (fun _ => False) :=
      (hm1.sameOutside_within hwf b4).mono fun q ⟨p, hp, _⟩ => by simp at hp
    exact step53 hp hput hpre (l53_none hL fun h' => by omega) ⟨hpc1, (hm1.regs .rsp _ b2).trans (eval_ptr rfl 8),
      (reg_all hm1 b3 (q := .rbx) (by simp)).trans h.rbx, (reg_all hm1 b3 (q := .r12) (by simp)).trans h.r12,
      (reg_all hm1 b3 (q := .r14) (by simp)).trans h.r14, (hm1.regs .rax _ b1).trans hrax,
      (reg_all hm1 b3 (q := .rbp) (by simp)).trans h.rbp, fun p hp => (hf1.word fun _ _ h => h).trans (h.ws p hp),
      hm1.df.trans h.df, (h.so.trans hf1).mono fun q h => h.elim id False.elim, h.kp.trans (hm1.kept hwf)⟩
  · -- `grow(m, nf - 1)`
    have hc : (!CmpOp.apply .ult .W32 (E.regs .r12) (E.regs .r13)) = false := hc1.2.1
    rw [cB] at hc
    have hbn : bA m < nfA m := by simpa using hc
    have hc2 : CmpOp.apply .ult .W64 (nf1S.eval E) (E.load 2 128 8) = false := hc1.1
    rw [cU (by omega)] at hc2
    have hu : usedAt e (MOf m) ≤ nfA m - 1 := by simp only [decide_eq_false_iff_not, Nat.not_lt] at hc2; exact hc2
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 112 m) 8) := by
      have h1 := hm1.sameOutside_range hwf c5 (r := 0) (sz := 120) (lo := 0) (hi := 8) rfl (fN.mono (by decide)) rfl
      simp only [BitVec.add_zero, Nat.sub_zero] at h1
      exact h1
    have hrsp : rspOf st1.data = R 112 m := (hm1.regs .rsp _ c4).trans (ptr0 rfl)
    have hd : CallAt m e st1.data := ⟨hrsp,
      (h.so.trans hf1).mono fun q hq => hq.elim id fun hq => fr_winR hpre.mem (hq.mono (by decide)),
      h.kp.trans (hm1.kept hwf), hm1.df.trans (h.df.trans hpre.mem.stk.df)⟩
    have hdi : reg st1.data .rdi = MOf m := (hm1.regs .rdi _ c3).trans h.rbx
    have hsi : reg st1.data .rsi = BitVec.ofNat 64 (nfA m - 1) := (hm1.regs .rsi _ c2).trans (by
      show BinOp.apply .sub .W64 (E.regs .r13) (BitVec.ofNat 64 1) = _
      rw [hr13, sub1_64 (by omega) (by omega)])
    refine call_leaf hpc1 hgrow (growPre hpre hL hd hdi hsi) fun st2 hpc2 hsp2 hq => ?_
    have hsv := hq.2.2.2.2
    obtain ⟨hL3, hlen3, frK⟩ := l53_grow hpre hL hd hdi hsi hbn hu hq
    refine step49 hp hput hpre hL3 (by rw [hlen3]; exact hL.len) ⟨hpc2, hsp2.trans (by rw [hrsp]),
      (hsv.1 .rbx rfl).trans ((reg_all hm1 c1 (q := .rbx) (by simp)).trans h.rbx),
      (hsv.1 .r12 rfl).trans ((reg_all hm1 c1 (q := .r12) (by simp)).trans h.r12),
      (hsv.1 .r14 rfl).trans ((reg_all hm1 c1 (q := .r14) (by simp)).trans h.r14),
      (hsv.1 .r15 rfl).trans ((reg_all hm1 c1 (q := .r15) (by simp)).trans h.r15),
      (hsv.1 .rbp rfl).trans ((reg_all hm1 c1 (q := .rbp) (by simp)).trans h.rbp), fun p hp => ?_,
      hsv.2.2.trans (hm1.df.trans h.df), fun _ _ => rfl, Kept.refl _⟩
    have ho : 72 ≤ p.1 ∧ p.1 ≤ 112 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    refine (word_congr fun i hi => ?_).trans ((ws_keep hf1 (fun t ht1 ht2 hx => ?_) h.ws) p hp)
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact frK _ (by omega) (by omega)
    · rw [X86.Sym.inRange_iff (fN.mono (by decide)), frame_nat fN (o := t) ht2] at hx
      omega

end

end X86.Pilot.AHxAl
