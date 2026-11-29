module

public import X86.Pilot.MessageSteps6

/-!
# The pool task of `constraints::message_joined`: what a sum keeps, and its `reduce`

What a point of a sum keeps through frame writes (`sbs_keep`, `ends_keep`); row 0 of the vector, the linear part, as
the walks read it (`lin_ev`); a walk's leaf at `reduce`'s call and `reduce`'s contract give the reduced sum at 576
(`redcall`), for the sums without pairs and after the last pair alike.
-/

namespace X86.Pilot.MessageSteps7

open X86.Sym X86.Code.F.New_call_14 X86.Pilot.MessageWalks X86.Pilot.MessageModel X86.Pilot.MessageSteps
open X86.Pilot.MessageSteps2 X86.Pilot.MessageSteps3 X86.Pilot.MessageSteps5 X86.Pilot.MessageSteps6
open X86.Pilot.ReduceMap (red64)

@[expose] public section

/-- Row 0 of the vector in `lows` and in `highs`; the regions of the walks from a sum's head. -/
def lo0 (m : MachineData) (b : Nat) : BitVec 64 := lowsP m + BitVec.ofNat 64 (128 * (wd m * b))
def hi0 (m : MachineData) (b : Nat) : BitVec 64 := highsP m + BitVec.ofNat 64 (128 * (wd m * b))
def RR (m : MachineData) (b : Nat) : List (BitVec 64 × Nat) := [(G m, 2144), (lo0 m b, 128), (hi0 m b, 128)]

/-- The ranges miss `ends`' bytes at 190. -/
def endsAv (lim : List (Nat × Nat)) : Bool := lim.all fun q => decide (192 ≤ q.1) || decide (q.2 ≤ 190)

theorem ends_keep {m : MachineData} (hg : (G m).toNat + 2144 ≤ 2 ^ 64) {d d' : DataMem} (h : EndsAt m d)
    {lim : List (Nat × Nat)} (hf : SameOutside d d' (FrL m lim)) (hav : endsAv lim = true) : EndsAt m d' :=
  fun e he => by
    rw [hf.wordN fun j hj hx => ?_]
    · exact h e he
    obtain ⟨q, hq, h1, h2⟩ := hx
    have := List.all_eq_true.mp hav q hq
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h1 h2
    omega

section
variable [Host]

/-- **What a sum keeps**, through frame writes that miss its words. -/
theorem sbs_keep {m : MachineData} (hpre : Pre m) {i t b e : Nat} {d d' : MachineData} (h : SBs m i t b e d)
    {lim : List (Nat × Nat)} (hf : SameOutside d.dmem d'.dmem (FrL m lim)) (hin : inFr lim = true)
    (hv : avoidL vbO lim = true) (hw : avoidL [368, 224, 232] lim = true) (hq : avoidL eqO lim = true)
    (ha : avoidL accO lim = true) (hen : endsAv lim = true) (hb : d'.regs.get64 .rbp = d.regs.get64 .rbp)
    (hdf : d'.df = d.df) (hk : Kept d.dmem d'.dmem) (h15 : d'.regs.get64 .r15 = lowsP m)
    (h13 : d'.regs.get64 .r13 = highsP m) : SBs m i t b e d' := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := gp hpre
  exact ⟨vb_keep hpre h.vb hf hin hv hb hdf hk, h.e3,
    words_keepL (by omega) h.vw hf (by rw [show (vbW m b).map Prod.fst = [368, 224, 232] from rfl]; exact hw)
      (by simp [vbW]),
    eq_keep (by omega) h.eq hf hq, ends_keep (by omega) h.ends hf hen, h15, h13, acc_keep (by omega) h.acc hf ha⟩

/-- Rows `width b` and `width b + 1` lie in `lows` and `highs`. -/
theorem row_nat {m : MachineData} (hpre : Pre m) {i t b : Nat} {d : MachineData} (h : VB m i t b d) :
    wd m * b + 1 ≤ lowsN m ∧ wd m * b + 1 ≤ highsN m := by
  obtain ⟨n1, n2, -⟩ := vb_nat hpre h
  have := hpre.odd
  rw [Nat.mul_add_one] at n1 n2
  omega

/-- The environment of the walks from a sum's head, well formed. -/
theorem rr_wf {m : MachineData} (hpre : Pre m) {i t b : Nat} {d : MachineData} (h : VB m i t b d)
    (vars : Nat → BitVec 64) (ret : BitVec 64) : (Env.ofMachine d (RR m b) vars ret).WF ∧ Mapped d.dmem (lo0 m b) 128 ∧
      Mapped d.dmem (hi0 m b) 128 ∧ (lo0 m b).toNat = (lowsP m).toNat + 128 * (wd m * b) ∧
      (hi0 m b).toNat = (highsP m).toNat + 128 * (wd m * b) := by
  obtain ⟨r1, r2⟩ := row_nat hpre h
  have hk : Kept m.dmem d.dmem := h.tk.bs.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  have ln := hpre.lo.nw
  have hn := hpre.hi.nw
  have la := ro_apart hpre hpre.lo
  have ha := ro_apart hpre hpre.hi
  have lh := hpre.lh
  unfold NoWrap at ln hn
  unfold Apart at la ha lh
  have e1 : (lo0 m b).toNat = (lowsP m).toNat + 128 * (wd m * b) := toNat_add_ofNat _ _ (by omega)
  have e2 : (hi0 m b).toNat = (highsP m).toNat + 128 * (wd m * b) := toNat_add_ofNat _ _ (by omega)
  obtain ⟨hmL, hnL⟩ := part_ok hpre.lo.map hpre.lo.nw hk (b := lo0 m b) (n := 128) (by rw [e1]; omega)
    (by rw [e1]; omega)
  obtain ⟨hmH, hnH⟩ := part_ok hpre.hi.map hpre.hi.nw hk (b := hi0 m b) (n := 128) (by rw [e2]; omega)
    (by rw [e2]; omega)
  have a1 : Apart (G m) 2144 (lo0 m b) 128 := by unfold Apart; rw [e1]; omega
  have a2 : Apart (G m) 2144 (hi0 m b) 128 := by unfold Apart; rw [e2]; omega
  have a3 : Apart (lo0 m b) 128 (hi0 m b) 128 := by unfold Apart; rw [e1, e2]; omega
  exact ⟨Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmL, hnL⟩, ⟨hmH, hnH⟩, trivial⟩ (by simp [RR, a1, a2, a3]), hmL, hmH, e1, e2⟩

/-- **The linear part** as the walks read it: row 0 of `lows` or of `highs`, or zero. -/
theorem lin_ev {m : MachineData} (hpre : Pre m) {i t b e : Nat} {d : MachineData} (h : SBs m i t b e d)
    (vars : Nat → BitVec 64) (ret : BitVec 64) :
    ∀ w < 16, (linS e w).eval (Env.ofMachine d (RR m b) vars ret) = lin m e b (w / 2) (w % 2) := by
  intro w hw
  obtain ⟨r1, r2⟩ := row_nat hpre h.vb
  obtain ⟨-, hmL, hmH, -⟩ := rr_wf hpre h.vb vars ret
  have hB := h.vb.tk.bs
  have hi : i ≤ eOf m := Nat.le_of_lt h.vb.tk.lt
  have he := h.e3
  have ea : ∀ P : BitVec 64, P + BitVec.ofNat 64 (128 * (wd m * b)) + BitVec.ofNat 64 (8 * w) =
      P + BitVec.ofNat 64 (128 * (wd m * b + 0) + 16 * (w / 2) + 8 * (w % 2)) := fun P => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  unfold linS lin rowW stW
  obtain rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  · show (Env.ofMachine d (RR m b) vars ret).load 1 (8 * w) 8 = _
    rw [load_eq (r := 1) rfl hmL (by omega), lo0, ea, ro_word hpre hi hB hpre.lo (by omega)]
    rfl
  · show (Env.ofMachine d (RR m b) vars ret).load 2 (8 * w) 8 = _
    rw [load_eq (r := 2) rfl hmH (by omega), hi0, ea, ro_word hpre hi hB hpre.hi (by omega)]
    rfl
  · rfl

/-- **`reduce` of a sum**: from a walk's leaf at its call (the sum's word `w` at 864 + 8 w being `sw w`), the reduced
sum at 576, the linear part at 704. -/
theorem redcall {k : Nat} (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post)
    {m : MachineData} (hpre : Pre m) {i t b e : Nat} {d0 : MachineData} {ret : BitVec 64} {sw : Nat → Sym}
    {S : SState} {st1 : MachineState} (hsb : SBs m i t b e d0)
    (hwf : (Env.ofMachine d0 (RR m b) (fun _ => 0) ret).WF)
    (hm1 : Match (Env.ofMachine d0 (RR m b) (fun _ => 0) ret) S st1.data) (hok : redOk e sw S = true)
    (hpc1 : Stop.Ok (Env.ofMachine d0 (RR m b) (fun _ => 0) ret) k st1 (.call redL 349))
    (hsw : ∀ w < 32, (sw w).eval (Env.ofMachine d0 (RR m b) (fun _ => 0) ret) =
      sumP m e b (gN m e) (eOfW w) (w / 4 % 2) (w % 2)) :
    Eventually (step1 Host.exe) (R349 k m i t b e) st1 := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  unfold redOk at hok
  ok_split hok with hdi hsi hr14 hbx hr12 hsp hbp hrk h832 hsum hlin hww hrg
  have h13 : S.reg .r13 = some (.reg .r13) := beq_iff_eq.mp (List.all_eq_true.mp hrk .r13 (by simp))
  have h15 : S.reg .r15 = some (.reg .r15) := beq_iff_eq.mp (List.all_eq_true.mp hrk .r15 (by simp))
  have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
  have hsb1 := sbs_keep hpre hsb hf1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (hm1.regs .rbp _ (beq_iff_eq.mp hbp)) hm1.df (hm1.kept hwf) ((hm1.regs .r15 _ h15).trans hsb.r15)
    ((hm1.regs .r13 _ h13).trans hsb.r13)
  have hB1 := hsb1.vb.tk.bs
  have hi : i ≤ eOf m := Nat.le_of_lt hsb1.vb.tk.lt
  have hk1 : Kept m.dmem st1.data.dmem := hB1.cf.kept
  obtain ⟨hmG1, hnG1⟩ := mapG hpre hk1
  have hw : ∀ o, o + 8 ≤ 2144 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
      (loadSym S.mem 0 o 8).eval (Env.ofMachine d0 (RR m b) (fun _ => 0) ret) :=
    fun o ho => hm1.word hwf (r := 0) (o := o) (sz := 2144) (by rw [hrg]; rfl) rfl ho
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 152 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 152)
  have e_acc : AccReduce.accOf st1.data = G m + BitVec.ofNat 64 864 := (hm1.regs .rsi _ hsi).trans (eval_ptr rfl 864)
  have e_out : AccReduce.outOf st1.data = G m + BitVec.ofNat 64 576 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 576)
  have tk := hpre.tb.k
  have tn := hpre.tb.nw
  unfold Apart at tk
  unfold NoWrap at tn
  unfold TB at tk tn
  have e864 := g_add hpre (o := 864) (by decide)
  have e576 := g_add hpre (o := 576) (by decide)
  have e152 := g_add hpre (o := 152) (by decide)
  have hP : AccReduce.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, (ro_map hB1 hpre.tb), hpre.tb.nw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e_acc]; exact (frame_part hmG1 hnG1 (Kept.refl _) (o := 864) (n := 256) (by decide) (by decide)).1
    · rw [e_acc]; exact (frame_part hmG1 hnG1 (Kept.refl _) (o := 864) (n := 256) (by decide) (by decide)).2
    · rw [e_out]; exact (frame_part hmG1 hnG1 (Kept.refl _) (o := 576) (n := 128) (by decide) (by decide)).1
    · rw [e_out]; exact (frame_part hmG1 hnG1 (Kept.refl _) (o := 576) (n := 128) (by decide) (by decide)).2
    · rw [hsp1]; exact (frame_part hmG1 hnG1 (Kept.refl _) (o := 152) (n := 8) (by decide) (by decide)).1
    · rw [hsp1]; exact (frame_part hmG1 hnG1 (Kept.refl _) (o := 152) (n := 8) (by decide) (by decide)).2
    · have := ro_word hpre hi hB1 hpre.tb (o := 0) (by decide)
      rw [BitVec.add_zero] at this
      exact this.trans hpre.t0
    · exact (ro_word hpre hi hB1 hpre.tb (o := 8) (by decide)).trans hpre.t1
    · rw [e_acc, e864]; omega
    · rw [e_out, e576]; omega
    · rw [e_acc, e_out]; unfold Apart; rw [e864, e576]; omega
    · rw [e_acc, hsp1]; unfold Apart; rw [e864, e152]; omega
    · rw [e_acc]; unfold Apart; rw [e864]; omega
    · rw [e_out, hsp1]; unfold Apart; rw [e576, e152]; omega
    · rw [e_out]; unfold Apart; rw [e576]; omega
    · rw [hsp1]; unfold Apart; rw [e152]; omega
  have hX : ∀ p, InRange (AccReduce.outOf st1.data) 128 p → FrL m [(576, 704)] p := fun p h => by
    rw [e_out] at h
    exact frL_of_inRange (by omega) (by decide) h
  refine CallFrame.step hB1.cf hpc1 hred hP (X := FrL m [(576, 704)]) (fun d' hq => ⟨hq.2.1.mono hX, hq.2.2⟩)
    (ws_notFr hpre (by decide)) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hwd, hf2', hsv2⟩ := hq
  have hf2 := hf2'.mono hX
  refine ⟨hpc2, ⟨sbs_keep hpre hsb1 hf2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (hcs2 .rbp rfl) hsv2.2.2 hsv2.2.1 ((hcs2 .r15 rfl).trans hsb1.r15) ((hcs2 .r13 rfl).trans hsb1.r13),
      by rw [hcs2 .rbx rfl, hm1.regs .rbx _ hbx]; rfl, by rw [hcs2 .r12 rfl, hm1.regs .r12 _ hr12]; rfl, ?_⟩,
    by rw [rsp_back hsp1 hsp2], by rw [hcs2 .r14 rfl, hm1.regs .r14 _ hr14]; exact eval_ptr rfl 864,
    fun el hel c hc => ?_, fun el hel c hc => ?_⟩
  · rw [word_keepL (by omega) hf2 (by decide) (by decide), hw 832 (by decide), h832]
    rfl
  · have h := hwd el hel c hc
    rw [e_out, BitVec.add_assoc, ← BitVec.ofNat_add, show 576 + (16 * el + 8 * c) = 576 + 16 * el + 8 * c by omega] at h
    rw [h]
    have hA : ∀ q < 2, AccReduce.accW st1.data el c q = sumP m e b (gN m e) el c q := fun q hq => by
      unfold AccReduce.accW
      have hx := beq_iff_eq.mp (List.all_eq_true.mp hsum (8 * (el / 2) + 4 * c + 2 * (el % 2) + q)
        (List.mem_range.mpr (by omega)))
      rw [e_acc, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 864 + (64 * (el / 2) + 32 * c + 16 * (el % 2) + 8 * q) =
          864 + 8 * (8 * (el / 2) + 4 * c + 2 * (el % 2) + q) by omega, hw _ (by omega), hx, hsw _ (by omega)]
      rw [show eOfW (8 * (el / 2) + 4 * c + 2 * (el % 2) + q) = el by unfold eOfW; omega,
        show (8 * (el / 2) + 4 * c + 2 * (el % 2) + q) / 4 % 2 = c by omega,
        show (8 * (el / 2) + 4 * c + 2 * (el % 2) + q) % 2 = q by omega]
    rw [hA 0 (by decide), hA 1 (by decide)]
  · have hx := beq_iff_eq.mp (List.all_eq_true.mp hlin (2 * el + c) (List.mem_range.mpr (by omega)))
    rw [word_keepL (by omega) hf2 (o := 704 + 16 * el + 8 * c)
        (by simp only [avoidL, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]; omega)
        (by omega),
      show 704 + 16 * el + 8 * c = 704 + 8 * (2 * el + c) by omega, hw _ (by omega), hx,
      lin_ev hpre hsb _ _ _ (by omega), show (2 * el + c) / 2 = el by omega, show (2 * el + c) % 2 = c by omega]

end

end

end X86.Pilot.MessageSteps7
