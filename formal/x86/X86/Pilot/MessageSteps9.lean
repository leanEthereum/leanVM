module

public import X86.Pilot.MessageSteps8

/-!
# The pool task of `constraints::message_joined`: a pair's product

`mul_unreduced` on two operands of the frame into 864 (`mulcall`); from a pair's head, its rows copied to 448 and
576 and the sum spilled, to the pair's unreduced product at 864 (`gstep`).
-/

namespace X86.Pilot.MessageSteps9

open X86.Sym X86.Code.F.New_call_14 X86.Pilot.MessageWalks X86.Pilot.MessageModel X86.Pilot.MessageSteps
open X86.Pilot.MessageSteps2 X86.Pilot.MessageSteps3 X86.Pilot.MessageSteps5 X86.Pilot.MessageSteps6
open X86.Pilot.MessageSteps7 X86.Pilot.MessageSteps8
open X86.Pilot.MulUnreduced (kar)

@[expose] public section

theorem spill_le : ∀ q < 8, spillO q % 32 = 0 ∧ 704 ≤ spillO q ∧ spillO q + 32 ≤ 1216 ∧
    (spillO q + 32 ≤ 864 ∨ 1120 ≤ spillO q) := by decide

/-- The sum's registers, as the variables `swG` gives. -/
theorem match_vregs [Labels] {E : Env} {d : MachineData} (hv : ∀ q < 8, d.zmms.get512 (ymmR q) = (accV q).eval E) :
    ∀ (l : List Nat), (∀ q ∈ l, q < 8) → ∀ S, Match E S d →
      Match E (l.foldl (fun S q => S.setVReg (ymmR q) (some (accV q))) S) d := by
  intro l
  induction l with
  | nil => exact fun _ _ hm => hm
  | cons q l ih =>
    exact fun hl _ hm => ih (fun q' h => hl q' (List.mem_cons_of_mem _ h)) _
      (hm.withVReg (ymmR q) (hv q (hl q List.mem_cons_self)))

theorem nult_ge [Labels] {E : Env} {x y : Sym} {a c : Nat} (hx : x.eval E = BitVec.ofNat 64 a)
    (hy : y.eval E = BitVec.ofNat 64 c) (ha : a < 2 ^ 64) (hc : c < 2 ^ 64)
    (h : (SBool.not (.cmp .ult .W64 x y)).eval E = true) : c ≤ a := by
  simp only [SBool.eval, CmpOp.apply, low_W64, hx, hy, BitVec.ult, ofN_lt ha, ofN_lt hc, Bool.not_eq_true',
    decide_eq_false_iff_not, Nat.not_lt] at h
  exact h

section
variable [Host]

/-- **`mul_unreduced` on frame operands** at `os` and `orh` into 864: its contract's product and frame. -/
theorem mulcall (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post) {m : MachineData}
    (hpre : Pre m) {i : Nat} {k j : Nat} {env : Env} {st1 : MachineState} (hB1 : Bs m i st1.data)
    (hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 152) {os orh : Nat}
    (e1 : MulUnreduced.selfOf st1.data = G m + BitVec.ofNat 64 os)
    (e2 : MulUnreduced.rhsOf st1.data = G m + BitVec.ofNat 64 orh)
    (e3 : MulUnreduced.outOf st1.data = G m + BitVec.ofNat 64 864) (h1 : 160 ≤ os) (h2 : os + 128 ≤ orh)
    (h3 : orh + 128 ≤ 864 ∨ 1120 ≤ orh) (h4 : orh + 128 ≤ 2144) (h5 : os + 128 ≤ 864) (a1 : os % 32 = 0)
    (a2 : orh % 32 = 0) (hpc1 : Stop.Ok env k st1 (.call mulL j)) {R : MachineState → Prop}
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + j) → rspOf st2.data = G m + BitVec.ofNat 64 160 →
      (∀ el < 8, ∀ c < 2, ∀ q < 2, word st2.data.dmem (G m + BitVec.ofNat 64 (864 + (64 * (el / 2) + 32 * c +
        16 * (el % 2) + 8 * q))) = (kar c (MulUnreduced.aW st1.data el 0) (MulUnreduced.aW st1.data el 1)
          (MulUnreduced.bW st1.data el 0) (MulUnreduced.bW st1.data el 1)).extractLsb' (64 * q) 64) →
      SameOutside st1.data.dmem st2.data.dmem (FrL m [(864, 1120)]) → Saved st1.data st2.data →
      (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st2.data.regs.get64 r = st1.data.regs.get64 r) →
      R st2) :
    Eventually (step1 Host.exe) R st1 := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨hmG, hnG⟩ := mapG hpre hB1.cf.kept
  have eo := g_add hpre (o := os) (by omega)
  have er := g_add hpre (o := orh) (by omega)
  have e864 := g_add hpre (o := 864) (by decide)
  have e152 := g_add hpre (o := 152) (by decide)
  have fp : ∀ o n, o + n ≤ 2144 → 0 < n → Mapped st1.data.dmem (G m + BitVec.ofNat 64 o) n ∧
      NoWrap (G m + BitVec.ofNat 64 o) n := fun o n h h' => frame_part hmG hnG (Kept.refl _) h h'
  have hP : MulUnreduced.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e1]; exact (fp os 128 (by omega) (by decide)).1
    · rw [e1]; exact (fp os 128 (by omega) (by decide)).2
    · rw [e2]; exact (fp orh 128 (by omega) (by decide)).1
    · rw [e2]; exact (fp orh 128 (by omega) (by decide)).2
    · rw [e3]; exact (fp 864 256 (by decide) (by decide)).1
    · rw [e3]; exact (fp 864 256 (by decide) (by decide)).2
    · rw [hsp1]; exact (fp 152 8 (by decide) (by decide)).1
    · rw [hsp1]; exact (fp 152 8 (by decide) (by decide)).2
    · rw [e1, eo]; omega
    · rw [e2, er]; omega
    · rw [e3, e864]; omega
    · rw [e1, e2]; unfold Apart; rw [eo, er]; omega
    · rw [e1, e3]; unfold Apart; rw [eo, e864]; omega
    · rw [e1, hsp1]; unfold Apart; rw [eo, e152]; omega
    · rw [e2, e3]; unfold Apart; rw [er, e864]; omega
    · rw [e2, hsp1]; unfold Apart; rw [er, e152]; omega
    · rw [e3, hsp1]; unfold Apart; rw [e864, e152]; omega
  have hX : ∀ p, InRange (MulUnreduced.outOf st1.data) 256 p → FrL m [(864, 1120)] p := fun p h => by
    rw [e3] at h
    exact frL_of_inRange (by omega) (by decide) h
  refine CallFrame.step hB1.cf hpc1 hmul hP (X := FrL m [(864, 1120)]) (fun d' hq => ⟨hq.2.1.mono hX, hq.2.2⟩)
    (ws_notFr hpre (by decide)) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hwd, hf2', hsv2⟩ := hq
  have hcs : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st2.data.regs.get64 r = st1.data.regs.get64 r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hcs2 _ rfl
  refine cont st2 hpc2 (by rw [rsp_back hsp1 hsp2]) (fun el hel c hc q hq => ?_) (hf2'.mono hX) hsv2 hcs
  have h := hwd el hel c hc q hq
  rwa [e3, BitVec.add_assoc, ← BitVec.ofNat_add] at h

/-- Pair `g`'s rows, from 448 + 16 l + 8 h (row `2 g + 1`) and 576 + 16 l + 8 h (row `2 g + 2`), as the walk copies
them: `lows`', `highs`' or their sum. -/
theorem rowS_ev {m : MachineData} (hpre : Pre m) {i t b e g : Nat} {d : MachineData} (h : SBs m i t b e d)
    (hg : 2 * g + 3 ≤ wd m) {vars : Nat → BitVec 64} {ret : BitVec 64} {r : Nat} (hr : r < 2) {l hh : Nat}
    (hl : l < 8) (hh2 : hh < 2) :
    (rowS e (128 * r + 16 * l + 8 * hh)).eval (Env.ofMachine d [(G m, 2144),
      (lowsP m + BitVec.ofNat 64 (128 * (wd m * b + 2 * g + 1)), 256),
      (highsP m + BitVec.ofNat 64 (128 * (wd m * b + 2 * g + 1)), 256)] vars ret) =
      rowW m e b (2 * g + 1 + r) l hh := by
  obtain ⟨n1, n2, -⟩ := vb_nat hpre h.vb
  have hk : Kept m.dmem d.dmem := h.vb.tk.bs.cf.kept
  have hB := h.vb.tk.bs
  have hi : i ≤ eOf m := Nat.le_of_lt h.vb.tk.lt
  have he := h.e3
  have ln := hpre.lo.nw
  have hn := hpre.hi.nw
  unfold NoWrap at ln hn
  rw [Nat.mul_add_one] at n1 n2
  have eL : (lowsP m + BitVec.ofNat 64 (128 * (wd m * b + 2 * g + 1))).toNat =
      (lowsP m).toNat + 128 * (wd m * b + 2 * g + 1) := toNat_add_ofNat _ _ (by omega)
  have eH : (highsP m + BitVec.ofNat 64 (128 * (wd m * b + 2 * g + 1))).toNat =
      (highsP m).toNat + 128 * (wd m * b + 2 * g + 1) := toNat_add_ofNat _ _ (by omega)
  have hmL := (part_ok hpre.lo.map hpre.lo.nw hk (n := 256) (by rw [eL]; omega) (by rw [eL]; omega)).1
  have hmH := (part_ok hpre.hi.map hpre.hi.nw hk (n := 256) (by rw [eH]; omega) (by rw [eH]; omega)).1
  have ea : ∀ P : BitVec 64, P + BitVec.ofNat 64 (128 * (wd m * b + 2 * g + 1)) +
      BitVec.ofNat 64 (128 * r + 16 * l + 8 * hh) =
      P + BitVec.ofNat 64 (128 * (wd m * b + (2 * g + 1 + r)) + 16 * l + 8 * hh) := fun P => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  have hlo : (Sym.load 1 (128 * r + 16 * l + 8 * hh) 8).eval (Env.ofMachine d [(G m, 2144),
      (lowsP m + BitVec.ofNat 64 (128 * (wd m * b + 2 * g + 1)), 256),
      (highsP m + BitVec.ofNat 64 (128 * (wd m * b + 2 * g + 1)), 256)] vars ret) =
      stW m.dmem (lowsP m) (wd m * b + (2 * g + 1 + r)) l hh := by
    show Env.load _ 1 _ 8 = _
    rw [load_eq (r := 1) rfl hmL (by omega), ea, ro_word hpre hi hB hpre.lo (by omega)]
    rfl
  have hhi : (Sym.load 2 (128 * r + 16 * l + 8 * hh) 8).eval (Env.ofMachine d [(G m, 2144),
      (lowsP m + BitVec.ofNat 64 (128 * (wd m * b + 2 * g + 1)), 256),
      (highsP m + BitVec.ofNat 64 (128 * (wd m * b + 2 * g + 1)), 256)] vars ret) =
      stW m.dmem (highsP m) (wd m * b + (2 * g + 1 + r)) l hh := by
    show Env.load _ 2 _ 8 = _
    rw [load_eq (r := 2) rfl hmH (by omega), ea, ro_word hpre hi hB hpre.hi (by omega)]
    rfl
  obtain rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 := by omega
  · simp only [rowS, rowW, ↓reduceIte]
    exact hlo
  · simp only [rowS, rowW, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    exact hhi
  · simp only [rowS, rowW, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
    rw [ev_xor, hhi, hlo]

end

end

end X86.Pilot.MessageSteps9
