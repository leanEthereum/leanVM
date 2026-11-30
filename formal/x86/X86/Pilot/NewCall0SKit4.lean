module

public import X86.Pilot.NewCall0SKit3

/-!
# `__aggregate_with`'s witness task (`New_call`): FORS's cuts through a walk

A frame walk missing them keeps a word (`word_walk`), the leaves (`lv_walk`), the roots (`rt_walk`), and so `FK` and
`FT` (`fk_walk`, `ft_walk`).
-/

namespace X86.Pilot.NewCall0SKit4

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SKit

@[expose] public section

theorem add_r (x : BitVec 64) (b : Nat) : BinOp.apply .add .W64 x (BitVec.ofNat 64 b) = x + BitVec.ofNat 64 b := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem offLim_sub {o n o' n' : Nat} {lim : List (Nat × Nat × Nat)} (hl : offLim o n lim = true) (h : o ≤ o')
    (h' : o' + n' ≤ o + n) : offLim o' n' lim = true := by
  simp only [offLim, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hl ⊢
  exact ⟨by omega, fun q hq => by have := hl.2 q hq; omega⟩

variable [AllocModel] {m : MachineData}

theorem word_walk (hpre : Pre m) {d d' : DataMem} {lim : List (Nat × Nat × Nat)} (hf : SameOutside d d' (WY m lim))
    {o : Nat} (hl : offLim o 8 lim = true) :
    word d' (SP m + BitVec.ofNat 64 o) = word d (SP m + BitVec.ofNat 64 o) := by
  obtain ⟨g0, -, -, -, -, -, g6⟩ := geo hpre
  simp only [offLim, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hl
  rw [sp_r]
  refine keepW hf (by rw [r_off hpre (by omega)]; omega) fun q ⟨p, hp, h1, h2⟩ => ?_
  have := hl.2 p hp
  rw [r_off hpre (by omega)]
  omega

variable {i : Nat}

theorem ws_walk' (hpre : Pre m) {d d' : DataMem} {lim : List (Nat × Nat × Nat)} (hf : SameOutside d d' (WY m lim))
    {tbl : List (Nat × BitVec 64)} (h : WordsAt d (SP m) tbl) (hl : tbl.all (fun p => offLim p.1 8 lim) = true) :
    WordsAt d' (SP m) tbl := fun p hp => by
  rw [word_walk hpre hf (List.all_eq_true.mp hl p hp)]
  exact h p hp

theorem lv_walk (hpre : Pre m) {d d' : DataMem} {lim : List (Nat × Nat × Nat)} (hf : SameOutside d d' (WY m lim))
    {o : Nat} (hl : offLim o 192 lim = true) (h : LvAt m i d (SP m + BitVec.ofNat 64 o)) :
    LvAt m i d' (SP m + BitVec.ofNat 64 o) := fun c hc => by
  have e : SP m + BitVec.ofNat 64 o + BitVec.ofNat 64 (8 * c) = SP m + BitVec.ofNat 64 (o + 8 * c) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e, word_walk hpre hf (offLim_sub hl (Nat.le_add_right _ _) (by omega)), ← e]
  exact h c hc

omit [AllocModel] in
theorem rt_eq {d d' : DataMem} {a : BitVec 64} {c : Nat}
    (hb : ∀ c' < c, bytesOf d' (a + BitVec.ofNat 64 (16 * c')) 16 = bytesOf d (a + BitVec.ofNat 64 (16 * c')) 16)
    (h : RtAt m i d a c) : RtAt m i d' a c := fun c' hc => (hb c' hc).trans (h c' hc)

theorem rt_walk (hpre : Pre m) {d d' : DataMem} {lim : List (Nat × Nat × Nat)} (hf : SameOutside d d' (WY m lim))
    {o c : Nat} (hc : c ≤ 24) (hl : offLim o 384 lim = true) (h : RtAt m i d (SP m + BitVec.ofNat 64 o) c) :
    RtAt m i d' (SP m + BitVec.ofNat 64 o) c := rt_eq (fun c' hc' => by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact bytes_walk hpre hf (offLim_sub hl (Nat.le_add_right _ _) (by omega))) h

/-- **`FK` through a walk** missing its words and leaves, keeping RBP and R13. -/
theorem fk_walk (hpre : Pre m) {d d' : MachineData} {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d.dmem d'.dmem (WY m lim)) (h : FK m i d)
    (hl : [56, 80, 248, 576].all (fun o => offLim o 8 lim) = true) (hl2 : offLim 584 192 lim = true)
    (rbp : d'.regs.get64 .rbp = d.regs.get64 .rbp) (r13 : d'.regs.get64 .r13 = d.regs.get64 .r13) : FK m i d' :=
  ⟨ws_walk' hpre hf h.ws (by simpa [tF] using hl), lv_walk hpre hf hl2 h.lv, rbp.trans h.rbp, r13.trans h.r13⟩

/-- **`FT` through a walk** missing its words, leaves and roots, keeping its registers. -/
theorem ft_walk (hpre : Pre m) {c : Nat} {d d' : MachineData} {lim : List (Nat × Nat × Nat)}
    (hf : SameOutside d.dmem d'.dmem (WY m lim)) (h : FT m i c d)
    (hl : [56, 80, 248, 576].all (fun o => offLim o 8 lim) = true) (hl2 : offLim 584 192 lim = true)
    (hl3 : offLim 32 16 lim = true) (hl4 : offLim 1216 384 lim = true)
    (rbp : d'.regs.get64 .rbp = d.regs.get64 .rbp) (r13 : d'.regs.get64 .r13 = d.regs.get64 .r13)
    (rbx : d'.regs.get64 .rbx = d.regs.get64 .rbx) (r15 : d'.regs.get64 .r15 = d.regs.get64 .r15) : FT m i c d' :=
  ⟨fk_walk hpre hf h.fk hl hl2 rbp r13, h.lt,
    by rw [bytes_walk hpre hf (offLim_sub hl3 (by decide) (by decide))]; exact h.tr,
    by rw [bytes_walk hpre hf (offLim_sub hl3 (by decide) (by decide))]; exact h.lf,
    rt_walk hpre hf (Nat.le_of_lt h.lt) hl4 h.rt, rbx.trans h.rbx, r15.trans h.r15⟩

end

end X86.Pilot.NewCall0SKit4
