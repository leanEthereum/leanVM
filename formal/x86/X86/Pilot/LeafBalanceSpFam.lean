module

public import X86.Pilot.DispatchView
public import X86.Pilot.Filled16

/-!
# `parallel::filled` in `Layer::pass`: the dispatch of `New_call_22`

The closure at `c` holds the value's address `v` and the output block `p`; range `s..e` writes the 16-byte slots
`s..e` of `p`. `famF`: the family (no stack below the return address, nothing to state of the values: the spare
buffers are written before they are read). `FA d c v p`: what the caller knows at the dispatch entry `d`; `preF`:
`dispatch`'s precondition from it.
-/

namespace X86.Pilot.LeafBalanceSpFam

open X86 X86.Sym X86.Pilot.DispatchKit
open X86.End (stackWin)

@[expose] public section

/-- **The `filled` task family.** -/
def famF : Family where
  S := 0
  ro := fun d q => InRange (dataOf d) 16 q ∨ InRange (word d.dmem (dataOf d)) 16 q
  out := fun d s e q => InRange (word d.dmem (dataOf d + BitVec.ofNat 64 8) + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) q
  post := fun _ _ _ _ _ => True

/-- **At the dispatch entry**: the closure, the value and the block mapped, the block apart from both. -/
structure FA (d : MachineData) (c v p : BitVec 64) : Prop where
  dat : dataOf d = c
  wv : word d.dmem c = v
  wp : word d.dmem (c + BitVec.ofNat 64 8) = p
  cM : Mapped d.dmem c 16
  cN : NoWrap c 16
  vM : Mapped d.dmem v 16
  vN : NoWrap v 16
  pM : Mapped d.dmem p (16 * nOf d)
  pN : NoWrap p (16 * nOf d)
  pc : Apart p (16 * nOf d) c 16
  pv : Apart p (16 * nOf d) v 16

section
variable {d m1 : MachineData} {c v p : BitVec 64} {s e : Nat}

theorem out_eq (h : FA d c v p) (q : BitVec 64) :
    famF.out d s e q ↔ InRange (p + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) q := by
  show InRange (word d.dmem (dataOf d + BitVec.ofNat 64 8) + _) _ q ↔ _
  rw [h.dat, h.wp]

theorem ro_eq (h : FA d c v p) (q : BitVec 64) : famF.ro d q ↔ InRange c 16 q ∨ InRange v 16 q := by
  show InRange (dataOf d) 16 q ∨ InRange (word d.dmem (dataOf d)) 16 q ↔ _
  rw [h.dat, h.wv]

/-- A range's slots as numbers. -/
theorem out_nat (h : FA d c v p) (hs : s < e) (he : e ≤ nOf d) :
    NoWrap (p + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) ∧
      (p + BitVec.ofNat 64 (16 * s)).toNat = p.toNat + 16 * s := by
  have hN := h.pN
  have e1 : (p + BitVec.ofNat 64 (16 * s)).toNat = p.toNat + 16 * s := frame_nat hN (by omega)
  unfold NoWrap at hN ⊢
  exact ⟨by rw [e1]; omega, e1⟩

theorem out_iff (h : FA d c v p) (hs : s < e) (he : e ≤ nOf d) (q : BitVec 64) :
    InRange (p + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) q ↔ p.toNat + 16 * s ≤ q.toNat ∧
      q.toNat < p.toNat + 16 * e := by
  obtain ⟨hN, e1⟩ := out_nat h hs he
  rw [inRange_iff hN, e1]
  omega

theorem out_sub (h : FA d c v p) (hs : s < e) (he : e ≤ nOf d) {q : BitVec 64}
    (hq : InRange (p + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) q) : InRange p (16 * nOf d) q := by
  rw [out_iff h hs he] at hq
  rw [inRange_iff h.pN]
  omega

section
variable [XHostV]

omit [XHostV] in
/-- **The task's precondition** at every range's entry. -/
theorem pre_of (h : FA d c v p) (hi : TaskIn famF d s e m1) (hs : s < e) (he : e ≤ nOf d) : Filled16.Pre m1 := by
  obtain ⟨hN, e1⟩ := out_nat h hs he
  have hst := hi.stack
  obtain ⟨-, k2, kmap⟩ := hst
  have hw0 : stackWin famF.S m1 = rspOf m1 := by
    show rspOf m1 - BitVec.ofNat 64 0 = rspOf m1
    simp
  have kmap' : Mapped m1.dmem (rspOf m1) 8 := by
    have := kmap
    rw [show rspOf m1 - BitVec.ofNat 64 famF.S = stackWin famF.S m1 from rfl, hw0] at this
    exact this
  have hdi : m1.regs.get64 .rdi = c := hi.data.trans h.dat
  have agC : ∀ q, InRange c 16 q → m1.dmem.get? q = d.dmem.get? q := fun q hq =>
    hi.shared q (.inl ((ro_eq h q).mpr (.inl hq)))
  have agV : ∀ q, InRange v 16 q → m1.dmem.get? q = d.dmem.get? q := fun q hq =>
    hi.shared q (.inl ((ro_eq h q).mpr (.inr hq)))
  have hcell : Filled16.cellOf m1 = v := by
    unfold Filled16.cellOf
    rw [hdi, ← h.wv]
    have := word_of_agree (o := 0) h.cN (by decide) agC
    simpa only [BitVec.add_zero] using this
  have hbase : Filled16.baseOf m1 = p := by
    unfold Filled16.baseOf
    rw [hdi, ← h.wp]
    exact word_of_agree (o := 8) h.cN (by decide) agC
  have hsO : Filled16.sOf m1 = s := by
    unfold Filled16.sOf
    rw [show m1.regs.get64 .rsi = BitVec.ofNat 64 s from hi.start, BitVec.toNat_ofNat]
    have := h.pN
    unfold NoWrap at this
    show s % 2 ^ 64 = s
    omega
  have heO : Filled16.eOf m1 = e := by
    unfold Filled16.eOf
    rw [show m1.regs.get64 .rdx = BitVec.ofNat 64 e from hi.stop, BitVec.toNat_ofNat]
    have := h.pN
    unfold NoWrap at this
    show e % 2 ^ 64 = e
    omega
  have hout : Filled16.outOf m1 = p + BitVec.ofNat 64 (16 * s) := by
    unfold Filled16.outOf; rw [hbase, hsO]
  have hn : 16 * (Filled16.eOf m1 - Filled16.sOf m1) = 16 * (e - s) := by rw [hsO, heO]
  have kA : ∀ (a : BitVec 64) (n : Nat), 0 < n → (∀ q, InRange a n q → famF.ro d q ∨ famF.out d s e q) →
      Apart a n (rspOf m1) 8 := fun a n hn0 hin =>
    apart_of_notIn hn0 (by decide) fun q hq hk => hi.apart q (by rw [hw0]; exact hk) (hin q hq)
  have oM : Mapped d.dmem (p + BitVec.ofNat 64 (16 * s)) (16 * (e - s)) := fun i hi' => by
    have := h.pM (16 * s + i) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨kmap', by unfold NoWrap; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdi]; exact mapped_of_agree h.cM h.cN agC
  · rw [hdi]; exact h.cN
  · rw [hcell]; exact mapped_of_agree h.vM h.vN agV
  · rw [hcell]; exact h.vN
  · rw [hdi]; exact kA _ _ (by decide) fun q hq => .inl ((ro_eq h q).mpr (.inl hq))
  · rw [hcell]; exact kA _ _ (by decide) fun q hq => .inl ((ro_eq h q).mpr (.inr hq))
  · rw [hout, hn]
    exact mapped_of_agree oM hN fun q hq => hi.shared q (.inr ((out_eq h q).mpr hq))
  · rw [hout, hn]; exact hN
  · rw [hout, hn]; exact kA _ _ (by omega) fun q hq => .inr ((out_eq h q).mpr hq)
  · rw [hout, hn, hcell]
    exact frame_apart_out (o := 16 * s) (k := 16 * (e - s)) h.pv h.pN (by omega) (by omega)

omit [XHostV] in
/-- **The task's return** in the family. -/
theorem out_of (h : FA d c v p) (hi : TaskIn famF d s e m1) (hs : s < e) (he : e ≤ nOf d) {m1' : MachineData}
    (hq : Filled16.Post m1 m1') : TaskOut famF d s e m1 m1' := by
  have hdi : m1.regs.get64 .rdi = c := hi.data.trans h.dat
  have agC : ∀ q, InRange c 16 q → m1.dmem.get? q = d.dmem.get? q := fun q hq =>
    hi.shared q (.inl ((ro_eq h q).mpr (.inl hq)))
  have hbase : Filled16.baseOf m1 = p := by
    unfold Filled16.baseOf
    rw [hdi, ← h.wp]
    exact word_of_agree (o := 8) h.cN (by decide) agC
  have hsO : Filled16.sOf m1 = s := by
    unfold Filled16.sOf
    rw [show m1.regs.get64 .rsi = BitVec.ofNat 64 s from hi.start, BitVec.toNat_ofNat]
    have := h.pN
    unfold NoWrap at this
    show s % 2 ^ 64 = s
    omega
  have heO : Filled16.eOf m1 = e := by
    unfold Filled16.eOf
    rw [show m1.regs.get64 .rdx = BitVec.ofNat 64 e from hi.stop, BitVec.toNat_ofNat]
    have := h.pN
    unfold NoWrap at this
    show e % 2 ^ 64 = e
    omega
  obtain ⟨-, hf, hsv⟩ := hq
  refine ⟨trivial, hf.mono fun q hq => .inl ((out_eq h q).mpr ?_), hsv⟩
  unfold Filled16.outOf at hq
  rwa [hbase, hsO, heO] at hq

/-- **`dispatch`'s precondition** for the `filled` tasks. -/
theorem preF {D : Nat} (h : FA d c v p) (hT : Spec (callOf d) Filled16.Pre Filled16.Post) (hst : StackOk d (D + 0))
    (hal : (rspOf d).toNat % 16 = 8) (hdf : d.df = false)
    (hw : ∀ q, InRange (stackWin (D + 0) d) (D + 0 + 8) q →
      ¬InRange c 16 q ∧ ¬InRange v 16 q ∧ ¬InRange p (16 * nOf d) q) : DispatchKit.Pre D famF d := by
  have hpc := h.pc
  have hpv := h.pv
  refine ⟨hst, hal, hdf, fun q hq hx => ?_, fun s e q hs he hq => ?_, fun s1 e1 s2 e2 q h1 h2 h3 h4 hq1 hq2 => ?_,
    tasks_of hT (fun _ _ _ hs he hi => pre_of h hi hs he) fun _ _ _ _ hs he hi hq => out_of h hi hs he hq⟩
  · obtain ⟨w1, w2, w3⟩ := hw q hq
    rcases hx with hx | hx
    · rcases (ro_eq h q).mp hx with hx | hx
      · exact w1 hx
      · exact w2 hx
    · rw [out_eq h q] at hx
      exact w3 (by simpa using hx)
  · rw [out_eq h q] at hq
    have hp := out_sub h hs he hq
    refine ⟨(out_eq h q).mpr (by simpa using hp), fun hx => ?_⟩
    unfold Apart at hpc hpv
    rw [inRange_iff h.pN] at hp
    rcases (ro_eq h q).mp hx with hx | hx
    · rw [inRange_iff h.cN] at hx; omega
    · rw [inRange_iff h.vN] at hx; omega
  · rw [out_eq h q, out_iff h h1 (by omega)] at hq1
    rw [out_eq h q, out_iff h h3 h4] at hq2
    omega

end

end

end

end X86.Pilot.LeafBalanceSpFam
