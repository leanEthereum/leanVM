module

public import X86.Pilot.EqTableSerialEntry

/-!
# `multilinear::eq_table_serial`: the header and `eq[0] = 1`, then the return (`n = 0`) or the first outer head
-/

namespace X86.Pilot.EqTableSerial

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Multilinear_eq_table_serial_5b3c2f89
open X86.Pilot.LayerMulAdd (tV tVal tV_val)
open X86.Pilot.VecLanes (G0 G1)
open X86.Pilot.FromElemUsize (zero_test word_zero)

@[expose] public section

/-- The bytes a point past `calloc` may have changed. -/
def Xc [AllocModel] (m : MachineData) (q a : BitVec 64) : Prop :=
  InRange (outOf m) 24 a ∨ InRange q (szOf m) a ∨ InRange base size a ∨ InRange (W 48 m) (stack + 48) a

theorem eqT_zero (r : Nat → El) (j : Nat) : eqT r 0 j = if j = 0 then (BitVec.ofNat 64 1, 0) else (0, 0) := rfl

theorem len_pos (m : MachineData) : 1 ≤ lenOf m := Nat.one_le_two_pow

section
variable [XHostV] [AllocModel]

/-- **A word kept**: a range of the entry's memory apart from the output, the registry and the stack keeps its words
through a frame `Xc` past `calloc`. -/
theorem keepC {m : MachineData} (hpre : Pre m) {q : BitVec 64} {d1 : DataMem} (hF : Fresh m.dmem d1 q (szOf m))
    {d : DataMem} (hf : SameOutside m.dmem d (Xc m q)) {a : BitVec 64} {L : Nat} (hm : Mapped m.dmem a L)
    (hn : NoWrap a L) (hg : Apart a L base size) (hw : Apart a L (W 48 m) (stack + 56)) (ho : Apart a L (outOf m) 24)
    {o : Nat} (h8 : o + 8 ≤ L) : word d (a + BitVec.ofNat 64 o) = word m.dmem (a + BitVec.ofNat 64 o) := by
  refine hf.word fun j hj => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rintro (h | h | h | h)
  · exact not_inRange_of_apart ho hn hpre.oNw (by omega) h
  · exact RustAlloc.not_fresh hF (hm _ (by omega)) h
  · exact not_inRange_of_apart hg hn base_nw (by omega) h
  · exact not_inRange_of_apart (hw.mono (Nat.le_refl _) (by omega)) hn (hpre.stk.wNw.mono (by omega)) (by omega) h

/-- The table's words at the head of the walks. -/
theorem tWords {m : MachineData} (hpre : Pre m) {q : BitVec 64} {d1 : DataMem} (hF : Fresh m.dmem d1 q (szOf m))
    {d : DataMem} (hf : SameOutside m.dmem d (Xc m q)) :
    word d T = BitVec.ofNat 64 G0 ∧ word d (T + BitVec.ofNat 64 8) = BitVec.ofNat 64 G1 := by
  have e0 := keepC hpre hF hf hpre.tMap hpre.tNw hpre.tG hpre.tW hpre.tO (o := 0) (by decide)
  have e8 := keepC hpre hF hf hpre.tMap hpre.tNw hpre.tG hpre.tW hpre.tO (o := 8) (by decide)
  rw [BitVec.add_zero] at e0
  exact ⟨e0.trans hpre.t0, e8.trans hpre.t1⟩

/-- What `wB`'s leaves leave: the header, `eq[0] = 1` and the rest zero, the block, the frame. -/
theorem afterB {k : Nat} {m : MachineData} (hpre : Pre m) {q : BitVec 64} {st : MachineState} (hA : AtB k m q st)
    (hwf : (EB m st.data q).WF) {S : SState} {st' : MachineState} (hm' : Match (EB m st.data q) S st'.data)
    (hS : hdr S = true) :
    Fresh m.dmem st'.data.dmem q (szOf m) ∧ Adds m.dmem st'.data.dmem q (szOf m) ∧
      word st'.data.dmem (outOf m) = BitVec.ofNat 64 (lenOf m) ∧
      word st'.data.dmem (outOf m + BitVec.ofNat 64 8) = q ∧
      word st'.data.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (lenOf m) ∧
      SameOutside m.dmem st'.data.dmem (Xc m q) ∧ TblAt st'.data.dmem q (eqT (rV m) 0) (lenOf m) ∧
      CallFrame m (R 48 m) (ws m) st'.data := by
  obtain ⟨hRm, hRn, hRG, aRo, aRr, aRt⟩ := hpre.geo
  have hF := hA.fresh
  have hFn := hF.1
  have hsz : 16 ≤ szOf m := by have := len_pos m; unfold szOf; omega
  have aRq : Apart q (szOf m) (R 48 m) 56 := AllocZeroed.fresh_apart hF (by omega) hRm (by decide) hRn
  have aOq : Apart q (szOf m) (outOf m) 24 := AllocZeroed.fresh_apart hF (by omega) hpre.oMap (by decide) hpre.oNw
  have hGq : Apart q (szOf m) base size := hF.2.2.2
  unfold NoWrap at hFn
  unfold hdr at hS
  ok_split hS with s0 s8 s16 s2 sww srg
  have hf : SameOutside st.data.dmem st'.data.dmem (fun a => InRange (outOf m) 24 a ∨ InRange q 8 a) :=
    (hm'.sameOutside_within hwf sww).mono fun a ⟨pr, hpr, b, sz, hb, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with rfl | rfl
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        dsimp only at h1 h2
        exact .inl ((inRange_iff hpre.oNw).mpr ⟨by omega, by omega⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        dsimp only at h1 h2
        exact .inr ((inRange_iff (hF.1.mono (by omega))).mpr ⟨by omega, by omega⟩)
  have hk' := hm'.kept hwf
  have hlv : ∀ a, live st'.data.dmem a = live st.data.dmem a := live_eq hf fun j hj h => by
    rcases h with h | h
    · exact not_inRange_of_apart hpre.oG.symm base_nw hpre.oNw hj h
    · exact not_inRange_of_apart (hGq.symm.mono (Nat.le_refl _) (by omega)) base_nw (hF.1.mono (by omega)) hj h
  have hW1 : ∀ o, o + 8 ≤ 24 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
      (loadSym S.mem 1 o 8).eval (EB m st.data q) := fun o ho =>
    hm'.word hwf (r := 1) (sz := 24) (by rw [srg]; rfl) rfl ho
  have hlen : BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (st.data.regs.get64 .r12) = BitVec.ofNat 64 (lenOf m) := by
    have h58 := hpre.n58
    rw [show st.data.regs.get64 .r12 = m.regs.get64 .rdx from hA.r12, shlR _ _ (Nat.lt_of_le_of_lt h58 (by decide))]
    rw [show (BitVec.ofNat 64 1).toNat = 1 from rfl, Nat.one_mul]
    rfl
  have hz : ∀ j, 8 ≤ j → j + 8 ≤ szOf m → word st'.data.dmem (q + BitVec.ofNat 64 j) = 0 := by
    intro j h1 h2
    rw [hf.word fun i hi => ?_]
    · refine word_zero (hF.2.2.1.shift (o := j) (by omega)) fun i hi => ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hA.zero _ (by omega)
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rintro (h | h)
      · exact not_inRange_of_apart (i := j + i) aOq hF.1 hpre.oNw (by omega) h
      · rw [inRange_iff (hF.1.mono (by omega)), toNat_add_ofNat _ _ (by omega)] at h
        omega
  refine ⟨⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk', hF.2.2.2⟩,
    ⟨by rw [hlv]; exact hA.adds.1, fun a ha => (hlv a).trans (hA.adds.2 a ha), hA.adds.3⟩, ?_, ?_, ?_,
    (hA.frame.trans hf).mono fun a ha => ?_, fun j hj => ?_,
    hA.cf.walk hm' hwf sww (r := 0) (sz := 56) rfl rfl fun qq hq hne b sz' hbq => ?_⟩
  · have h := hW1 0 (by decide)
    rw [BitVec.add_zero] at h
    rw [h, s0]
    exact hlen
  · rw [hW1 8 (by decide), s8]
    exact hA.rax
  · rw [hW1 16 (by decide), s16]
    exact hlen
  · rcases ha with (ha | ha | ha) | (ha | ha)
    · exact .inr (.inl ha)
    · exact .inr (.inr (.inl ha))
    · exact .inr (.inr (.inr ha))
    · exact .inl ha
    · have := (inRange_iff (hF.1.mono (by omega : 8 ≤ szOf m))).mp ha
      exact .inr (.inl ((inRange_iff hF.1).mpr (by omega)))
  · rw [eqT_zero]
    by_cases h0 : j = 0
    · subst h0
      simp only [↓reduceIte, Nat.mul_zero, BitVec.add_zero]
      refine ⟨?_, hz 8 (by decide) (by omega)⟩
      have e := hm'.word hwf (r := 2) (sz := 16) (o := 0) (by rw [srg]; rfl) rfl (by decide)
      rw [BitVec.add_zero, s2] at e
      exact e
    · simp only [h0, ↓reduceIte]
      have hl : 16 * j + 16 ≤ szOf m := by unfold szOf; omega
      refine ⟨by rw [hz (16 * j) (by omega) (by omega)], ?_⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, hz (16 * j + 8) (by omega) (by omega)]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · cases hbq
      exact aRo.symm
    · cases hbq
      show Apart q 8 (R 48 m) 56
      exact aRq.mono (by omega) (Nat.le_refl _)

omit [XHostV] [AllocModel] in
/-- The pushed registers' words, as the frame keeps them. -/
theorem popsW {m d : MachineData} (hcf : CallFrame m (R 48 m) (ws m) d) :
    ∀ p ∈ pops, p.2 + 8 ≤ 56 ∧ word d.dmem (R 48 m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1 := by
  intro p hp
  simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨by decide, hcf.word_at (by simp [ws])⟩

omit [XHostV] [AllocModel] in
/-- The callee-saved registers not pushed. -/
theorem keep_cs {m d : MachineData} (h : ∀ r ∈ [Reg64.rbp, .r13], reg d r = reg m r) :
    ∀ q, calleeSaved q = true → q ∉ pops.map Prod.fst → d.regs.get64 q = m.regs.get64 q := by
  intro q hq hn
  have := calleeSaved_mem hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd (by simp [pops]) hn
  · exact h _ (by simp)
  · exact absurd (by simp [pops]) hn
  · exact h _ (by simp)
  · exact absurd (by simp [pops]) hn
  · exact absurd (by simp [pops]) hn

end

end

end X86.Pilot.EqTableSerial
