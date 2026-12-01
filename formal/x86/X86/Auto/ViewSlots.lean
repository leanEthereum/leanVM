module

public import X86.Auto.KeepFr
public import X86.Auto.ViewEntry

/-!
# Slots of a heap block

A vector's block holds `n` slots of `w` bytes; slot `i` is the cell `slot b w i`. `slots_ap`: any two slots are apart,
of one block by their indices or of two blocks by the blocks' apartness: one rule for every pair. A 4-byte write into
one half of an 8-byte slot (`movl %r14d, 4(%rdx,%rcx,8)`): `At2H.halves` gives both halves at the leaf as the walk's
terms, `At2H.halfOld` an untouched half as the cut's bytes, `At2H.pairHi` both for a write of the high half.
-/

namespace X86.Auto.V

open X86.Sym X86.Cfg

@[expose] public section

/-- Slot `i` (`w` bytes) of a block at `b`. -/
abbrev slot (b : BitVec 64) (w i : Nat) : Rng := (b + BitVec.ofNat 64 (w * i), w)

theorem slot_end {w n i : Nat} (hi : i < n) : w * i + w ≤ n * w := by
  have := Nat.mul_le_mul_left w hi
  rwa [Nat.mul_succ, Nat.mul_comm w n] at this

/-- A slot inside its block. -/
theorem slot_wi {b : BitVec 64} {w n i : Nat} (hnw : NoWrap b (n * w)) (hi : i < n) (hw : 0 < w) :
    Wi (slot b w i) (b, n * w) :=
  wi_off hnw (slot_end hi) hw

/-- **Two slots apart**: of one block (`b = c`) with distinct indices, or of two blocks apart. -/
theorem slots_ap {b c : BitVec 64} {w n n' i j : Nat} (hnb : NoWrap b (n * w)) (hnc : NoWrap c (n' * w))
    (hi : i < n) (hj : j < n') (h : (b = c ∧ i ≠ j) ∨ Ap (b, n * w) (c, n' * w)) : Ap (slot b w i) (slot c w j) := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · exact .inl rfl
  rcases h with ⟨rfl, hij⟩ | h
  · refine .inr (.inr ?_)
    have e1 := slot_end (w := w) hi
    have e2 := slot_end (w := w) hj
    unfold NoWrap at hnb hnc
    show (b + BitVec.ofNat 64 (w * i)).toNat + w ≤ (b + BitVec.ofNat 64 (w * j)).toNat ∨
      (b + BitVec.ofNat 64 (w * j)).toNat + w ≤ (b + BitVec.ofNat 64 (w * i)).toNat
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have := slot_end (w := w) h
      rw [Nat.mul_comm j w] at this
      omega
    · have := slot_end (w := w) h
      rw [Nat.mul_comm i w] at this
      omega
  · exact ap_wi (slot_wi hnb hi hw) (slot_wi hnc hj hw) h

section
variable [XHostV] {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A : Cut2H}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}

/-- **Both halves of an 8-byte slot at a leaf**, as the walk's terms (`loadSym` decided). -/
theorem At2H.halves (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st'.data)
    {r j sz o : Nat} (hr : A.rs[r]? = some (j, sz)) (ho : o + 8 ≤ sz) {t0 t1 : Sym} (h0 : loadSym S.mem r o 4 = t0)
    (h1 : loadSym S.mem r (o + 4) 4 = t1) :
    wordN st'.data.dmem (g j + BitVec.ofNat 64 o) 4 = t0.eval (A.envAt k g st.data) ∧
      wordN st'.data.dmem (g j + BitVec.ofNat 64 (o + 4)) 4 = t1.eval (A.envAt k g st.data) := by
  have hb : (A.envAt k g st.data).regions[r]? = some (g j, sz) := by
    show (A.regions g)[r]? = _
    rw [Cut.regions_get, hr]
    rfl
  rw [← h0, ← h1]
  exact ⟨wordN_leaf hm hA.wf hb (by omega) (by decide), wordN_leaf hm hA.wf hb (by omega) (by decide)⟩

/-- **Bytes a leaf left as they were** (`loadSym` is the cut's own load, decided): the cut's bytes. -/
theorem At2H.halfOld (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st'.data)
    {r j sz o n : Nat} (hr : A.rs[r]? = some (j, sz)) (hmap : Mapped st.data.dmem (g j) sz) (ho : o + n ≤ sz)
    (hn : n ≤ 8) (h : loadSym S.mem r o n = .load r o n) :
    wordN st'.data.dmem (g j + BitVec.ofNat 64 o) n = wordN st.data.dmem (g j + BitVec.ofNat 64 o) n := by
  have hb : (A.envAt k g st.data).regions[r]? = some (g j, sz) := by
    show (A.regions g)[r]? = _
    rw [Cut.regions_get, hr]
    rfl
  rw [wordN_leaf hm hA.wf hb ho hn, h]
  exact ev_loadN (c := A.toCut) (by rw [Cut.regions_get, hr]; rfl) hmap ho

/-- **A write of a slot's high half**: the low half as at the cut, the high half the walk's term. -/
theorem At2H.pairHi (hA : At2H k m0 fsz O A P g st) (hm : Match (A.envAt k g st.data) S st'.data)
    {r j sz o : Nat} (hr : A.rs[r]? = some (j, sz)) (hmap : Mapped st.data.dmem (g j) sz) (ho : o + 8 ≤ sz)
    (h0 : loadSym S.mem r o 4 = .load r o 4) {t : Sym} (h1 : loadSym S.mem r (o + 4) 4 = t) :
    wordN st'.data.dmem (g j + BitVec.ofNat 64 o) 4 = wordN st.data.dmem (g j + BitVec.ofNat 64 o) 4 ∧
      wordN st'.data.dmem (g j + BitVec.ofNat 64 (o + 4)) 4 = t.eval (A.envAt k g st.data) :=
  ⟨At2H.halfOld hA hm hr hmap (by omega) (by decide) h0, (At2H.halves hA hm hr ho h0 h1).2⟩

end

/-- `Mem::link`'s two slots of one vector (`slotAp2`), by the rule. -/
example {P : BitVec 64} {cap i j : Nat} (hN : NoWrap P (cap * 8)) (hi : i < cap) (hj : j < cap) (hne : i ≠ j) :
    Ap (slot P 8 i) (slot P 8 j) :=
  slots_ap hN hN hi hj (.inl ⟨rfl, hne⟩)

/-- Slots of two vectors whose blocks are apart (`slotAp`), by the rule. -/
example {P Q : BitVec 64} {n n' i j : Nat} (hP : NoWrap P (n * 8)) (hQ : NoWrap Q (n' * 8)) (hi : i < n)
    (hj : j < n') (hb : Ap (P, n * 8) (Q, n' * 8)) : Ap (slot P 8 i) (slot Q 8 j) :=
  slots_ap hP hQ hi hj (.inr hb)

end

end X86.Auto.V
