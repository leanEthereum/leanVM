module

public import ProverAsm.Bus.X64.LayoutTables.Occupied
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Facts

/-!
# `placed`: the accumulated form stays occupied

`placed` adds into one form, `base` moved in, which `add`'s postcondition keeps occupied (`Occupied`). Between the
calls the form is a record on the frame; its bytes and its tree's blocks are left alone or copied. The fact the
cuts carry is `RecOK d a`, of the form at `a`: its height `0` (`base`, a leaf, before any `add`), or some tree
there occupied. A tree is fixed by memory up to occupancy: two trees at one address, one occupied, have the same
key counts and edges (`full_of_nodeAt`, `occ_transfer`), so `RecOK` gives the occupancy of whichever tree a record
names (`RecOK.occ`), and moves with the record's bytes and blocks (`RecOK.move`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Placed

open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Model.Layout.Verifier

@[expose] public section

theorem word_eq {d : DataMem} {a : BitVec 64} {n x y : Nat} (hx : WordAt d a n x) (hy : WordAt d a n y) : x = y :=
  hx.2.symm.trans hy.2

theorem usize_eq {d : DataMem} {a : BitVec 64} {x y : Nat} (hx : UsizeAt d a x) (hy : UsizeAt d a y) : x = y := by
  have e := congrArg BitVec.toNat ((word_of_usizeAt hx).symm.trans (word_of_usizeAt hy))
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at e

theorem addr_eq {d : DataMem} {a x y : BitVec 64} (hx : UsizeAt d a x.toNat) (hy : UsizeAt d a y.toNat) : x = y :=
  BitVec.eq_of_toNat_eq (usize_eq hx hy)

/-- **Two nodes at one address and height have the same key counts and edges**: one full, the other is. -/
theorem full_of_nodeAt {d : DataMem} :
    ∀ (h : Nat) {n n' : Node} {par par' : Option (BitVec 64 × Nat)}, NodeAt d h par n → NodeAt d h par' n' →
      n.addr = n'.addr → n.Full → n'.Full := by
  intro h
  induction h with
  | zero =>
    intro n n' par par' h1 h2 ha hf
    obtain ⟨a, ks, es⟩ := n
    obtain ⟨a', ks', es'⟩ := n'
    rw [NodeAt.eq_def] at h1 h2
    simp only [Node.addr] at ha
    subst ha
    have hk := word_eq h1.2.1 h2.2.1
    have he' : es' = [] := h2.2.2.2.2.1 rfl
    subst he'
    exact Node.full_mk.mpr ⟨hk ▸ (Node.full_mk.mp hf).1, fun _ h => absurd h List.not_mem_nil⟩
  | succ h ih =>
    intro n n' par par' h1 h2 ha hf
    obtain ⟨a, ks, es⟩ := n
    obtain ⟨a', ks', es'⟩ := n'
    rw [NodeAt.eq_def] at h1 h2
    simp only [Node.addr] at ha
    subst ha
    have hk := word_eq h1.2.1 h2.2.1
    obtain ⟨hl, hc⟩ := h1.2.2.2.2.2 (Nat.succ_pos h)
    obtain ⟨hl', hc'⟩ := h2.2.2.2.2.2 (Nat.succ_pos h)
    obtain ⟨hk5, hfull⟩ := Node.full_mk.mp hf
    refine Node.full_mk.mpr ⟨by omega, fun c hc0 => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc0
    have hj0 : j < es.length := by omega
    obtain ⟨hu, hn⟩ := hc j hj0
    obtain ⟨hu', hn'⟩ := hc' j hj
    exact ih hn hn' (addr_eq hu hu') (hfull _ (List.getElem_mem hj0))

/-- **Occupancy carries to any tree at the same address.** -/
theorem occ_transfer {d : DataMem} {a : BitVec 64} {f f' : FormRs} {n : Node} {t : Option Node}
    (hf : FormAt d a f (some n)) (hf' : FormAt d a f' t) (ho : Occupied (some n)) : Occupied t := by
  match t, hf' with
  | none, _ => trivial
  | some n', hf' =>
    obtain ⟨a1, ks, es⟩ := n
    obtain ⟨a2, ks', es'⟩ := n'
    obtain ⟨h, h0, h8, -, hn, -⟩ := hf
    obtain ⟨h', h0', h8', -, hn', -⟩ := hf'
    have eh : h = h' := usize_eq h8 h8'
    subst eh
    have ea : a1 = a2 := addr_eq h0 h0'
    subst ea
    obtain ⟨hne, hfull⟩ := occupied_some_mk.mp ho
    rw [NodeAt.eq_def] at hn hn'
    have hk := word_eq hn.2.1 hn'.2.1
    refine occupied_some_mk.mpr ⟨fun hes' => ?_, fun c hc0 => ?_⟩
    · rcases Nat.eq_zero_or_pos h with rfl | hh
      · exact absurd (hn'.2.2.2.2.1 rfl) hes'
      · have hl := (hn.2.2.2.2.2 hh).1
        have hks : ks ≠ [] := hne fun he => by rw [he] at hl; simp at hl
        intro hks'
        rw [hks', List.length_nil] at hk
        exact hks (List.length_eq_zero_iff.mp hk)
    · rcases Nat.eq_zero_or_pos h with rfl | hh
      · rw [hn'.2.2.2.2.1 rfl] at hc0
        exact absurd hc0 List.not_mem_nil
      · obtain ⟨hl, hc⟩ := hn.2.2.2.2.2 hh
        obtain ⟨hl', hc'⟩ := hn'.2.2.2.2.2 hh
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc0
        have hj0 : j < es.length := by omega
        obtain ⟨hu, hnj⟩ := hc j hj0
        obtain ⟨hu', hnj'⟩ := hc' j hj
        exact full_of_nodeAt (h - 1) hnj hnj' (addr_eq hu hu') (hfull _ (List.getElem_mem hj0))

/-- An occupied tree with no entry is a leaf: its form's height is `0`. -/
theorem height0_of_empty {d : DataMem} {a : BitVec 64} {f : FormRs} {n : Node} (hf : FormAt d a f (some n))
    (ho : Occupied (some n)) (he : f.terms = []) : HeightsAt d a 1 0 := by
  obtain ⟨b, ks, es⟩ := n
  obtain ⟨h, -, h8, -, hn, hent⟩ := hf
  obtain ⟨-, hfull⟩ := occupied_some_mk.mp ho
  have hlen := entries_length_mk b ks es
  rw [hent, he, List.length_nil] at hlen
  have hes : es = [] := by
    cases es with
    | nil => rfl
    | cons c cs =>
      have h5 := five_le_of_full (hfull c List.mem_cons_self)
      simp only [List.map_cons, List.sum_cons] at hlen
      omega
  subst hes
  rw [NodeAt.eq_def] at hn
  have hh : h = 0 := by
    rcases Nat.eq_zero_or_pos h with h0 | hh
    · exact h0
    · have := (hn.2.2.2.2.2 hh).1
      simp at this
  subst hh
  intro i hi
  obtain rfl : i = 0 := by omega
  exact ⟨0, by simpa using h8, le_refl _⟩

/-- **The accumulated form at `a`**: of height `0`, or some tree there is occupied. -/
def RecOK (d : DataMem) (a : BitVec 64) : Prop :=
  HeightsAt d a 1 0 ∨ ∃ f n, FormAt d a f (some n) ∧ Occupied (some n)

/-- **A record's tree is occupied.** -/
theorem RecOK.occ {d : DataMem} {a : BitVec 64} (hr : RecOK d a) {f : FormRs} {t : Option Node}
    (hf : FormAt d a f t) : Occupied t :=
  hr.elim (occupied_of_leaf hf) fun ⟨_, _, h1, h2⟩ => occ_transfer h1 hf h2

/-- **`RecOK` moves with the record**: its bytes copied, its tree's blocks kept. -/
theorem RecOK.move {d d' : DataMem} {a a' : BitVec 64} (hr : RecOK d a) {f : FormRs} {t : Option Node}
    (hf : FormAt d a f t) (hs : Same d d' a a' 24) (hb : Agree d d' (formBlocks t)) : RecOK d' a' := by
  rcases hr with hh | ⟨f0, n0, h0, ho0⟩
  · exact .inl (Tables.HeightsAt.move_one hh hs)
  · match t, hf, hb with
    | some n, hf, hb => exact .inr ⟨f, n, hf.move hs hb, occ_transfer h0 hf ho0⟩
    | none, hf, _ =>
      have hl : f0.terms = [] := by
        obtain ⟨-, -, -, h16, -, he0⟩ := h0
        have := usize_eq h16 hf.2.1
        exact List.length_eq_zero_iff.mp this
      exact .inl (Tables.HeightsAt.move_one (height0_of_empty h0 ho0 hl) hs)

/-- **`RecOK` after an `add`**: the sum's tree occupied, of some terms. -/
theorem RecOK.of_post {d : DataMem} {a : BitVec 64} {f : FormRs} {t : Option Node} (hf : FormAt d a f t)
    (ho : Occupied t) (hne : f.terms ≠ []) : RecOK d a := by
  match t, hf with
  | none, hf => exact absurd hf.2.2 hne
  | some n, hf => exact .inr ⟨f, n, hf, ho⟩

/-- **A form at most `70` terms in a `RecOK` record has height at most `1`.** -/
theorem RecOK.heights {d : DataMem} {a : BitVec 64} (hr : RecOK d a) {f : FormRs} {t : Option Node}
    (hf : FormAt d a f t) (hl : f.terms.length ≤ 70) : HeightsAt d a 1 1 := by
  rcases hr with hh | hr
  · exact fun i hi => by obtain ⟨x, hx, hle⟩ := hh i hi; exact ⟨x, hx, by omega⟩
  · match t, hf with
    | some n, hf => exact heights_of_occupied hf (hr.elim fun _ ⟨_, h1, h2⟩ => occ_transfer h1 hf h2) hl
    | none, hf =>
      obtain ⟨f0, n0, h0, ho0⟩ := hr
      have hl0 : f0.terms = [] := by
        obtain ⟨-, -, -, h16, -, -⟩ := h0
        exact List.length_eq_zero_iff.mp (usize_eq h16 hf.2.1)
      exact fun i hi => by
        obtain ⟨x, hx, hle⟩ := height0_of_empty h0 ho0 hl0 i hi
        exact ⟨x, hx, by omega⟩

end

end ProverAsm.Bus.X64.LayoutTables.Placed
