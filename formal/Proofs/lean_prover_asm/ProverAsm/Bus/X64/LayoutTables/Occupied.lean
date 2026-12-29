module

public import ProverAsm.Bus.X64.LayoutTables.ContractFlushes
public import ProverAsm.Bus.X64.LayoutTables.Kit

/-!
# A form's occupancy bounds its height

A leaf is occupied (`occupied_of_leaf`). An occupied tree of height `2` or more has at least `71` entries: the
root's key and two children, each with five keys and six children of five keys (`35` entries each). So an
occupied form of at most `70` terms has height at most `1` (`heights_of_occupied`).
-/

namespace ProverAsm.Bus.X64.LayoutTables

open ProverAsm.Statement.Commit ProverAsm.Model.Layout.Verifier

public section

theorem Node.full_mk {a : BitVec 64} {ks : List (Buf × List Nat × LeanVM.Parameters.E)} {es : List Node} :
    Node.Full (.mk a ks es) ↔ 5 ≤ ks.length ∧ ∀ c ∈ es, c.Full :=
  ⟨fun | .mk _ _ _ h1 h2 => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => .mk _ _ _ h1 h2⟩

theorem occupied_some_mk {a : BitVec 64} {ks : List (Buf × List Nat × LeanVM.Parameters.E)} {es : List Node} :
    Occupied (some (.mk a ks es)) ↔ (es ≠ [] → ks ≠ []) ∧ ∀ c ∈ es, c.Full := Iff.rfl

private theorem weave_len {α : Type} : ∀ (cs : List (List α)) (ks : List α),
    (Node.weave cs ks).length = (cs.map List.length).sum + ks.length
  | c :: cs, k :: ks => by simp [Node.weave, weave_len cs ks]; omega
  | [], ks => by simp [Node.weave]
  | c :: cs, [] => by simp [Node.weave, List.length_flatten]

/-- A node's entry count: its keys' and its children's. -/
theorem entries_length_mk (a : BitVec 64) (ks : List (Buf × List Nat × LeanVM.Parameters.E)) (es : List Node) :
    (Node.mk a ks es).entries.length = (es.map fun c => c.entries.length).sum + ks.length := by
  rw [Node.entries]
  simp [weave_len, Function.comp_def]

private theorem sum_ge {l : List Node} {f : Node → Nat} {b : Nat} (h : ∀ x ∈ l, b ≤ f x) :
    l.length * b ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul]
    have := h x List.mem_cons_self
    have := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    omega

/-- A full subtree has at least five entries. -/
theorem five_le_of_full {c : Node} (hc : c.Full) : 5 ≤ c.entries.length := by
  obtain ⟨a, ks, es⟩ := c
  rw [entries_length_mk]
  have := (Node.full_mk.mp hc).1
  omega

/-- A full internal subtree has at least `35` entries: five keys and six full children. -/
theorem thirtyfive_le {d : DataMem} {h : Nat} {par : Option (BitVec 64 × Nat)} {c : Node} (hn : NodeAt d h par c)
    (hh : 0 < h) (hc : c.Full) : 35 ≤ c.entries.length := by
  obtain ⟨a, ks, es⟩ := c
  rw [NodeAt.eq_def] at hn
  obtain ⟨hk, hes⟩ := Node.full_mk.mp hc
  have hel := (hn.2.2.2.2.2 hh).1
  have hs := sum_ge (f := fun c => c.entries.length) fun x hx => five_le_of_full (hes x hx)
  rw [entries_length_mk]
  rw [hel] at hs
  have : 6 * 5 ≤ (ks.length + 1) * 5 := Nat.mul_le_mul_right 5 (by omega)
  omega

private theorem usize_eq {d : DataMem} {a : BitVec 64} {x y : Nat} (hx : UsizeAt d a x) (hy : UsizeAt d a y) :
    x = y := by
  have e := congrArg BitVec.toNat ((word_of_usizeAt hx).symm.trans (word_of_usizeAt hy))
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at e

/-- **A leaf is occupied.** -/
theorem occupied_of_leaf {d : DataMem} {a : BitVec 64} {f : FormRs} {n : Option Node} (hf : FormAt d a f n)
    (hh : HeightsAt d a 1 0) : Occupied n := by
  match n, hf with
  | none, _ => trivial
  | some (.mk b ks es), ⟨h, _, hh8, _, hn, _⟩ =>
    obtain ⟨h', hh8', hle⟩ := hh 0 Nat.one_pos
    have e : h = h' := usize_eq hh8 hh8'
    rw [NodeAt.eq_def] at hn
    have hes : es = [] := hn.2.2.2.2.1 (by omega)
    subst hes
    exact ⟨fun h => absurd rfl h, fun _ h => absurd h List.not_mem_nil⟩

/-- **An occupied form of at most `70` terms has height at most `1`.** -/
theorem heights_of_occupied {d : DataMem} {a : BitVec 64} {f : FormRs} {t : Node} (hf : FormAt d a f (some t))
    (ho : Occupied (some t)) (hl : f.terms.length ≤ 70) : HeightsAt d a 1 1 := by
  obtain ⟨b, ks, es⟩ := t
  obtain ⟨h, _, hh8, _, hn, he⟩ := hf
  intro i hi
  obtain rfl : i = 0 := by omega
  refine ⟨h, hh8, Nat.not_lt.mp fun h2 => ?_⟩
  obtain ⟨hne, hfull⟩ := occupied_some_mk.mp ho
  rw [NodeAt.eq_def] at hn
  obtain ⟨hel, hch⟩ := hn.2.2.2.2.2 (by omega)
  have hks : ks ≠ [] := hne fun h => by simp [h] at hel
  have hk1 : 1 ≤ ks.length := List.length_pos_iff.mpr hks
  have hs := sum_ge (l := es) (f := fun c => c.entries.length) (b := 35) fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact thirtyfive_le (hch j hj).2 (by omega) (hfull _ hx)
  have hlen := entries_length_mk b ks es
  rw [he] at hlen
  rw [hel] at hs
  have : 2 * 35 ≤ (ks.length + 1) * 35 := Nat.mul_le_mul_right 35 (by omega)
  omega

end

end ProverAsm.Bus.X64.LayoutTables
