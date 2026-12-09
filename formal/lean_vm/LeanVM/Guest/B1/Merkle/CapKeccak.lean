/-
  LeanVM.Guest.B1.Merkle.CapKeccak

  `verify_merkle_cap`'s `KECCAK`s are exact: each a fresh pair hash of the cap's cells.
-/

module

public import LeanVM.Guest.B1.Common.PathKeccak
public import LeanVM.Guest.B1.Merkle.Meaning
public import LeanVM.Guest.B1.Common.Family
public import LeanVM.Guest.B1.Fs.SqueezePointKeccak
import Mathlib.Tactic.IntervalCases

/-!
# `verify_merkle_cap`'s hashes

`verify_merkle_cap__L{D}` (`capBody D`, checked for the seven deployed depths by one kernel
evaluation, `cap_family`) loads the cap's cells `2 .. 2^(D+2) - 1` into the values of the same
numbers, sets the padding constants `N .. N + 3` (`N = 2^(D+2)`), hashes node `1`'s children
`4 .. 7` into `2`, `3`, then for each node `k` of `2 .. 2^D - 1` reads its flag into
`F = N + 4(k - 1)` and, on a nonzero flag, hashes its children `4k .. 4k + 3` into `2k`, `2k + 1`
(`capNode`), on a zero one pins the flags of its children.

`verify_merkle_cap_keccakExact`: on a node whose path holds on a reader `rdm` of the memory and
whose cap is the Merkle tree of its cells (`MeaningVerifyMerkleCap`, the meaning B1 states with
`HashesPair`), each `KECCAK` on the path is `keccakExact_hash2`. Fresh hashes continue no state, so
no token is named.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak

@[expose] public section

/-! ## Walks of atoms and of nodes -/

theorem out_pre_nil : ∀ o : Out, o.pre [] = o
  | .fall _ => rfl
  | .ret _ _ => rfl
  | .stuck => rfl

theorem out_pre_pre (a b : List Ev) : ∀ o : Out, (o.pre a).pre b = o.pre (b ++ a)
  | .fall _ => by simp [Out.pre]
  | .ret _ _ => by simp [Out.pre]
  | .stuck => rfl

/-- A run of atoms then a block. -/
theorem walk_atoms_app (σ : Val) (rest : List Stmt) :
    ∀ as : List Atom, walk σ (as.map .atom ++ rest) = (walk σ rest).pre (as.map Ev.atom)
  | [] => (out_pre_nil _).symm
  | a :: as => by
    rw [List.map_cons, List.cons_append, walk, walk1, walk_atoms_app σ rest as]
    exact out_pre_pre _ _ _

/-! ## The template -/

/-- The first value past the cap's cells: `2^(D+2)`. -/
def capN (D : ℕ) : ℕ := 2 ^ (D + 2)

/-- The padding's last cell. -/
def capC8 : E := word 9223372036854775808 0

/-- The hash of node `k`'s children into its cells, the padding's last cell at `c`. -/
def capHash (D k c : ℕ) : Atom :=
  .keccak [.n (4 * k), .n (4 * k + 1), .n (4 * k + 2), .n (4 * k + 3), .n (capN D), .n (capN D + 1),
    .n (capN D + 1), .n (capN D + 2), .n c] (.n c) [.n (2 * k), .n (2 * k + 1)] 0 (.ofBits { w0 := true, w1 := true })

/-- Node `k`'s flag value. -/
def capF (D k : ℕ) : ℕ := capN D + 4 * (k - 1)

/-- A zero flag's pins of its children's flags. -/
def capZero (D k : ℕ) : List Atom :=
  [.const (.n (capF D k + 1)) (word 0 0), .load (.n (capF D k + 1)) (.n 1) (2 * k),
    .const (.n (capF D k + 2)) (word 0 0), .load (.n (capF D k + 2)) (.n 1) (2 * k + 1)]

/-- A nonzero flag's hash. -/
def capOne (D k : ℕ) : List Atom := [.const (.n (capF D k + 3)) capC8, capHash D k (capF D k + 3)]

/-- Node `k`: its flag read, then the pins or the hash. -/
def capNode (D k : ℕ) : List Stmt :=
  [.atom (.load (.n (capF D k)) (.n 1) k),
    .ite (.n (capF D k)) ((capZero D k).map .atom) ((capOne D k).map .atom)]

/-- The leading atoms: the cap's cells loaded, the padding set, node `1` hashed. -/
def capHead (D : ℕ) : List Atom :=
  (List.range (capN D - 2)).map (fun i ↦ .load (.n (i + 2)) (.n 0) (i + 2)) ++
    [.const (.n (capN D)) (word 1 0), .const (.n (capN D + 1)) (word 0 0), .const (.n (capN D + 2)) (word 0 0),
      .const (.n (capN D + 3)) capC8, capHash D 1 (capN D + 3)]

/-- The returned copies' first value. -/
def capE (D : ℕ) : ℕ := capN D + 4 * (2 ^ D - 1)

/-- The tail: the root copied. -/
def capTail (D : ℕ) : List Atom := [.copy (.n (capE D)) (.n 2), .copy (.n (capE D + 1)) (.n 3)]

/-- `verify_merkle_cap__L{D}`'s body. -/
def capBody (D : ℕ) : List Stmt :=
  (capHead D).map .atom ++ ((List.range (2 ^ D - 2)).flatMap (fun i ↦ capNode D (i + 2)) ++
    ((capTail D).map .atom ++ [.ret [.n (capE D), .n (capE D + 1)]]))

/-- **The deployed `verify_merkle_cap__L{D}` are the template.** -/
theorem cap_family : coreRunB (idxs% «verify_merkle_cap__L» 2 9) (fun i ↦ (merkleCapNames.getD i (0, 0)).1)
    (shapeB [.n 0, .n 1] fun i ↦ capBody (i + 2)) = true := by
  decide +kernel

/-! ## The template's path -/

/-- Node `k`'s events. -/
def capNodeEvs (σ : Val) (D k : ℕ) : List Ev :=
  [.atom (.load (.n (capF D k)) (.n 1) k), .inK (.n (capF D k))] ++
    if σ (.n (capF D k)) = 0 then (capZero D k).map Ev.atom else (capOne D k).map Ev.atom

theorem out_fall_seq (es : List Ev) (o : Out) : (Out.fall es).seq o = o.pre es := rfl

theorem out_pre_fall (a es : List Ev) : (Out.fall es).pre a = .fall (a ++ es) := rfl

theorem out_pre_ret (a es : List Ev) (vs : List V) : (Out.ret es vs).pre a = .ret (a ++ es) vs := rfl

/-- A run of atoms falls through with its atoms. -/
theorem walk_atoms_fall (σ : Val) (as : List Atom) : walk σ (as.map .atom) = .fall (as.map Ev.atom) := by
  have := walk_atoms_app σ [] as
  rw [List.append_nil] at this
  rw [this, show walk σ [] = .fall [] by rw [walk], out_pre_fall, List.append_nil]

theorem walk_capNodes (σ : Val) (D : ℕ) (rest : List Stmt) :
    ∀ ks : List ℕ, walk σ (ks.flatMap (capNode D) ++ rest) = (walk σ rest).pre (ks.flatMap (capNodeEvs σ D))
  | [] => (out_pre_nil _).symm
  | k :: ks => by
    rw [List.flatMap_cons, List.append_assoc, capNode, List.cons_append, List.cons_append, List.nil_append, walk,
      walk1, walk, walk1, walk_capNodes σ D rest ks, List.flatMap_cons, capNodeEvs, out_fall_seq]
    by_cases h : σ (.n (capF D k)) = 0
    · simp only [h, ↓reduceIte]
      rw [walk_atoms_fall, out_pre_fall, out_fall_seq, out_pre_pre, out_pre_pre]
      simp only [List.cons_append, List.nil_append]
    · simp only [h, ↓reduceIte]
      rw [walk_atoms_fall, out_pre_fall, out_fall_seq, out_pre_pre, out_pre_pre]
      simp only [List.cons_append, List.nil_append]

/-- **The template's path**: the head's atoms, each node's events, the tail's atoms. -/
theorem walk_capBody (σ : Val) (D : ℕ) :
    walk σ (capBody D) = .ret ((capHead D).map Ev.atom ++
      ((List.range (2 ^ D - 2)).map (· + 2) |>.flatMap (capNodeEvs σ D)) ++ (capTail D).map Ev.atom)
      [.n (capE D), .n (capE D + 1)] := by
  have hm : (List.range (2 ^ D - 2)).flatMap (fun i ↦ capNode D (i + 2)) =
      ((List.range (2 ^ D - 2)).map (· + 2)).flatMap (capNode D) := by
    rw [List.flatMap_map]
  rw [capBody, walk_atoms_app, hm, walk_capNodes, walk_atoms_app,
    show walk σ [.ret [.n (capE D), .n (capE D + 1)]] = .ret [] [.n (capE D), .n (capE D + 1)] from rfl,
    out_pre_ret, out_pre_ret, out_pre_ret, List.append_nil, List.append_assoc]

/-! ## The node lemma -/

/-- **Node `k`'s hash is exact** when its children's and its own cells are the cap's and it is
a hash of the Merkle tree. -/
theorem capHash_exact {rd : Reader} {σ : Val} {D k c : ℕ} {cell : ℕ → E}
    (hpad : ∀ a ∈ padConsts (.n (capN D)) (.n (capN D + 1)) (.n (capN D + 2)) (.n c), a.Holds rd σ)
    (hc : ∀ j ∈ [4 * k, 4 * k + 1, 4 * k + 2, 4 * k + 3, 2 * k, 2 * k + 1], σ (.n j) = cell j)
    (hh : HashesPair (cell (4 * k)) (cell (4 * k + 1)) (cell (4 * k + 2)) (cell (4 * k + 3)) (cell (2 * k))
      (cell (2 * k + 1))) : KeccakExact rd σ (capHash D k c) := by
  have hm := pair_msgs (l0 := .n (4 * k)) (l1 := .n (4 * k + 1)) (r0 := .n (4 * k + 2)) (r1 := .n (4 * k + 3)) hpad
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hc
  rw [h0, h1, h2, h3] at hm
  refine keccakExact_hash2 hm ?_
  simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, h4, h5]
  exact hh

/-- **A node of the template is exact**: on a path holding on `rdm`, its cap the Merkle tree of
its cells. -/
theorem cap_keccakExact_of {D : ℕ} (hD : 1 ≤ D) {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hb : fn.body = capBody D) {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ fn.body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (hout : MeaningVerifyMerkleCap D rdm [σ (.n 0), σ (.n 1)] (vs.map σ)) :
    KeccakExactAt coreProgram rd f σ := by
  have hw0 := hw
  rw [hb, walk_capBody] at hw0
  obtain ⟨rfl, rfl⟩ := Out.ret.inj hw0
  simp only [MeaningVerifyMerkleCap, MeaningCapWith] at hout
  obtain ⟨cell, fl, hcell, hfl, hhash, -, -⟩ := hout
  have hN : capN D = 4 * 2 ^ D := by rw [capN, pow_add]; ring
  have hhead : ∀ a ∈ capHead D, a.Holds rdm σ := fun a ha ↦
    hes (.atom a) (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem ha)))
  -- The cap's cells.
  have hcells : ∀ j, 2 ≤ j → j < capN D → σ (.n j) = cell j := fun j h2 hj ↦ by
    have hl := hhead (.load (.n j) (.n 0) j) (List.mem_append_left _
      (List.mem_map.mpr ⟨j - 2, List.mem_range.mpr (by omega), by rw [Nat.sub_add_cancel h2]⟩))
    exact loadHolds_unique hl (hcell j h2 (by rw [hN] at hj; rw [pow_add]; omega))
  have hp1 : Atom.Holds rdm σ (.const (.n (capN D)) (word 1 0)) :=
    hhead _ (List.mem_append_right _ List.mem_cons_self)
  have hp2 : Atom.Holds rdm σ (.const (.n (capN D + 1)) (word 0 0)) :=
    hhead _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hp3 : Atom.Holds rdm σ (.const (.n (capN D + 2)) (word 0 0)) :=
    hhead _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hnode : ∀ k c, 1 ≤ k → k < 2 ^ D → Atom.Holds rdm σ (.const (.n c) capC8) → (k = 1 ∨ fl k ≠ 0) →
      KeccakExact rd σ (capHash D k c) := fun k c h1 hk hc8 hfk ↦ by
    refine capHash_exact (cell := cell) (fun a ha ↦ ?_) (fun j hj ↦ ?_) (hhash k h1 hk hfk)
    · simp only [padConsts, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      exacts [hp1, hp2, hp3, hc8]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hcells _ (by omega) (by rw [hN]; omega)
  refine keccakExactAt_of_find hf hw fun a ha hk ↦ ?_
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at ha
  rcases ha with (⟨b, hb', he⟩ | ⟨k, ⟨i, hi, rfl⟩, hk'⟩) | ⟨b, hb', he⟩
  · obtain rfl := Ev.atom.inj he
    simp only [capHead, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hb'
    rcases hb' with ⟨j, -, rfl⟩ | rfl | rfl | rfl | rfl | rfl
    · simp [Atom.isKeccak] at hk
    · simp [Atom.isKeccak] at hk
    · simp [Atom.isKeccak] at hk
    · simp [Atom.isKeccak] at hk
    · simp [Atom.isKeccak] at hk
    · exact hnode 1 _ le_rfl (Nat.one_lt_two_pow (by omega)) (hhead _ (by simp [capHead])) (.inl rfl)
  · -- Node `i + 2`, its flag nonzero.
    have hevs : ∀ e ∈ capNodeEvs σ D (i + 2), e.Holds rdm σ := fun e he ↦
      hes e (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨i + 2, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, he⟩)))
    unfold capNodeEvs at hk' hevs
    split_ifs at hk' hevs with h0
    · simp only [List.mem_append, List.mem_cons, List.mem_map, capZero, List.not_mem_nil, or_false] at hk'
      rcases hk' with (he | he) | ⟨b, hb', he⟩
      · obtain rfl := Ev.atom.inj he; simp [Atom.isKeccak] at hk
      · cases he
      · obtain rfl := Ev.atom.inj he
        rcases hb' with rfl | rfl | rfl | rfl <;> simp [Atom.isKeccak] at hk
    · simp only [List.mem_append, List.mem_cons, List.mem_map, capOne, List.not_mem_nil, or_false] at hk'
      rcases hk' with (he | he) | ⟨b, hb', he⟩
      · obtain rfl := Ev.atom.inj he; simp [Atom.isKeccak] at hk
      · cases he
      · obtain rfl := Ev.atom.inj he
        rcases hb' with rfl | rfl
        · simp [Atom.isKeccak] at hk
        have hld : LoadHolds rdm (σ (.n 1)) (i + 2) (σ (.n (capF D (i + 2)))) := hevs (.atom (.load ..)) (by simp)
        have hfl' := (hfl (i + 2) (by omega) (by omega)).1
        refine hnode (i + 2) _ (by omega) (by omega) (hevs (.atom (.const ..)) (by simp [capOne])) (.inr ?_)
        rw [← loadHolds_unique hld hfl']
        exact h0
  · obtain rfl := Ev.atom.inj he
    simp only [capTail, List.mem_cons, List.not_mem_nil, or_false] at hb'
    rcases hb' with rfl | rfl <;> simp [Atom.isKeccak] at hk

/-- **`verify_merkle_cap`'s `KECCAK`s are exact**, at every deployed cap depth: on a node whose path
holds on a reader `rdm` of the memory, whose cap is the Merkle tree of its cells. -/
theorem verify_merkle_cap_keccakExact {p : FnId × ℕ} (hp : p ∈ merkleCapNames) {fn : Fn}
    (hf : coreProgram.find? p.1 = some fn) {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ fn.body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (hout : MeaningVerifyMerkleCap p.2 rdm [σ (.n 0), σ (.n 1)] (vs.map σ)) :
    KeccakExactAt coreProgram rd p.1 σ := by
  obtain ⟨i, hi, rfl⟩ : ∃ i < 7, merkleCapNames.getD i (0, 0) = p := by
    simp only [merkleCapNames, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, by omega, rfl⟩, ⟨1, by omega, rfl⟩, ⟨2, by omega, rfl⟩, ⟨3, by omega, rfl⟩, ⟨4, by omega, rfl⟩,
      ⟨5, by omega, rfl⟩, ⟨6, by omega, rfl⟩]
  obtain ⟨fn', hf', -, hb⟩ := coreRunB_shape cap_family (i := i) (by simpa using hi)
  rw [hf] at hf'
  obtain rfl := Option.some.inj hf'
  have hD : (merkleCapNames.getD i (0, 0)).2 = i + 2 := by
    interval_cases i <;> rfl
  rw [hD] at hout
  exact cap_keccakExact_of (by omega) hf hb hw hes hout

end
end LeanVM.Guest.B1
