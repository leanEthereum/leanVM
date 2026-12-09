/-
  LeanVM.Guest.Memory.RetokOwnParts

  An owner from parts with cells apart, and a placed node's own `HeapBuf` cells apart from its callees' at any frame
  pointer.
-/

module

public import LeanVM.Guest.Memory.RetokWin
import LeanVM.Guest.Memory.Alloc
import LeanVM.Parameters.Generator

/-!
# An owner from its parts

`tokOwn_of_parts`: a subtree whose token accesses are those of parts with cells apart, each part's accesses in its
cells, which are `HeapBuf` cells of the subtree, agreeing and reading each cell at most once, is an owner
(`Tree.TokOwn`): a node owning a chain of its records whose callees own theirs, say.

`own_kids_bufAddrs_apart_win`: on a placed node of fewer than `2^64 - 1` words past its block (as
`kids_bufAddrs_pairwise_win`), its own `HeapBuf` cells are apart from its callees'. `ptr_of_nodeAt`: a placed node's
`HeapBuf` pointer is an address.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core

@[expose] public section

variable {P : Core.Program} {tk : FnId → V → Bool} {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **A placed node's `HeapBuf` pointer is an address.** -/
theorem ptr_of_nodeAt {f : FnId} {σ : Val} {bufs : List ℕ} {es : List Ev} {p : ℕ × ℕ}
    (hn : NodeAt cert p f σ bufs es) {d : V} (hd : d ∈ allocDsts es) : ∃ b, σ d = ofK (addressOfIndex b) := by
  have h : σ d ∈ (allocDsts es).map σ := List.mem_map_of_mem hd
  rw [hn.1] at h
  obtain ⟨b, -, hb⟩ := List.mem_map.mp h
  exact ⟨b, hb.symm⟩

/-- **A placed node's own `HeapBuf` cells are words of its `HeapBuf`s.** -/
theorem ownBufAddrs_idx {f : FnId} {σ : Val} {bufs : List ℕ} {es : List Ev} {p : ℕ × ℕ} {A : K}
    (hn : NodeAt cert p f σ bufs es) (h : ownBufAddrs σ bufs es A) :
    ∃ i, A = addressOfIndex i ∧ p.2 ≤ i ∧ i < p.2 + bufs.sum := by
  obtain ⟨q, hq, k, hk, rfl⟩ := h
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hq
  rw [List.getElem?_zip_eq_some] at hj
  obtain ⟨hd, hn'⟩ := hj
  have h1 := congrArg (·[j]?) hn.1
  simp only [List.getElem?_map, hd, Option.map_some] at h1
  obtain ⟨b, hbj, hσ⟩ : ∃ b, (bases p.2 bufs)[j]? = some b ∧ σ q.1 = ofK (addressOfIndex b) := by
    cases hbj : (bases p.2 bufs)[j]? with
    | none => rw [hbj] at h1; cases h1
    | some b => rw [hbj] at h1; exact ⟨b, rfl, Option.some.inj h1⟩
  have hz : (q.2, b) ∈ bufs.zip (bases p.2 bufs) :=
    List.mem_iff_getElem?.mpr ⟨j, List.getElem?_zip_eq_some.mpr ⟨hn', hbj⟩⟩
  have hbz := bases_zip hz
  exact ⟨b + k, by rw [hσ, addr_gpow], by omega, by omega⟩

/-- **A node's own `HeapBuf` cells are apart from its callees'**, on a placed node whose words past its block are at
most the order of `g`. -/
theorem own_kids_bufAddrs_apart_win {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {p : ℕ × ℕ}
    (hp : (Tree.node f σ bufs kids).Placed P fs cert p) (hb : (Tree.node f σ bufs kids).BufsOk P)
    (hpb : p.1 + (Tree.node f σ bufs kids).block fs P.loop ≤ p.2)
    (htot : (Tree.node f σ bufs kids).total fs ≤ 2 ^ 64 - 1 + (Tree.node f σ bufs kids).block fs P.loop) :
    ∀ k ∈ kids, ∀ A, ownBufAddrs σ bufs ((Tree.node f σ bufs kids).events P) A → k.BufAddrs P A → False := by
  intro k hk A hA hkA
  have hbs : bufs.sum + (Tree.node f σ bufs kids).block fs P.loop ≤ (Tree.node f σ bufs kids).total fs := by
    have hlb := lastBlock_le_sum _ (sz_le (fs := fs) (lp := P.loop) kids)
    rw [sum_map_sz] at hlb
    rw [total_node, block_node, nodeBlock]
    split <;> omega
  rw [placed_node] at hp
  rw [Tree.BufsOk] at hb
  rw [block_node] at hpb
  have hl := length_kidPos (fs := fs) (lp := P.loop) p f bufs (kids.map (Tree.sz fs P.loop))
  rw [List.length_map] at hl
  obtain ⟨q, hx⟩ := exists_zip_of_mem (l2 := kidPos fs P.loop p f bufs (kids.map (Tree.sz fs P.loop)))
    (by omega) hk
  obtain ⟨i, rfl, hi1, hi2⟩ := bufAddrs_reg k q (placedKids_zip hp.2 _ hx) (bufsOkKids_mem hb.2 k hk) A hkA
  have hxz : (k.sz fs P.loop, q) ∈ (kids.map (Tree.sz fs P.loop)).zip
      (kidPos fs P.loop p f bufs (kids.map (Tree.sz fs P.loop))) := by
    rw [List.zip_map_left]; exact List.mem_map.mpr ⟨_, hx, rfl⟩
  have hin : InReg (k.sz fs P.loop) q i := Or.inr ⟨hi1, by simpa [Tree.sz] using hi2⟩
  obtain ⟨hout, -, hnb⟩ := (kidPos_regions (sz_le (fs := fs) (lp := P.loop) kids) hpb _ hxz).2 i hin
  have hcur : p.2 + bufs.sum ≤ q.2 := (kidPos_cursor (sz_le (fs := fs) (lp := P.loop) kids) _ hxz).1
  obtain ⟨i', hii, h1, h2⟩ := ownBufAddrs_idx hp.1 hA
  rw [total_node, block_node, ← sum_map_sz (lp := P.loop)] at htot hbs
  unfold InReg at hout
  have hw : p.2 ≤ i ∧ i < p.2 + (2 ^ 64 - 1) := by
    generalize (2 : ℕ) ^ 64 - 1 = B at htot ⊢
    omega
  have hw' : p.2 ≤ i' ∧ i' < p.2 + (2 ^ 64 - 1) := by
    generalize (2 : ℕ) ^ 64 - 1 = B at htot ⊢
    omega
  have : i = i' := gpow_eq_win hii hw hw'
  subst this
  exact hnb ⟨h1, h2⟩

/-- **An owner from parts**: its accesses those of parts with cells apart, each part's accesses in its cells, which
are `HeapBuf` cells of `t`, agreeing and reading each cell at most once. -/
theorem tokOwn_of_parts {t : Tree} (xs : List (List TokAcc × (K → Prop)))
    (hacc : t.accs P tk = (xs.map Prod.fst).flatten)
    (hpw : xs.Pairwise fun x y => ∀ A, x.2 A → y.2 A → False) (hin : ∀ x ∈ xs, ∀ a ∈ x.1, x.2 a.2)
    (hsub : ∀ x ∈ xs, ∀ A, x.2 A → t.BufAddrs P A) (hok : ∀ x ∈ xs, AccsOk [] x.1)
    (hnd : ∀ x ∈ xs, (readAddrs x.1).Nodup) : t.TokOwn P tk := by
  refine ⟨fun a ha => ?_, ?_, ?_⟩
  · rw [hacc] at ha
    obtain ⟨l, hl, ha⟩ := List.mem_flatten.mp ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    exact hsub x hx _ (hin x hx a ha)
  · rw [hacc]
    exact accsOk_nil_iff.mpr fun A => accsAt_flatten (B := Prod.snd) (g := Prod.fst) (Q := AccsOk []) trivial hpw
      hin fun x hx => accsOk_nil_iff.mp (hok x hx) A
  · rw [hacc]
    exact readAddrs_flatten (B := Prod.snd) (g := Prod.fst) hpw hin hnd

end

end LeanVM.Guest.Memory
