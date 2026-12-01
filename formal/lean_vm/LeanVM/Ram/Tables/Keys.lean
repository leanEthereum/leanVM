module

public import LeanVM.Ram.Dict

/-!
# Tables in one dictionary

Several tables share one dictionary (`Ram.Dict`): the key of `k` in table `t < 256` is
`k <<< 8 ||| t` (`tagKey`, injective: `tagKey_inj`). A table read only through its tag starts
`Fresh`, and a function that writes only other tables keeps it (`KeepsTags`).
-/

namespace LeanVM.Ram

@[expose] public section

/-- The key of `k` in table `t < 256`. -/
def tagKey (t k : ℕ) : ℕ := k <<< 8 ||| t

theorem tagKey_eq {t : ℕ} (ht : t < 256) (k : ℕ) : tagKey t k = k * 256 + t := by
  rw [tagKey, ← Nat.shiftLeft_add_eq_or_of_lt (by simpa using ht), Nat.shiftLeft_eq]

theorem tagKey_inj {t t' k k' : ℕ} (ht : t < 256) (ht' : t' < 256) :
    tagKey t k = tagKey t' k' ↔ t = t' ∧ k = k' := by
  rw [tagKey_eq ht, tagKey_eq ht']
  omega

theorem get_set_ne_tag (d : Dict) {t t' : ℕ} (ht : t < 256) (ht' : t' < 256) (h : t' ≠ t)
    (k k' v : ℕ) : (d.set (tagKey t k) v).get (tagKey t' k') = d.get (tagKey t' k') :=
  Dict.get_set_of_ne _ _ fun hk ↦ h ((tagKey_inj ht' ht).1 hk).1

/-! ## The store's tags

The extractor's dictionary holds the store of the sponge graph in tables `0` to `9`
(`Ram/Tables/SpongeStore.lean`), one per family of keys, one per field of a node, and the store's
size. -/

-- The extractor's dictionary: the store's inputs.
abbrev tagInput : ℕ := 0
-- The extractor's dictionary: the store's outputs.
abbrev tagOutput : ℕ := 1
-- The extractor's dictionary: the store's newest node of a key.
abbrev tagNewest : ℕ := 2
-- The extractor's dictionary: a node's state.
abbrev tagNodeState : ℕ := 3
-- The extractor's dictionary: a node's depth.
abbrev tagNodeDepth : ℕ := 4
-- The extractor's dictionary: a node's parent.
abbrev tagNodeParent : ℕ := 5
-- The extractor's dictionary: a node's block from its parent.
abbrev tagNodeBlock : ℕ := 6
-- The extractor's dictionary: the store's size.
abbrev tagSize : ℕ := 7
-- The extractor's dictionary: the store's first forward answers.
abbrev tagForward : ℕ := 8
-- The extractor's dictionary: the store's index of digests and lengths.
abbrev tagIndex : ℕ := 9

/-! ## The decoder's and the runner's tags -/

-- The decoder's dictionary: the lane table.
abbrev tagLanes : ℕ := 0
-- The decoder's dictionary: the entry map.
abbrev tagEntries : ℕ := 1
-- The extractor's dictionary: the runner's memory address table, after the store's tables.
abbrev tagMem : ℕ := 10
-- The extractor's dictionary: the runner's bytecode address table.
abbrev tagCode : ℕ := 11

/-- Table `t` of `d` is empty. -/
def Fresh (d : Dict) (t : ℕ) : Prop := ∀ k, d.get (tagKey t k) = 0

theorem fresh_empty (t : ℕ) : Fresh Dict.empty t := fun _ ↦ rfl

theorem get_set_tagKey (d : Dict) {t t' : ℕ} (ht : t < 256) (ht' : t' < 256) (k k' v : ℕ) :
    (d.set (tagKey t k) v).get (tagKey t' k') =
      if t' = t ∧ k' = k then v else d.get (tagKey t' k') := by
  rw [Dict.get_set]
  exact if_congr (tagKey_inj ht' ht) rfl rfl

/-- `d'` holds what `d` holds in every table but those of `ts`. -/
def KeepsTags (ts : List ℕ) (d d' : Dict) : Prop :=
  ∀ t < 256, t ∉ ts → ∀ k, d'.get (tagKey t k) = d.get (tagKey t k)

theorem KeepsTags.refl (ts : List ℕ) (d : Dict) : KeepsTags ts d d := fun _ _ _ _ ↦ rfl

theorem KeepsTags.trans {ts : List ℕ} {d d' d'' : Dict} (h : KeepsTags ts d d')
    (h' : KeepsTags ts d' d'') : KeepsTags ts d d'' := fun t ht hn k ↦ (h' t ht hn k).trans (h t ht hn k)

theorem KeepsTags.mono {ts ts' : List ℕ} {d d' : Dict} (h : KeepsTags ts d d') (hs : ts ⊆ ts') :
    KeepsTags ts' d d' := fun t ht hn ↦ h t ht fun hm ↦ hn (hs hm)

theorem KeepsTags.set {ts : List ℕ} {t : ℕ} (ht : t < 256) (hm : t ∈ ts) (d : Dict) (k v : ℕ) :
    KeepsTags ts d (d.set (tagKey t k) v) := fun t' ht' hn k' ↦ by
  rw [get_set_tagKey d ht ht']
  exact ite_eq_right_iff.2 fun h ↦ absurd (h.1 ▸ hm) hn

theorem KeepsTags.fresh {ts : List ℕ} {d d' : Dict} (h : KeepsTags ts d d') {t : ℕ} (ht : t < 256)
    (hn : t ∉ ts) (hf : Fresh d t) : Fresh d' t := fun k ↦ (h t ht hn k).trans (hf k)

end

end LeanVM.Ram
