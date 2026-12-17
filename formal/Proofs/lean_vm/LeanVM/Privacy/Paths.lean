module

public import LeanVM.Protocol.OpenDecode
import LeanVM.Protocol.WithHashBridge
import Mathlib.Data.List.Chain

/-!
# From the fixed path checks to one native opening

The checks in `doc/zk/recursion/schedule.md` compare neighbouring paths in the
order supplied by the guest. The bit tests enforce that order. Equal positions
determine equal paths, so restoring query order by position preserves duplicates
and their separate batching weights. The decoder in `LeanVM.Protocol.OpenDecode`
then reconstructs the tokens consumed by `Spec.Verifier.Transcript`.
-/

@[expose] public section

namespace LeanVM.Privacy.Paths

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

/-- Two adjacent paths. At each common parent the ordered child digests agree
and the left index bit cannot exceed the right one. Equal indices tie the leaves. -/
def Adjacent (H : Bytes → Digest256) (height : ℕ) (a b : Opening) : Prop :=
  PairAgrees H height a b ∧
    ∀ k < height, a.leafIndex / 2 ^ (k + 1) = b.leafIndex / 2 ^ (k + 1) →
      a.leafIndex / 2 ^ k % 2 ≤ b.leafIndex / 2 ^ k % 2

/-- Checks made on the full paths, in routed order. The index range comes
from the `height` digits used for both the order test and the climb. -/
structure Checked (H : Bytes → Digest256) (root : Digest256)
    (height width row : ℕ) (paths : List Opening) : Prop where
  bound : ∀ o ∈ paths, o.leafIndex < 2 ^ height
  leaf : ∀ o ∈ paths, ∃ words : List K, words.length = row ∧
    o.leaf = List.replicate (width - row) 0 ++ words
  length : ∀ o ∈ paths, o.path.length = height
  climb : ∀ o ∈ paths, climbWithHash (m := Id) H (H (o.leaf.flatMap K.toBytes))
    o.leafIndex o.path = root
  neighbours : paths.IsChain (Adjacent H height)

variable {H : Bytes → Digest256} {root : Digest256} {height width row : ℕ}
  {paths : List Opening}

private theorem adjacent_le {a b : Opening} (ha : a.leafIndex < 2 ^ height)
    (h : Adjacent H height a b) : a.leafIndex ≤ b.leafIndex := by
  have upper (j : ℕ) (hj : j ≤ height) : a.leafIndex / 2 ^ j ≤ b.leafIndex / 2 ^ j := by
    induction hj using Nat.decreasingInduction with
    | self => rw [Nat.div_eq_of_lt ha]; exact Nat.zero_le _
    | of_succ k hk ih =>
      have hd := h.2 k hk
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at ih hd
      omega
  simpa using upper 0 (Nat.zero_le _)

/-- Passing adjacent tests forces nondecreasing order, including ties. -/
theorem Checked.sorted (h : Checked H root height width row paths) :
    paths.Pairwise fun a b ↦ a.leafIndex ≤ b.leafIndex := by
  have hc : (paths.map Opening.leafIndex).IsChain (· ≤ ·) :=
    (List.isChain_map _).mpr (h.neighbours.imp_of_mem_imp fun a _ ha _ hba ↦
      adjacent_le (h.bound a ha) hba)
  exact List.pairwise_map.mp (List.isChain_iff_pairwise.mp hc)

/-- Agreement reaches every pair with a common prefix. -/
theorem Checked.agrees (h : Checked H root height width row paths) :
    ∀ a ∈ paths, ∀ b ∈ paths, PairAgrees H height a b :=
  pairAgrees_of_chain h.sorted (h.neighbours.imp fun _ _ hab ↦ hab.1)

/-- Any occurrence of a duplicate gives the very same leaf and sibling list. -/
theorem Checked.unique (h : Checked H root height width row paths)
    {a b : Opening} (ha : a ∈ paths) (hb : b ∈ paths)
    (he : a.leafIndex = b.leafIndex) : a = b := by
  have hag := h.agrees a ha b hb
  have hp : a.path = b.path := by
    refine List.ext_getElem ((h.length a ha).trans (h.length b hb).symm) fun k hka hkb ↦ ?_
    have hs := hag.2 k (by rwa [← h.length a ha]) (by rw [he])
    unfold leftAt rightAt at hs
    simp only [he, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hka,
      List.getElem?_eq_getElem hkb, Option.getD_some] at hs
    split at hs
    · exact hs.2
    · exact hs.1
  cases a
  cases b
  exact Opening.mk.injEq .. |>.mpr ⟨he, hag.1 he, hp⟩

/-- Recover the full path at an index. The default is unused on a routed list. -/
def atIndex (paths : List Opening) (q : ℕ) : Opening :=
  (paths.find? (·.leafIndex = q)).getD ⟨q, [], []⟩

/-- Every lookup retains its requested index, including the fallback entry. -/
theorem atIndex_index (paths : List Opening) (q : ℕ) :
    (atIndex paths q).leafIndex = q := by
  unfold atIndex
  cases hf : paths.find? (·.leafIndex = q) with
  | none => rfl
  | some a => simpa using List.find?_some hf

/-- A checked opening is the result of the lookup at its own index. -/
theorem Checked.atIndex_eq (h : Checked H root height width row paths)
    {o : Opening} (ho : o ∈ paths) : atIndex paths o.leafIndex = o := by
  unfold atIndex
  cases hf : paths.find? (·.leafIndex = o.leafIndex) with
  | none => exact absurd (List.find?_eq_none.mp hf o ho) (by simp)
  | some a => exact h.unique (List.mem_of_find?_eq_some hf) ho (by simpa using List.find?_some hf)

/-- The decoder restores the original query order and retains all duplicates. -/
def restore (paths : List Opening) (ps : List ℕ) : List Opening := ps.map (atIndex paths)

/-- The decoder returns every requested index in the given order. -/
theorem restore_indices (paths : List Opening) (ps : List ℕ) :
    (restore paths ps).map Opening.leafIndex = ps := by
  have he : Opening.leafIndex ∘ atIndex paths = id := funext (atIndex_index paths)
  rw [restore, List.map_map, he, List.map_id]

/-- Restoring order is a permutation of the supplied full paths. -/
theorem Checked.restore_perm (h : Checked H root height width row paths)
    {ps : List ℕ} (hp : ps.Perm (paths.map Opening.leafIndex)) :
    (restore paths ps).Perm paths := by
  have he : paths.map (atIndex paths ∘ Opening.leafIndex) = paths.map id :=
    List.map_congr_left fun _ ho ↦ h.atIndex_eq ho
  have hr := hp.map (atIndex paths)
  rwa [List.map_map, he, List.map_id] at hr

/-- A permutation of the ordered openings still agrees where paths meet. -/
theorem Checked.phaseAgrees (h : Checked H root height width row paths)
    {phase : List Opening} (hp : phase.Perm paths) : PhaseAgrees H phase := by
  intro o ho o' ho'
  have hm := hp.mem_iff.mp ho
  rw [h.length o hm]
  exact h.agrees o hm o' (hp.mem_iff.mp ho')

/-- The tokens are distinct rows followed by the missing siblings, level by level. -/
def tokens (H : Bytes → Digest256) (root : Digest256) (height row : ℕ)
    (phase : List Opening) : List Bytes :=
  prunedTokens (labelOf H root height phase) (leafOf phase) height row
    (phase.map Opening.leafIndex)

/-- The `pairUp` decoder consumes the reversed list of whole tokens. It returns
the full openings in original query order and preserves every byte before them. -/
theorem Checked.openWithHash_restore (h : Checked H root height width row paths)
    {ps : List ℕ} (hp : ps.Perm (paths.map Opening.leafIndex)) (rest : Bytes) :
    openWithHash (m := Id) H root height width row ps
      (rest ++ (tokens H root height row (restore paths ps)).reverse.flatten) =
        some (restore paths ps, rest) := by
  have hr := h.restore_perm hp
  have hok : ∀ o ∈ restore paths ps,
      openOneWithHash (m := Id) H root height (width - row + row) o.leafIndex o = true := by
    intro o ho
    have hm := hr.mem_iff.mp ho
    obtain ⟨w, hw, he⟩ := h.leaf o hm
    exact (openOneWithHash_id_iff H).mpr
      ⟨by simp [he, hw], h.length o hm, h.climb o hm⟩
  have hopen := openWithHash_prunedOfOpenings H rest hok
    (fun o ho ↦ h.leaf o (hr.mem_iff.mp ho)) (h.phaseAgrees hr)
  rw [restore_indices] at hopen
  exact hopen

/-- The same reconstruction for the actual verifier, for any fixed permutation
function. There is no injectivity hypothesis on its hash. -/
theorem openWith_restore (F : KeccakState → KeccakState)
    (h : Checked (keccak256With (m := Id) F) root height width row paths)
    {ps : List ℕ} (hp : ps.Perm (paths.map Opening.leafIndex)) (rest : Bytes) :
    openWith (m := Id) F root height width row ps
      (rest ++ (tokens (keccak256With (m := Id) F) root height row
        (restore paths ps)).reverse.flatten) = some (restore paths ps, rest) := by
  rw [openWith_eq_withHash]
  exact h.openWithHash_restore hp rest

end LeanVM.Privacy.Paths

end
