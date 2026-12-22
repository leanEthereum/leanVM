module

public import LeanVM.Ram.Price.Extractor.LinkTranscript
public import LeanVM.Ram.Price.Extractor.LinkParts
public import LeanVM.Ram.Extractor.CompiledEntry
import LeanVM.Ram.Price.Extractor.LinkKeys
import LeanVM.Ram.Price.Extractor.LinkKit

/-!
# Compiled prices: the transcript's replay with its `F` answers booked

`replayF0D` (`Protocol/Extraction/AS/Fast/ExtractL.lean`): per query the booking test (`booksD`:
two keys read, the capacity's newest path's state read, its block's padding, `unpadLenP`), the
answer set in `tagFwd`, the replay's step (`replayStepD_price_le`):

* **`replayF0D_price_le`**: `104000` a query;
* `vals_replayF0D`, `replayF0D_paths_le`: the values and the paths' count;
* `pathsOK_preIndexD_of_wf`, `preOK_preIndexD_of_fresh`: after the preimage index on the
  replayed dictionary, what its lookups' price reads (`preimageInD_price_le`).
-/

namespace LeanVM.Ram.Price.Ext.Tr

set_option exponentiation.threshold 2048

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Auto LeanVM.Ram.Auto.LeanVM.Ram
open LeanVM.Ram.Auto.LeanVM.Extraction.AS.Direct LeanVM.Ram.Extractor
open LeanVM.Semantics LeanVM.Protocol LeanVM.Extraction.AS.Direct Common
open LeanVM.Protocol.KeccakHash (rate)

public section

variable {d : Dict} {m : ℕ}

/-- `booksD d x`: the input's and the capacity's keys read, the newest path's state read, the
block's padding. -/
theorem booksD_price_le (hv : Vals d m) (hm : m < 2 ^ 188) (x : KeccakState) :
    booksD.c0.price d x ≤ 34000 := by
  have := packLanes_state_le x
  have := stateKey_le tagIn (by native_decide) x
  have := capKey_price_le x
  have := capTag_le x
  have hc := hv.tag (t := tagCap) (by native_decide) (by native_decide) (by native_decide) (capKey x)
  have := hv.tag (t := tagIn) (by native_decide) (by native_decide) (by native_decide) (packState x)
  have := op_eq_le (k := 3) (a := d.get (tagKey tagIn (packState x))) (b := 0) (by omega)
    (by omega) (by positivity)
  have := op_eq_le (k := 3) (a := d.get (tagKey tagCap (capKey x))) (b := 0) (by omega)
    (by omega) (by positivity)
  have := op_le_lin (o := .truncatedSubtract) (k := 3) (a := d.get (tagKey tagCap (capKey x)))
    (b := 1) (by omega) (by omega) (by norm_num) (by simp)
  have hj : d.get (tagKey tagCap (capKey x)) - 1 < 2 ^ 188 := by omega
  have := nodeKey_price_le hj (f := 0) (by omega)
  have := dictGet_node_le hj (f := 0) (by omega)
  have := unpadLenP_price_le (hv.nodeState (d.get (tagKey tagCap (capKey x)) - 1) (f := 0)
    (by omega)) (packState_lt x)
  rw [booksD.c0.price_eq]
  rcases unpadLenP (d.get (nodeKey (d.get (tagKey tagCap (capKey x)) - 1) 0)) (packState x) <;>
    (dsimp only; split_ifs <;> kit_omega [tr_atoms])

/-- `f0StepD d q`: the booking test, then the answer packed and set. -/
theorem f0StepD_price_le (hv : Vals d m) (hm : m < 2 ^ 188)
    (q : PermutationQuery KeccakState × KeccakState) : f0StepD.c0.price d q ≤ 49500 := by
  obtain ⟨q, y⟩ := q
  rw [f0StepD.c0.price_eq]
  cases q with
  | inverse x => dsimp only; kit_omega [tr_atoms]
  | forward x =>
    dsimp only
    have := booksD_price_le hv hm x
    have := packLanes_state_le x
    have := packLanes_state_le y
    have := stateKey_le tagFwd (by native_decide) x
    have := op_le_lin (o := .add) (k := 26) (a := packState y) (b := 1) (by omega)
      (lt_pow (packState_lt y) (by omega)) (by norm_num)
      (.inl ⟨rfl, lt_pow_of_le (packState_lt y) (by omega)⟩)
    split_ifs <;> kit_omega [tr_atoms]

theorem vals_f0StepD (hv : Vals d m) (q : PermutationQuery KeccakState × KeccakState) :
    Vals (f0StepD d q) m := by
  obtain ⟨q, y⟩ := q
  cases q with
  | inverse x => exact hv
  | forward x =>
    simp only [f0StepD]
    split
    · exact hv.set (by native_decide) (fun _ ↦ packState_lt y) (fun e ↦ absurd e.1 (by native_decide))
        fun e ↦ absurd rfl e
    · exact hv

theorem replayF0StepD_count (d : Dict) (n : ℕ) (q : PermutationQuery KeccakState × KeccakState) :
    (replayStepD (f0StepD d q) n q).2 ≤ n + 1 := by
  obtain ⟨q, z⟩ := q
  cases q <;> simp only [replayStepD] <;> split_ifs <;> simp

/-- **The replay with the bookings' price**: `100000` a query. -/
theorem replayF0D_price_le : ∀ (T : List (PermutationQuery KeccakState × KeccakState)) {d : Dict}
    {m n : ℕ}, Vals d m → n + 1 ≤ m → m + rate * T.length < 2 ^ 188 →
      replayF0D.c0.price T d n ≤ 104000 * T.length + 91
  | [], d, m, n, _, _, _ => by
    rw [replayF0D.c0.price_eq]
    dsimp only
    kit_omega [tr_atoms]
  | q :: T, d, m, n, h, hn, hb => by
    have hr : rate = 136 := rfl
    simp only [List.length_cons, hr] at hb
    have hf := vals_f0StepD h q
    obtain ⟨h1, h2⟩ := vals_replayStepD hf hn q
    have := f0StepD_price_le h (by omega) q
    have := replayStepD_price_le hf (by omega) (by omega) (n := n) (by omega) q
    rw [replayF0D.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    revert h1 h2
    rcases replayStepD (f0StepD d q) n q with ⟨d', n'⟩
    intro h1 h2
    have ih := replayF0D_price_le T h1 (n := n') (by simp only [hr] at h2 ⊢; omega)
      (by simp only [hr]; omega)
    dsimp only at ih ⊢
    kit_omega [tr_atoms]

theorem vals_replayF0D : ∀ (T : List (PermutationQuery KeccakState × KeccakState)) {d : Dict}
    {m n : ℕ}, Vals d m → n + 1 ≤ m →
      Vals (replayF0D T d n).1 (m + rate * T.length) ∧
        (replayF0D T d n).2 + 1 ≤ m + rate * T.length
  | [], _, _, _, h, hn => ⟨by simpa [replayF0D] using h, by simpa [replayF0D] using hn⟩
  | q :: T, d, m, n, h, hn => by
    have hr : rate = 136 := rfl
    obtain ⟨h1, h2⟩ := vals_replayStepD (vals_f0StepD h q) hn q
    obtain ⟨h3, h4⟩ := vals_replayF0D T h1 (n := (replayStepD (f0StepD d q) n q).2)
      (by simp only [hr] at *; omega)
    rw [replayF0D_cons]
    simp only [replayF0StepD]
    refine ⟨h3.mono (by simp only [List.length_cons, hr]; omega), ?_⟩
    simp only [List.length_cons, hr] at h4 ⊢
    omega

theorem replayF0D_paths_le : ∀ (T : List (PermutationQuery KeccakState × KeccakState)) (d : Dict)
    (n : ℕ), (replayF0D T d n).2 ≤ n + T.length
  | [], _, _ => le_rfl
  | q :: T, d, n => by
    have hs : (replayF0StepD d n q).2 ≤ n + 1 := replayF0StepD_count d n q
    rw [replayF0D_cons, List.length_cons]
    have := replayF0D_paths_le T (replayF0StepD d n q).1 (replayF0StepD d n q).2
    exact le_trans this (by omega)

/-- After the index on the replayed dictionary, the paths extend their parents by a block. -/
theorem pathsOK_preIndexD_of_wf {d : Dict} {n : ℕ} (hw : WF d n) (L : ℕ) :
    PathsOK (preIndexD L n d) n := by
  have hp := pathsOK_of_wf hw
  intro j hj hpj
  simp only [get_preIndexD_node] at hpj ⊢
  exact hp j hj hpj

/-- After the index on a dictionary whose preimage table is empty, it names at a length
`len ≤ L` paths of at most `len + rate` bytes. -/
theorem preOK_preIndexD_of_fresh {d : Dict} {n : ℕ} (L : ℕ) (hf : Fresh d tagPre) :
    PreOK (preIndexD L n d) n L :=
  preOK_preIndexD _ le_rfl fun dg len hk ↦ by rw [hf] at hk; omega

end

end LeanVM.Ram.Price.Ext.Tr

/-!
# Compiled prices: the transcript's parts from the empty dictionary

The transcript's bounds on the arguments the extractor passes (`LinkParts`'s fields `fwd`,
`replay`, `index` and `preimage`): `N ≤ 2^128` queries from the empty dictionary, a lookup cap
`L ≤ 512`.
The values then stay below `2^1600` and the counts and lengths below `2 + rate·N < 2^188`
(`Tr.Vals`), the paths extend their parents by a block and the preimage table names paths of
at most a block more than the length it is read at (`Tr.PathsOK`, `Tr.PreOK`, from the replay's
invariant `WF`, which the inputs' index keeps):

* **`replay_empty_price_le`**: the replay with its bookings, `104000·N + 8516`;
* **`inpIndexD_empty_price_le`**: the paths' inputs' index, `1000·N + 1100`;
* **`preIndexD_empty_price_le`**: the preimage index on the indexed replay, `15088·N + 15166`;
* **`preimageInD_empty_price_le`**: a lookup of `len` bytes on that index, within
  `preimageInM len` (`AsmNodes.lean`).
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram LeanVM.Ram.Extractor LeanVM.Semantics LeanVM.Protocol
open LeanVM.Extraction.AS.Direct Common Tr
open LeanVM.Ram.Auto.LeanVM.Extraction.AS.Direct
open LeanVM.Protocol.KeccakHash (rate)

public section

theorem Tr.vals_inpIndexD {m : ℕ} : ∀ (j : ℕ) {d : Dict}, Vals d m → j ≤ m →
    Vals (inpIndexD j d) m
  | 0, _, h, _ => h
  | j + 1, d, h, hj => by
    rw [inpIndexD]
    split_ifs
    · exact Tr.vals_inpIndexD j h (by omega)
    · exact Tr.vals_inpIndexD j (h.setSmall (by native_decide) (by native_decide) (by native_decide) _ hj) (by omega)

/-- **The inputs' index**: `1000` a path. -/
theorem Tr.inpIndexD_price_le {m : ℕ} (hm : m < 2 ^ 188) :
    ∀ (j : ℕ) {d : Dict}, Vals d m → j ≤ m → inpIndexDC.price j d ≤ 1000 * j + 100
  | 0, d, _, _ => by
    have := op_le_word (o := .equal) (a := 0) (b := 0) (by norm_num) (by norm_num)
    rw [inpIndexDC.price_eq]
    simp only [Nat.rec_zero]
    kit_omega [tr_atoms]
  | j + 1, d, h, hj => by
    have hv : Vals (if j = 0 then d else d.set (tagKey tagInp (d.get (nodeKey j 1))) (j + 1)) m := by
      split_ifs
      · exact h
      · exact h.setSmall (by native_decide) (by native_decide) (by native_decide) _ hj
    have ih := Tr.inpIndexD_price_le hm j hv (by omega)
    have := op_eq_le (k := 3) (a := j + 1) (b := 0) (by omega) (by omega) (by positivity)
    have := op_eq_le (k := 3) (a := j) (b := 0) (by omega) (by omega) (by positivity)
    have := op_le_lin (o := .truncatedSubtract) (k := 3) (a := j + 1) (b := 1) (by omega)
      (by omega) (by norm_num) (by simp)
    have := op_le_lin (o := .add) (k := 3) (a := j) (b := 1) (by omega) (by omega) (by norm_num)
      (.inl ⟨rfl, by omega⟩)
    have := nodeKey_price_le (j := j) (f := 1) (by omega) (by omega)
    have := dictGet_node_le (j := j) (f := 1) (by omega) (by omega)
    have := tagKey_price_le (K := 25) (by omega) (t := tagInp) (by native_decide)
      (h.nodeState j (f := 1) (by omega))
    have := dictSet_tag_le (K := 25) (t := tagInp) (by native_decide) (h.nodeState j (f := 1) (by omega))
    rw [inpIndexDC.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    generalize (if j = 0 then d else d.set (tagKey tagInp (d.get (nodeKey j 1))) (j + 1)) = D
      at ih ⊢
    split_ifs <;> kit_omega [tr_atoms]

variable (qs : List (PermutationQuery KeccakState × KeccakState))

theorem fresh_replayTags : ∀ t ∈ replayTags, Fresh Dict.empty t := fun t _ ↦ fresh_empty t

theorem vals_replayInit_empty : Vals (replayInitD Dict.empty).1 2 :=
  vals_replayInitD (vals_empty 2) (by omega)

/-- The replay's values and paths' count. -/
theorem vals_replayedD :
    Vals (replayedD qs).1 (2 + rate * qs.length) ∧ (replayedD qs).2 + 1 ≤ 2 + rate * qs.length :=
  vals_replayF0D qs vals_replayInit_empty (n := 1) le_rfl

theorem replayedD_paths_le : (replayedD qs).2 ≤ 1 + qs.length :=
  replayF0D_paths_le qs _ _

/-- The replay's invariant. -/
theorem wf_replayedD : WF (replayedD qs).1 (replayedD qs).2 :=
  (replayF0D_sim (B := 0) qs (Sim.init 0 fresh_replayTags) (WF.init fresh_replayTags)).2

theorem keeps_replayedD :
    LeanVM.Extraction.AS.Direct.Keeps (tagFwd :: replayTags) Dict.empty (replayedD qs).1 :=
  (LeanVM.Extraction.AS.Direct.Keeps.set (ts := tagFwd :: replayTags) (by native_decide) (by simp)
    _ _ _).trans (keeps_replayF0D qs _ _)

theorem keeps_indexedD :
    LeanVM.Extraction.AS.Direct.Keeps (tagInp :: tagFwd :: replayTags) Dict.empty (indexedD qs) :=
  ((keeps_replayedD qs).mono (by simp)).trans ((keeps_inpIndexD _ _).mono (by simp))

/-- The indexed replay's values. -/
theorem vals_indexedD : Vals (indexedD qs) (2 + rate * qs.length) := by
  obtain ⟨hv, hn⟩ := vals_replayedD qs
  exact Tr.vals_inpIndexD _ hv (by omega)

/-- The indexed replay's invariant. -/
theorem wf_indexedD : WF (indexedD qs) (replayedD qs).2 :=
  (wf_replayedD qs).congr (SameReplay.of_keeps (keeps_inpIndexD _ _) fun t ht ↦ by
    simp only [List.mem_singleton] at ht; subst ht; native_decide)

/-- **The transcript's replay with its bookings**, from the empty dictionary. -/
theorem replay_empty_price_le (hq : qs.length ≤ 2 ^ 128) :
    replayInitD.c0.price Dict.empty +
      replayF0D.c0.price qs (replayInitD Dict.empty).1 (replayInitD Dict.empty).2 ≤
        104000 * qs.length + 8516 := by
  have h1 := replayInitD_price_le Dict.empty
  have h2 := replayF0D_price_le qs vals_replayInit_empty (n := 1) le_rfl
    (by simp only [show rate = 136 from rfl]; omega)
  have : (replayInitD Dict.empty).2 = 1 := rfl
  rw [this]
  omega

/-- **The paths' inputs' index on the replay.** -/
theorem inpIndexD_empty_price_le (hq : qs.length ≤ 2 ^ 128) :
    inpIndexDC.price (replayedD qs).2 (replayedD qs).1 ≤ 1000 * qs.length + 1100 := by
  obtain ⟨hv, hn⟩ := vals_replayedD qs
  have hp := replayedD_paths_le qs
  have := Tr.inpIndexD_price_le (m := 2 + rate * qs.length)
    (by simp only [show rate = 136 from rfl]; omega) (replayedD qs).2 hv (by omega)
  omega

/-- **The preimage index on the replay.** -/
theorem preIndexD_empty_price_le (L : ℕ) (hq : qs.length ≤ 2 ^ 128) (hL : L ≤ 512) :
    preIndexD.c0.price L (replayedD qs).2 (indexedD qs) ≤ 15088 * qs.length + 15166 := by
  obtain ⟨-, hn⟩ := vals_replayedD qs
  have hp := replayedD_paths_le qs
  have := preIndexD_price_le (m := 2 + rate * qs.length) (L := L) (by omega)
    (by simp only [show rate = 136 from rfl]; omega) _ (vals_indexedD qs) hn
  omega

/-- **A preimage lookup on that index.** -/
theorem preimageInD_empty_price_le (L : ℕ) (dg : Digest256) (len : ℕ) (hq : qs.length ≤ 2 ^ 128)
    (hL : L ≤ 512) :
    preimageInDC.price (preIndexD L (replayedD qs).2 (indexedD qs)) dg len ≤
      preimageInM len := by
  have hr : rate = 136 := rfl
  obtain ⟨-, hn⟩ := vals_replayedD qs
  have hp := replayedD_paths_le qs
  have hpre : Fresh (indexedD qs) tagPre :=
    (keeps_indexedD qs).fresh (by native_decide) (by native_decide) (fresh_empty _)
  exact preimageInD_price_le (vals_preIndexD _ (vals_indexedD qs) hn) (by rw [hr]; omega)
    (n := (replayedD qs).2) (by omega) (pathsOK_preIndexD_of_wf (wf_indexedD qs) L)
    (preOK_preIndexD_of_fresh L hpre) (by omega) dg len

end

end LeanVM.Ram.Price.Ext
