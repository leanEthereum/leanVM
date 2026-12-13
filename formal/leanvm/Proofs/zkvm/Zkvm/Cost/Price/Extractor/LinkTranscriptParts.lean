module

public import Zkvm.Cost.Price.Extractor.LinkTranscript
import Zkvm.Cost.Price.Extractor.LinkAsmHash
public import Zkvm.Cost.Price.Extractor.LinkParts
public import Zkvm.Cost.Extractor.CompiledEntry
import Zkvm.Cost.Price.Extractor.LinkKeys
import Zkvm.Cost.Price.Extractor.LinkKit
import Snark.Sponge.KeccakHash

/-!
# Compiled prices: the transcript's replay with its `F` answers booked

`replayF0D` (`Extraction/AgreementSet/Fast/ExtractL.lean`): per query the booking test (`booksD`:
two keys read, the capacity's newest path's state read, its block's padding, `unpadLenP`), the
answer set in `tagFwd`, the replay's step (`replayStepD_price_le`):

* **`replayF0D_price_le`**: `104000` a query;
* `vals_replayF0D`, `replayF0D_paths_le`: the values and the paths' count;
* `pathsOK_preIndexD_of_wf`, `preOK_preIndexD_of_fresh`: after the preimage index on the
  replayed dictionary, what its lookups' price reads (`preimageInD_price_le`).
-/

namespace LeanVM.Ram.Price.Ext.Tr

set_option exponentiation.threshold 2048

open Cost.Ram Cost.Ram.Price Cost.Ram.Price.Ext
open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext Cost.Ram.Auto Cost.Ram.Auto.LeanVM.Ram
open Cost.Ram.Auto.LeanVM.Extraction.AgreementSet.Direct LeanVM.Ram.Extractor
open LeanVM.Semantics LeanVM.Protocol LeanVM.Extraction.AgreementSet.Direct Common
open Common.KeccakHash
open Common.KeccakHash (rate)

public section

variable {d : Dict} {m : ℕ}

/-- `booksD d x`: the input's and the capacity's keys read, the newest path's state read, the
block's padding. -/
theorem booksD_price_le (hv : Vals d m) (hm : m < 2 ^ 188) (x : KeccakState) :
    booksD.c0.price d x ≤ 34000 := by
  have := packLanes_state_le x
  have := stateKey_le tagIn (by decide) x
  have := capKey_price_le x
  have := capTag_le x
  have hc := hv.tag (t := tagCap) (by decide) (by decide) (by decide) (by decide) (capKey x)
  have := hv.tag (t := tagIn) (by decide) (by decide) (by decide) (by decide) (packState x)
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
    have := stateKey_le tagFwd (by decide) x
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
    · exact hv.set (by decide) (fun _ ↦ packState_lt y) (fun e ↦ absurd e.1 (by decide))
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
invariant `WF`):

* **`fwdHIndexD_empty_price_le`**: the hash's index, `22537·N + 54`;
* **`replay_empty_price_le`**: the replay with its bookings, `104000·N + 8516`;
* **`preIndexD_empty_price_le`**: the preimage index on the replay, `15088·N + 15166`;
* **`preimageInD_empty_price_le`**: a lookup of `len` bytes on that index, within
  `preimageInM len` (`AsmNodes.lean`).
-/

namespace LeanVM.Ram.Price.Ext

open Cost.Ram

open LeanVM.Ram LeanVM.Ram.Extractor LeanVM.Semantics LeanVM.Protocol Common
open LeanVM.Extraction.AgreementSet.Direct Tr
open Common.KeccakHash
open Common.KeccakHash (rate)
open Cost.Ram.Auto.LeanVM.Extraction.AgreementSet.Direct

public section

variable (qs : List (PermutationQuery KeccakState × KeccakState))

theorem vals_fwdHIndexD_empty : Vals (fwdHIndexD qs Dict.empty) 2 :=
  vals_fwdHIndexD qs (vals_empty 2)

theorem keeps_fwdHIndexD_empty :
    LeanVM.Extraction.AgreementSet.Direct.Keeps [tagHash] Dict.empty (fwdHIndexD qs Dict.empty) := by
  rw [fwdHIndexD_eq]
  exact keeps_foldl_fwdHStepD qs Dict.empty

theorem fresh_fwdHIndexD_empty {t : ℕ} (ht : t < 256) (hf : t ≠ tagHash) :
    Fresh (fwdHIndexD qs Dict.empty) t :=
  (keeps_fwdHIndexD_empty qs).fresh ht (by simpa using hf) (fresh_empty t)

theorem fresh_replayTags : ∀ t ∈ replayTags, Fresh (fwdHIndexD qs Dict.empty) t := by
  intro t ht
  simp only [replayTags, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> exact fresh_fwdHIndexD_empty qs (by decide) (by decide)

theorem vals_replayInit_empty :
    Vals (replayInitD (fwdHIndexD qs Dict.empty)).1 2 :=
  vals_replayInitD (vals_fwdHIndexD_empty qs) (by omega)

/-- The replay's values and paths' count. -/
theorem vals_replayedD :
    Vals (replayedD qs).1 (2 + rate * qs.length) ∧ (replayedD qs).2 + 1 ≤ 2 + rate * qs.length :=
  vals_replayF0D qs (vals_replayInit_empty qs) (n := 1) le_rfl

theorem replayedD_paths_le : (replayedD qs).2 ≤ 1 + qs.length :=
  replayF0D_paths_le qs _ _

/-- The replay's invariant. -/
theorem wf_replayedD : WF (replayedD qs).1 (replayedD qs).2 :=
  (replayF0D_sim (B := 0) qs (Sim.init 0 (fresh_replayTags qs)) (WF.init (fresh_replayTags qs))).2

theorem keeps_replayedD :
    LeanVM.Extraction.AgreementSet.Direct.Keeps (tagHash :: tagFwd :: replayTags) Dict.empty
      (replayedD qs).1 :=
  ((keeps_fwdHIndexD_empty qs).mono (by simp)).trans
    (((LeanVM.Extraction.AgreementSet.Direct.Keeps.set (ts := tagFwd :: replayTags) (by decide) (by simp)
      _ _ _).trans (keeps_replayF0D qs _ _)).mono (by simp))

/-- **The hash's index from the empty dictionary.** -/
theorem fwdHIndexD_empty_price_le (_ : qs.length ≤ 2 ^ 128) :
    fwdHIndexD.c0.price qs Dict.empty ≤ 22537 * qs.length + 54 :=
  fwdHIndexD_price_le qs fwdHOK_empty

/-- **The transcript's replay with its bookings**, from the hash's index. -/
theorem replay_empty_price_le (hq : qs.length ≤ 2 ^ 128) :
    replayInitD.c0.price (fwdHIndexD qs Dict.empty) +
      replayF0D.c0.price qs (replayInitD (fwdHIndexD qs Dict.empty)).1
        (replayInitD (fwdHIndexD qs Dict.empty)).2 ≤ 104000 * qs.length + 8516 := by
  have h1 := replayInitD_price_le (fwdHIndexD qs Dict.empty)
  have h2 := replayF0D_price_le qs (vals_replayInit_empty qs) (n := 1) le_rfl
    (by simp only [show rate = 136 from rfl]; omega)
  have : (replayInitD (fwdHIndexD qs Dict.empty)).2 = 1 := rfl
  rw [this]
  omega

/-- **The preimage index on the replay.** -/
theorem preIndexD_empty_price_le (L : ℕ) (hq : qs.length ≤ 2 ^ 128) (hL : L ≤ 512) :
    preIndexD.c0.price L (replayedD qs).2 (replayedD qs).1 ≤ 15088 * qs.length + 15166 := by
  obtain ⟨hv, hn⟩ := vals_replayedD qs
  have hp := replayedD_paths_le qs
  have := preIndexD_price_le (m := 2 + rate * qs.length) (L := L) (by omega)
    (by simp only [show rate = 136 from rfl]; omega) _ hv hn
  omega

/-- **A preimage lookup on that index.** -/
theorem preimageInD_empty_price_le (L : ℕ) (dg : Digest256) (len : ℕ) (hq : qs.length ≤ 2 ^ 128)
    (hL : L ≤ 512) :
    preimageInDC.price (preIndexD L (replayedD qs).2 (replayedD qs).1) dg len ≤
      preimageInM len := by
  have hr : rate = 136 := rfl
  obtain ⟨hv, hn⟩ := vals_replayedD qs
  have hp := replayedD_paths_le qs
  have hpre : Fresh (replayedD qs).1 tagPre :=
    (keeps_replayedD qs).fresh (by decide) (by decide) (fresh_empty _)
  exact preimageInD_price_le (vals_preIndexD _ hv hn) (by rw [hr]; omega)
    (n := (replayedD qs).2) (by omega) (pathsOK_preIndexD_of_wf (wf_replayedD qs) L)
    (preOK_preIndexD_of_fresh L hpre) (by omega) dg len

end

end LeanVM.Ram.Price.Ext
