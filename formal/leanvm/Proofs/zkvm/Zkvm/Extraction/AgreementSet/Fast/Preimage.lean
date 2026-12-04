module

public import Zkvm.Extraction.AgreementSet.Fast.Replay
public import Zkvm.Extraction.Fast.Transcript
import Snark.Rpm.Paths
public import Isa.Semantics.Lemmas
public import Zkvm.FiatShamir.WithHash

/-!
# The transcript's preimage index, in the dictionary

`transcriptIndex` (`Fast/Transcript.lean`) on the dictionary: the replay's paths (`replayD`), then
table `tagPre` keyed by a digest and a length (`digestKey`), holding `0` (no path), `1` (several)
or `j + 2` (path `j` alone), the paths visited newest first as `keccakEvaluationsFast` lists them.
A path's evaluation is read off its last block (`evalAtD`: the padding lies in it,
`keccakUnpadded_append`), unpadded on the packed states (`unpadLenP`, `evalAtD_eq_node`), its
message off its bytes when looked up (`preimageInD`).

The first answers of `transcriptIndex` drop out: distinct paths absorbed distinct bytes (`WF`), so
the evaluations' messages are distinct and each answers itself (`answerPairs_self`); for the same
reason a second path at a key makes it ambiguous without a comparison.

**`preimageInD_transcriptIndexD`**: from a dictionary whose tables `indexTags` are empty,
`preimageInD` answers as `preimageIn (transcriptIndex T L)`; the other tables are kept
(`keeps_transcriptIndexD`).
-/

namespace LeanVM.Extraction.AgreementSet.Direct

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Common.KeccakHash Snark Snark.Extraction
  Common
open LeanVM.Protocol.Compile LeanVM.Ram LeanVM.Extraction LeanVM.Extraction.Fast LeanVM Common
  Common.Transcript Cost.Ram

@[expose] public section

attribute [local instance] lexOrd

/-- The tables of the transcript's index. -/
abbrev indexTags : List ℕ := tagPre :: replayTags

/-! ## Unpadding a path from its last block -/

theorem keccakPadded_append {pre : Bytes} (hp : pre.length % rate = 0) (r : Bytes) :
    keccakPadded (pre ++ r) = pre ++ keccakPadded r := by
  obtain ⟨k, hk⟩ : ∃ k, pre.length = rate * k :=
    ⟨pre.length / rate, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hp)).symm⟩
  have hd : (pre ++ r).length / rate = k + r.length / rate := by
    rw [List.length_append, hk, Nat.add_comm, Nat.add_mul_div_left _ _ (by decide), Nat.add_comm]
  unfold keccakPadded
  rw [hd, Nat.mul_add, ← hk, List.take_length_add_append, List.drop_length_add_append,
    List.append_assoc]

/-- **A path unpads as its last block does**, its whole blocks before. -/
theorem keccakUnpadded_append {pre blk : Bytes} (hp : pre.length % rate = 0)
    (hb : blk.length = rate) :
    keccakUnpadded (pre ++ blk) = (keccakUnpadded blk).map (pre ++ ·) := by
  ext m
  rw [Rpm.unpad_eq_some_iff, Option.map_eq_some_iff]
  simp only [Rpm.unpad_eq_some_iff]
  constructor
  · intro h
    have hl := congrArg List.length h
    rw [Rpm.length_padded, List.length_append, hb] at hl
    have hR : rate = 136 := rfl
    rw [hR] at hp hl
    have hle : pre.length ≤ m.length := by omega
    have hm := keccakPadded_append (pre := m.take pre.length)
      (by rw [List.length_take_of_le hle, hR]; exact hp) (m.drop pre.length)
    rw [List.take_append_drop] at hm
    rw [hm] at h
    obtain ⟨h₁, h₂⟩ := List.append_inj h (by simp [hle])
    exact ⟨_, h₂, (congrArg (· ++ m.drop pre.length) h₁).symm.trans (List.take_append_drop _ _)⟩
  · rintro ⟨r, hr, rfl⟩
    rw [keccakPadded_append hp, hr]

theorem keccakUnpadded_nil : keccakUnpadded [] = none := by
  refine Option.eq_none_iff_forall_ne_some.mpr fun m h ↦ ?_
  have hl := congrArg List.length ((Rpm.unpad_eq_some_iff _ _).mp h)
  rw [Rpm.length_padded] at hl
  simp at hl

/-! ## The paths' evaluations -/

/-- A path's evaluation of at most `L` bytes, as `keccakEvaluationsFast` reads it off a path of
`ReplayFast`. -/
def evalOf (L : ℕ) (p : KeccakState × Option Bytes) : Option (Bytes × Digest256) :=
  p.2.bind fun bs ↦ (keccakUnpaddedFast bs).bind fun m ↦
    if m.length ≤ L then some (m, #v[p.1[0], p.1[1], p.1[2], p.1[3]]) else none

/-- The evaluation of at most `L` bytes of path `i`, read off its node `n` and its parent's `np`:
the message's length and the digest, from the last block. -/
def evalOfNode (L i : ℕ) (n np : Node) : Option (ℕ × Digest256) :=
  if n.parent < i ∧ n.len ≤ L + rate then
    match keccakUnpaddedFast (blockBytes np.out n.inp) with
    | some r =>
      if n.len - rate + r.length ≤ L then
        some (n.len - rate + r.length, #v[n.out[0], n.out[1], n.out[2], n.out[3]])
      else none
    | none => none
  else none

/-- Path `i`'s evaluation of at most `L` bytes: its entries and its parent's state read once, the
states left packed. -/
def evalAtD (d : Dict) (L i : ℕ) : Option (ℕ × Digest256) :=
  let p := d.get (nodeKey i 2)
  let len := d.get (nodeKey i 3)
  if p < i ∧ len ≤ L + rate then
    match unpadLenP (d.get (nodeKey p 0)) (d.get (nodeKey i 1)) with
    | some r =>
      if len - rate + r ≤ L then
        let o := d.get (nodeKey i 0)
        some (len - rate + r, #v[laneOf o 0, laneOf o 1, laneOf o 2, laneOf o 3])
      else none
    | none => none
  else none

/-- **`evalAtD` is `evalOfNode` of path `i` and its parent.** -/
theorem evalAtD_eq_node (d : Dict) (L i : ℕ) :
    evalAtD d L i = evalOfNode L i (nodeD d i) (nodeD d (nodeD d i).parent) := by
  simp only [evalAtD, evalOfNode, nodeD, unpadLenP_eq]
  cases keccakUnpaddedFast (blockBytes (unpackState (d.get (nodeKey (d.get (nodeKey i 2)) 0)))
    (unpackState (d.get (nodeKey i 1)))) with
  | none => rfl
  | some r => simp only [Option.map_some, unpackState, Vector.getElem_ofFn]

theorem evalAtD_congr {d d' : Dict} (h : nodeD d' = nodeD d) : evalAtD d' = evalAtD d := by
  funext L i
  simp only [evalAtD_eq_node, h]

theorem keccakEvaluationsFast_eq_views (T : List (PermutationQuery KeccakState × KeccakState))
    (L : ℕ) {d : Dict} {n : ℕ}
    (hs : Sim (L + rate) (T.foldl (ReplayFast.step (L + rate)) ReplayFast.init) d n) :
    keccakEvaluationsFast T L = (views d n (L + rate)).filterMap (evalOf L) := by
  rw [← hs.paths]
  rfl

/-- An evaluation's message pads to its path's bytes. -/
theorem padded_of_evalOf {d : Dict} {L B i : ℕ} {e : Bytes × Digest256}
    (h : evalOf L (view d B i) = some e) : keccakPadded e.1 = pathBytesD d i [] := by
  obtain ⟨bs, hbs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.mp h
  have hcut : pathBytesD d i [] = bs := by
    simp only [view, cut] at hbs
    split at hbs <;> simp_all
  split at h
  · cases h
    rw [keccakUnpaddedFast_eq, Rpm.unpad_eq_some_iff] at hm
    rw [hm, hcut]
  · cases h

/-- Distinct paths have distinct evaluations' messages. -/
theorem WF.evalOf_inj {d : Dict} {n : ℕ} (hw : WF d n) {L B i j : ℕ}
    (hi : i < n) (hj : j < n) {e e' : Bytes × Digest256}
    (h : evalOf L (view d B i) = some e) (h' : evalOf L (view d B j) = some e')
    (he : e.1 = e'.1) : i = j :=
  hw.inj i hi j hj (by rw [← padded_of_evalOf h, ← padded_of_evalOf h', he])

/-- **The last block gives the evaluation's length and digest.** -/
theorem WF.evalAtD_eq {d : Dict} {n : ℕ} (hw : WF d n) (L : ℕ) {i : ℕ} (hi : i < n) :
    evalAtD d L i = (evalOf L (view d (L + rate) i)).map fun e ↦ (e.1.length, e.2) := by
  rw [evalAtD_eq_node]
  unfold evalOfNode evalOf view
  by_cases hp : (nodeD d i).parent < i
  · have hl := hw.len i hi
    rw [pathBytesD_of_lt hp] at hl ⊢
    rw [List.length_append, length_blockBytes] at hl
    by_cases hL : (nodeD d i).len ≤ L + rate
    · have hc : cut (L + rate) (pathBytesD d (nodeD d i).parent [] ++
          blockBytes (nodeD d (nodeD d i).parent).out (nodeD d i).inp) =
          some (pathBytesD d (nodeD d i).parent [] ++
            blockBytes (nodeD d (nodeD d i).parent).out (nodeD d i).inp) := by
        rw [cut, List.length_append, length_blockBytes, ← hl]
        simp [hL]
      rw [hc, Option.bind_some, keccakUnpaddedFast_eq_fun, keccakUnpadded_append
        (length_pathBytesD_mod _ _) (length_blockBytes _ _), ← keccakUnpaddedFast_eq_fun]
      simp only [hp, hL, and_self, ↓reduceIte]
      cases hr : keccakUnpaddedFast (blockBytes (nodeD d (nodeD d i).parent).out (nodeD d i).inp)
        with
      | none => rfl
      | some r =>
        have hlen : (nodeD d i).len - rate + r.length =
            (pathBytesD d (nodeD d i).parent [] ++ r).length := by
          rw [List.length_append, hl]
          omega
        simp only [Option.map_some, Option.bind_some, hlen]
        split <;> rfl
    · have hc : cut (L + rate) (pathBytesD d (nodeD d i).parent [] ++
          blockBytes (nodeD d (nodeD d i).parent).out (nodeD d i).inp) = none := by
        rw [cut, List.length_append, length_blockBytes, ← hl]
        simp [hL]
      simp [hc, hL]
  · rw [pathBytesD_of_not_lt hp]
    simp [hp, cut, keccakUnpaddedFast_eq, keccakUnpadded_nil]

/-- An evaluation's message is its path's bytes' prefix. -/
theorem take_of_evalOf {d : Dict} {L B i : ℕ} {e : Bytes × Digest256}
    (h : evalOf L (view d B i) = some e) : (pathBytesD d i []).take e.1.length = e.1 := by
  rw [← padded_of_evalOf h, Rpm.padded_prefix]

/-! ## The index -/

/-- Index path `i`'s evaluation: its key is set to `i + 2` if empty, to `1` (several) if not. -/
def preStepD (L i : ℕ) (d : Dict) : Dict :=
  match evalAtD d L i with
  | some (len, dg) =>
    let k := tagKey tagPre (digestKey dg len)
    d.set k (if d.get k = 0 then i + 2 else 1)
  | none => d

/-- Index paths `n - 1`, …, `0`, newest first. -/
def preIndexD (L : ℕ) : ℕ → Dict → Dict
  | 0, d => d
  | n + 1, d => preIndexD L n (preStepD L n d)

/-- **`preimageIn`, on the dictionary**: the message of the one path at a digest and a length. -/
def preimageInD (d : Dict) (dg : Digest256) (len : ℕ) : Option Bytes :=
  let c := d.get (tagKey tagPre (digestKey dg len))
  if c < 2 then none else some ((pathBytesD d (c - 2) []).take len)

/-- **`transcriptIndex`, on the dictionary**: the replay, then the index of its paths. -/
def transcriptIndexD (T : List (PermutationQuery KeccakState × KeccakState)) (L : ℕ)
    (d : Dict) : Dict :=
  match replayInitD d with
  | (d, n) =>
    match replayD T d n with
    | (d, n) => preIndexD L n d

theorem transcriptIndexD_eq (T : List (PermutationQuery KeccakState × KeccakState)) (L : ℕ)
    (d : Dict) : transcriptIndexD T L d = preIndexD L (replayD T (replayInitD d).1
      (replayInitD d).2).2 (replayD T (replayInitD d).1 (replayInitD d).2).1 := rfl

theorem nodeD_preStepD (L i : ℕ) (d : Dict) : nodeD (preStepD L i d) = nodeD d := by
  unfold preStepD
  split
  · exact nodeD_set (by decide) (by decide) _ _ _
  · rfl

theorem nodeD_preIndexD (L : ℕ) : ∀ (n : ℕ) (d : Dict), nodeD (preIndexD L n d) = nodeD d
  | 0, _ => rfl
  | n + 1, d => (nodeD_preIndexD L n _).trans (nodeD_preStepD L n d)

theorem keeps_preIndexD (L : ℕ) : ∀ (n : ℕ) (d : Dict), Keeps [tagPre] d (preIndexD L n d)
  | 0, d => Keeps.refl _ _
  | n + 1, d => by
    refine Keeps.trans ?_ (keeps_preIndexD L n _)
    unfold preStepD
    split
    · exact Keeps.set (by decide) List.mem_cons_self _ _ _
    · exact Keeps.refl _ _

theorem keeps_transcriptIndexD (T : List (PermutationQuery KeccakState × KeccakState)) (L : ℕ)
    (d : Dict) : Keeps indexTags d (transcriptIndexD T L d) :=
  (((Keeps.set (by decide) (by simp) _ _ _).trans (keeps_replayD T _ _)).mono (by simp)).trans
    ((keeps_preIndexD _ _ _).mono (by simp))

/-! ## Correctness -/

theorem hitsOf_append_singleton (l : List (Bytes × Digest256)) (e : Bytes × Digest256)
    (k : List UInt64 × ℕ) :
    hitsOf (l ++ [e]) k = (hitsOf l k).merge (if hitKey e = k then .one e.1 else .none) := by
  induction l with
  | nil => simp [hitsOf]
  | cons p l ih => rw [List.cons_append, hitsOf, hitsOf, ih, Hits.merge_assoc]

/-- What code `c` of table `tagPre` stands for at a digest and a length, the paths `m` to `n - 1`
of `d` visited: nothing, several paths, or path `j` alone. -/
def IndexRep (d : Dict) (n L m c : ℕ) (h : Hits) (dg : Digest256) (len : ℕ) : Prop :=
  (c = 0 ∧ h = .none) ∨ (c = 1 ∧ h = .many) ∨
    ∃ j msg, c = j + 2 ∧ m ≤ j ∧ j < n ∧ evalOf L (view d (L + rate) j) = some (msg, dg) ∧
      msg.length = len ∧ h = .one msg

/-- Table `tagPre` of `d'` indexes the evaluations `Q` of the paths `m` to `n - 1` of `d`. -/
def IndexInv (d : Dict) (n L m : ℕ) (d' : Dict) (Q : List (Bytes × Digest256)) : Prop :=
  ∀ dg len, IndexRep d n L m (d'.get (tagKey tagPre (digestKey dg len)))
    (hitsOf Q (dg.toList, len)) dg len

theorem IndexRep.mono {d : Dict} {n L m c : ℕ} {h : Hits} {dg : Digest256} {len : ℕ}
    (hr : IndexRep d n L (m + 1) c h dg len) : IndexRep d n L m c h dg len := by
  rcases hr with hr | hr | ⟨j, msg, h1, h2, h3⟩
  · exact .inl hr
  · exact .inr (.inl hr)
  · exact .inr (.inr ⟨j, msg, h1, by omega, h3⟩)

theorem IndexInv.step {d : Dict} {n : ℕ} (hw : WF d n) {L m : ℕ} (hm : m < n) {d' : Dict}
    (hd : nodeD d' = nodeD d) {Q : List (Bytes × Digest256)} (hI : IndexInv d n L (m + 1) d' Q) :
    IndexInv d n L m (preStepD L m d') (Q ++ (evalOf L (view d (L + rate) m)).toList) := by
  intro dg len
  unfold preStepD
  rw [evalAtD_congr hd, hw.evalAtD_eq L hm]
  cases he : evalOf L (view d (L + rate) m) with
  | none =>
    simp only [Option.map_none, Option.toList_none, List.append_nil]
    exact (hI dg len).mono
  | some e =>
    obtain ⟨msg, dg₀⟩ := e
    simp only [Option.map_some, Option.toList_some, hitsOf_append_singleton, hitKey,
      Prod.mk.injEq]
    by_cases hk : dg₀ = dg ∧ msg.length = len
    · obtain ⟨rfl, rfl⟩ := hk
      simp only [Dict.get_set, and_self, ↓reduceIte]
      rcases hI dg₀ msg.length with ⟨hc, hh⟩ | ⟨hc, hh⟩ | ⟨j, msg', hc, hj, hjs, hj', hl, hh⟩
      · rw [hc, hh]
        exact .inr (.inr ⟨m, msg, by simp, le_rfl, hm, he, rfl, by simp⟩)
      · rw [hc, hh]
        exact .inr (.inl ⟨rfl, by simp⟩)
      · have hne : msg' ≠ msg := fun h ↦ by
          have := hw.evalOf_inj hjs hm hj' he h
          omega
        rw [hc, hh]
        exact .inr (.inl ⟨by simp, by simp [hne]⟩)
    · have hk' : ¬(dg₀.toList = dg.toList ∧ msg.length = len) :=
        fun h ↦ hk ⟨Vector.toList_inj.mp h.1, h.2⟩
      have hd : tagKey tagPre (digestKey dg len) ≠ tagKey tagPre (digestKey dg₀ msg.length) :=
        fun h ↦ hk (by
          obtain ⟨-, h⟩ := (tagKey_inj (by decide) (by decide)).mp h
          obtain ⟨h1, h2⟩ := digestKey_inj.mp h
          exact ⟨h1.symm, h2.symm⟩)
      simp only [hk', ↓reduceIte, Hits.merge_none, Dict.get_set_of_ne _ _ hd]
      exact (hI dg len).mono

theorem IndexInv.preIndexD {d : Dict} {n : ℕ} (hw : WF d n) (L : ℕ) :
    ∀ m ≤ n, ∀ (d' : Dict) (Q : List (Bytes × Digest256)), nodeD d' = nodeD d →
      IndexInv d n L m d' Q → IndexInv d n L 0 (Direct.preIndexD L m d')
        (Q ++ (List.range m).reverse.filterMap fun i ↦ evalOf L (view d (L + rate) i))
  | 0, _, d', Q, _, hI => by simpa [Direct.preIndexD] using hI
  | m + 1, hm, d', Q, hd, hI => by
    have h := IndexInv.preIndexD hw L m (by omega) _ _ ((nodeD_preStepD L m d').trans hd)
      (hI.step hw (by omega) hd)
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.filterMap_cons]
    rw [List.append_assoc] at h
    cases he : evalOf L (view d (L + rate) m) <;> simp only [he] at h ⊢ <;> exact h

/-- An evaluation's message is distinct from every other's. -/
theorem WF.pairwise {d : Dict} {n : ℕ} (hw : WF d n) (L : ℕ) :
    ((views d n (L + rate)).filterMap (evalOf L)).Pairwise fun a b ↦ a.1 ≠ b.1 := by
  rw [views, List.filterMap_map, List.pairwise_filterMap]
  refine List.Pairwise.imp_of_mem (fun {i j} hi hj hij e he e' he' hee ↦ hij ?_)
    (List.nodup_reverse.mpr List.nodup_range)
  simp only [List.mem_reverse, List.mem_range] at hi hj
  exact hw.evalOf_inj hi hj he he' hee

/-- Messages that are distinct answer themselves. -/
theorem answerPairs_self {P : List (Bytes × Digest256)} (h : P.Pairwise fun a b ↦ a.1 ≠ b.1) :
    answerPairs (lookupEvaluation P) (P.map (·.1)) = P := by
  induction P with
  | nil => rfl
  | cons e P ih =>
    rw [List.pairwise_cons] at h
    have hl : answerPairs (lookupEvaluation (e :: P)) (P.map (·.1)) =
        answerPairs (lookupEvaluation P) (P.map (·.1)) := by
      refine List.filterMap_congr fun x hx ↦ ?_
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
      simp [lookupEvaluation, h.1 e' he']
    rw [List.map_cons, answerPairs, List.filterMap_cons, ← answerPairs, hl, ih h.2]
    simp [lookupEvaluation]

/-- **The dictionary's preimage index answers as `transcriptIndex`.** -/
theorem preimageInD_transcriptIndexD (T : List (PermutationQuery KeccakState × KeccakState))
    (L : ℕ) {d : Dict} (hf : ∀ t ∈ indexTags, Fresh d t) (dg : Digest256) (len : ℕ) :
    preimageInD (transcriptIndexD T L d) dg len = preimageIn (transcriptIndex T L) dg len := by
  have hf' : ∀ t ∈ replayTags, Fresh d t := fun t ht ↦ hf t (List.mem_cons_of_mem _ ht)
  obtain ⟨hs, hw⟩ := replayD_sim (B := L + rate) T (Sim.init _ hf') (WF.init hf')
  have hp : Fresh (replayD T (replayInitD d).1 (replayInitD d).2).1 tagPre :=
    ((Keeps.set (by decide) (by simp) _ _ _).trans (keeps_replayD T _ _)).fresh (by decide)
      (by decide) (hf tagPre List.mem_cons_self)
  rw [transcriptIndexD_eq]
  generalize replayD T (replayInitD d).1 (replayInitD d).2 = r at hs hw hp ⊢
  obtain ⟨d', n⟩ := r
  dsimp only at hs hw hp ⊢
  have hP := keccakEvaluationsFast_eq_views T L hs
  have hI := IndexInv.preIndexD hw L n le_rfl d' [] rfl fun dg len ↦ .inl ⟨hp _, rfl⟩
  have hQ : (List.range n).reverse.filterMap (fun i ↦ evalOf L (view d' (L + rate) i)) =
      keccakEvaluationsFast T L := by
    rw [hP, views, List.filterMap_map]
    rfl
  rw [List.nil_append, hQ] at hI
  rw [transcriptIndex, preimageIn_preimageIndex, answerPairs_firstAnswers,
    answerPairs_self (hP ▸ hw.pairwise L), preimage_eq_hitsOf]
  unfold preimageInD
  rw [pathBytesD_of_nodeD (nodeD_preIndexD L n d')]
  rcases hI dg len with ⟨hc, hh⟩ | ⟨hc, hh⟩ | ⟨j, m, hc, -, -, hj, hl, hh⟩
  · simp [hc, hh, Hits.toOption]
  · simp [hc, hh, Hits.toOption]
  · simp only [hc, hh, Hits.toOption, Nat.add_sub_cancel, show ¬j + 2 < 2 by omega, ↓reduceIte]
    rw [← hl, take_of_evalOf hj]

end

end LeanVM.Extraction.AgreementSet.Direct
