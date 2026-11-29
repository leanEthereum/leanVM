module

public import LeanVM.Protocol.Extraction.AS.Fast.Replay
public import LeanVM.Protocol.Extraction.Fast.Transcript
import LeanVM.Protocol.Rpm.Paths

/-!
# The transcript's preimage index, in the dictionary

`transcriptIndex` (`Fast/Transcript.lean`) on the dictionary: the replay's paths (`replayD`), then
table `tagPre` keyed by a digest and a length (`digestKey`), holding `0` (no path), `1` (several)
or `j + 2` (path `j` alone), the paths visited newest first as `keccakEvaluationsFast` lists them.
A path's evaluation is read off its last block (`evalAt`: the padding lies in it,
`keccakUnpadded_append`), its message off its bytes when looked up (`preimageInD`).

The first answers of `transcriptIndex` drop out: distinct paths absorbed distinct bytes
(`WF.inj`), so the evaluations' messages are distinct and each answers itself
(`answerPairs_self`); for the same reason a second path at a key makes it ambiguous without a
comparison.

* **`preimageInD_transcriptIndexD`**: from a dictionary whose tables `tagIn`, `tagOut`, `tagCap`,
  `tagPre` are empty, `preimageInD` answers as `preimageIn (transcriptIndex T L)`; the other tables
  are kept (`keeps_transcriptIndexD`).
-/

namespace LeanVM.Extraction.AS.Direct

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Ram LeanVM.Extraction LeanVM.Extraction.Fast LeanVM Common

@[expose] public section

attribute [local instance] lexOrd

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

/-- Path `i`'s evaluation of at most `L` bytes, read off its last block: the message's length
and the digest. -/
def evalAt (ns : Array Node) (L i : ℕ) : Option (ℕ × Digest256) :=
  let n := nodeAt ns i
  if n.parent < i ∧ n.len ≤ L + rate then
    (keccakUnpaddedFast (blockBytes (nodeAt ns n.parent).out n.inp)).bind fun r ↦
      if n.len - rate + r.length ≤ L then
        some (n.len - rate + r.length, #v[n.out[0], n.out[1], n.out[2], n.out[3]])
      else none
  else none

theorem keccakEvaluationsFast_eq_views (T : List (PermutationQuery KeccakState × KeccakState))
    (L : ℕ) {d : Dict} {ns : Array Node}
    (hs : Sim (L + rate) (T.foldl (ReplayFast.step (L + rate)) ReplayFast.init) d ns) :
    keccakEvaluationsFast T L = (views ns (L + rate)).filterMap (evalOf L) := by
  rw [← hs.paths]
  rfl

/-- An evaluation's message pads to its path's bytes. -/
theorem padded_of_evalOf {ns : Array Node} {L B i : ℕ} {e : Bytes × Digest256}
    (h : evalOf L (view ns B i) = some e) : keccakPadded e.1 = pathBytes ns i [] := by
  obtain ⟨bs, hbs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.mp h
  have hcut : pathBytes ns i [] = bs := by
    simp only [view, cut] at hbs
    split at hbs <;> simp_all
  split at h
  · cases h
    rw [keccakUnpaddedFast_eq, Rpm.unpad_eq_some_iff] at hm
    rw [hm, hcut]
  · cases h

/-- Distinct paths have distinct evaluations' messages. -/
theorem WF.evalOf_inj {d : Dict} {ns : Array Node} (hw : WF d ns) {L B i j : ℕ}
    (hi : i < ns.size) (hj : j < ns.size) {e e' : Bytes × Digest256}
    (h : evalOf L (view ns B i) = some e) (h' : evalOf L (view ns B j) = some e')
    (he : e.1 = e'.1) : i = j :=
  hw.inj i hi j hj (by rw [← padded_of_evalOf h, ← padded_of_evalOf h', he])

/-- **The last block gives the evaluation's length and digest.** -/
theorem WF.evalAt_eq {d : Dict} {ns : Array Node} (hw : WF d ns) (L : ℕ) {i : ℕ}
    (hi : i < ns.size) :
    evalAt ns L i = (evalOf L (view ns (L + rate) i)).map fun e ↦ (e.1.length, e.2) := by
  unfold evalAt evalOf view
  by_cases hp : (nodeAt ns i).parent < i
  · have hl := hw.len i hi
    rw [pathBytes_of_lt hp] at hl ⊢
    rw [List.length_append, length_blockBytes] at hl
    by_cases hL : (nodeAt ns i).len ≤ L + rate
    · have hc : cut (L + rate) (pathBytes ns (nodeAt ns i).parent [] ++
          blockBytes (nodeAt ns (nodeAt ns i).parent).out (nodeAt ns i).inp) =
          some (pathBytes ns (nodeAt ns i).parent [] ++
            blockBytes (nodeAt ns (nodeAt ns i).parent).out (nodeAt ns i).inp) := by
        rw [cut, List.length_append, length_blockBytes, ← hl]
        simp [hL]
      rw [hc, Option.bind_some, keccakUnpaddedFast_eq, keccakUnpadded_append
        (length_pathBytes_mod _ _) (length_blockBytes _ _), ← keccakUnpaddedFast_eq]
      simp only [hp, hL, and_self, ↓reduceIte]
      cases keccakUnpaddedFast (blockBytes (nodeAt ns (nodeAt ns i).parent).out (nodeAt ns i).inp)
      · rfl
      · rename_i r
        have hlen : (nodeAt ns i).len - rate + r.length =
            (pathBytes ns (nodeAt ns i).parent [] ++ r).length := by
          rw [List.length_append, hl]
          omega
        simp only [Option.bind_some, Option.map_some, hlen]
        split <;> rfl
    · have hc : cut (L + rate) (pathBytes ns (nodeAt ns i).parent [] ++
          blockBytes (nodeAt ns (nodeAt ns i).parent).out (nodeAt ns i).inp) = none := by
        rw [cut, List.length_append, length_blockBytes, ← hl]
        simp [hL]
      simp [hc, hL]
  · rw [pathBytes_of_not_lt hp]
    simp [hp, cut, keccakUnpaddedFast_eq, keccakUnpadded_nil]

/-- An evaluation's message is its path's bytes' prefix. -/
theorem take_of_evalOf {ns : Array Node} {L B i : ℕ} {e : Bytes × Digest256}
    (h : evalOf L (view ns B i) = some e) : (pathBytes ns i []).take e.1.length = e.1 := by
  rw [← padded_of_evalOf h, Rpm.padded_prefix]

/-! ## The index -/

/-- Index path `i`'s evaluation: its key is set to `i + 2` if empty, to `1` (several) if not. -/
def preStep (ns : Array Node) (L i : ℕ) (d : Dict) : Dict :=
  match evalAt ns L i with
  | some (len, dg) =>
    let k := tagKey tagPre (digestKey dg len)
    d.set k (if d.get k = 0 then i + 2 else 1)
  | none => d

/-- Index paths `n - 1`, …, `0`, newest first. -/
def preIndex (ns : Array Node) (L : ℕ) : ℕ → Dict → Dict
  | 0, d => d
  | n + 1, d => preIndex ns L n (preStep ns L n d)

/-- **`preimageIn`, on the dictionary**: the message of the one path at a digest and a length. -/
def preimageInD (d : Dict) (ns : Array Node) (dg : Digest256) (len : ℕ) : Option Bytes :=
  let c := d.get (tagKey tagPre (digestKey dg len))
  if c < 2 then none else some ((pathBytes ns (c - 2) []).take len)

/-- **`transcriptIndex`, on the dictionary**: the replay, then the index of its paths. -/
def transcriptIndexD (T : List (PermutationQuery KeccakState × KeccakState)) (L : ℕ)
    (d : Dict) : Dict × Array Node :=
  match replayInit d with
  | (d, ns) =>
    match replayD T d ns with
    | (d, ns) => (preIndex ns L ns.size d, ns)

theorem transcriptIndexD_eq (T : List (PermutationQuery KeccakState × KeccakState)) (L : ℕ)
    (d : Dict) : transcriptIndexD T L d =
      (preIndex (replayD T (replayInit d).1 (replayInit d).2).2 L
        (replayD T (replayInit d).1 (replayInit d).2).2.size
        (replayD T (replayInit d).1 (replayInit d).2).1,
      (replayD T (replayInit d).1 (replayInit d).2).2) := rfl

/-- `transcriptIndex`'s leaves, on the dictionary. -/
def leavesInD (d : Dict) (ns : Array Node) (w h : ℕ) (root : Digest256) : Array (List K) :=
  subtreeLeavesWith (preimageInD d ns) w h root

/-! ## Correctness -/

theorem hitsOf_append_singleton (l : List (Bytes × Digest256)) (e : Bytes × Digest256)
    (k : List UInt64 × ℕ) :
    hitsOf (l ++ [e]) k = (hitsOf l k).merge (if hitKey e = k then .one e.1 else .none) := by
  induction l with
  | nil => simp [hitsOf]
  | cons p l ih => rw [List.cons_append, hitsOf, hitsOf, ih, Hits.merge_assoc]

/-- What code `c` of table `tagPre` stands for at a digest and a length, the paths from `n` on
visited: nothing, several paths, or path `j` alone. -/
def Rep (ns : Array Node) (L n c : ℕ) (h : Hits) (dg : Digest256) (len : ℕ) : Prop :=
  (c = 0 ∧ h = .none) ∨ (c = 1 ∧ h = .many) ∨
    ∃ j m, c = j + 2 ∧ n ≤ j ∧ j < ns.size ∧ evalOf L (view ns (L + rate) j) = some (m, dg) ∧
      m.length = len ∧ h = .one m

/-- Table `tagPre` of `d` indexes the evaluations `Q`, of the paths from `n` on. -/
def Inv (ns : Array Node) (L n : ℕ) (d : Dict) (Q : List (Bytes × Digest256)) : Prop :=
  ∀ dg len, Rep ns L n (d.get (tagKey tagPre (digestKey dg len))) (hitsOf Q (dg.toList, len)) dg len

theorem Rep.mono {ns : Array Node} {L n c : ℕ} {h : Hits} {dg : Digest256} {len : ℕ}
    (hr : Rep ns L (n + 1) c h dg len) : Rep ns L n c h dg len := by
  rcases hr with hr | hr | ⟨j, m, h1, h2, h3⟩
  · exact .inl hr
  · exact .inr (.inl hr)
  · exact .inr (.inr ⟨j, m, h1, by omega, h3⟩)

theorem Inv.step {d₀ : Dict} {ns : Array Node} (hw : WF d₀ ns) {L n : ℕ} (hn : n < ns.size)
    {d : Dict} {Q : List (Bytes × Digest256)} (hI : Inv ns L (n + 1) d Q) :
    Inv ns L n (preStep ns L n d) (Q ++ (evalOf L (view ns (L + rate) n)).toList) := by
  intro dg len
  unfold preStep
  rw [hw.evalAt_eq L hn]
  cases he : evalOf L (view ns (L + rate) n) with
  | none =>
    simp only [Option.map_none, Option.toList_none, List.append_nil]
    exact (hI dg len).mono
  | some e =>
    obtain ⟨m, dg₀⟩ := e
    simp only [Option.map_some, Option.toList_some, hitsOf_append_singleton, hitKey,
      Prod.mk.injEq]
    by_cases hk : dg₀ = dg ∧ m.length = len
    · obtain ⟨rfl, rfl⟩ := hk
      simp only [Dict.get_set, and_self, ↓reduceIte]
      rcases hI dg₀ m.length with ⟨hc, hh⟩ | ⟨hc, hh⟩ | ⟨j, m', hc, hj, hjs, hj', hl, hh⟩
      · rw [hc, hh]
        exact .inr (.inr ⟨n, m, by simp, le_rfl, hn, he, rfl, by simp⟩)
      · rw [hc, hh]
        exact .inr (.inl ⟨rfl, by simp⟩)
      · have hne : m' ≠ m := fun h ↦ by
          have := hw.evalOf_inj hjs hn hj' he h
          omega
        rw [hc, hh]
        exact .inr (.inl ⟨by simp, by simp [hne]⟩)
    · have hk' : ¬(dg₀.toList = dg.toList ∧ m.length = len) :=
        fun h ↦ hk ⟨Vector.toList_inj.mp h.1, h.2⟩
      have hd : tagKey tagPre (digestKey dg len) ≠ tagKey tagPre (digestKey dg₀ m.length) :=
        fun h ↦ hk (by
          obtain ⟨-, h⟩ := (tagKey_inj (by decide) (by decide)).mp h
          obtain ⟨h1, h2⟩ := digestKey_inj.mp h
          exact ⟨h1.symm, h2.symm⟩)
      simp only [hk', ↓reduceIte, Hits.merge_none, Dict.get_set_of_ne _ _ hd]
      exact (hI dg len).mono

theorem Inv.preIndex {d₀ : Dict} {ns : Array Node} (hw : WF d₀ ns) (L : ℕ) :
    ∀ n ≤ ns.size, ∀ (d : Dict) (Q : List (Bytes × Digest256)), Inv ns L n d Q →
      Inv ns L 0 (Direct.preIndex ns L n d)
        (Q ++ (List.range n).reverse.filterMap fun i ↦ evalOf L (view ns (L + rate) i))
  | 0, _, d, Q, hI => by simpa [Direct.preIndex] using hI
  | n + 1, hn, d, Q, hI => by
    have h := Inv.preIndex hw L n (by omega) _ _ (hI.step hw (by omega))
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.filterMap_cons]
    rw [List.append_assoc] at h
    cases he : evalOf L (view ns (L + rate) n) <;> simp only [he] at h ⊢ <;> exact h

/-- An evaluation's message is distinct from every other's. -/
theorem WF.pairwise {d : Dict} {ns : Array Node} (hw : WF d ns) (L : ℕ) :
    ((views ns (L + rate)).filterMap (evalOf L)).Pairwise fun a b ↦ a.1 ≠ b.1 := by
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

theorem keeps_preIndex (ns : Array Node) (L : ℕ) :
    ∀ (n : ℕ) (d : Dict), Keeps [tagPre] d (preIndex ns L n d)
  | 0, d => Keeps.refl _ _
  | n + 1, d => by
    refine Keeps.trans ?_ (keeps_preIndex ns L n _)
    unfold preStep
    split
    · exact Keeps.set (by decide) List.mem_cons_self _ _ _
    · exact Keeps.refl _ _

theorem keeps_transcriptIndexD (T : List (PermutationQuery KeccakState × KeccakState)) (L : ℕ)
    (d : Dict) : Keeps [tagIn, tagOut, tagCap, tagPre] d (transcriptIndexD T L d).1 := by
  refine (((Keeps.set (by decide) (by simp) _ _ _).trans (keeps_replayD T _ _)).mono
    (by simp)).trans ((keeps_preIndex _ _ _ _).mono (by simp))

/-- **The dictionary's preimage index answers as `transcriptIndex`.** -/
theorem preimageInD_transcriptIndexD (T : List (PermutationQuery KeccakState × KeccakState))
    (L : ℕ) {d : Dict} (hi : Fresh d tagIn) (ho : Fresh d tagOut) (hc : Fresh d tagCap)
    (hp : Fresh d tagPre) (dg : Digest256) (len : ℕ) :
    preimageInD (transcriptIndexD T L d).1 (transcriptIndexD T L d).2 dg len =
      preimageIn (transcriptIndex T L) dg len := by
  obtain ⟨hs, hw⟩ := replayD_sim (B := L + rate) T (Sim.init _ hi ho hc) (WF.init hc)
  have hp' : Fresh (replayD T (replayInit d).1 (replayInit d).2).1 tagPre :=
    ((Keeps.set (by decide) (by simp) _ _ _).trans (keeps_replayD T _ _)).fresh
      (ts := [tagIn, tagOut, tagCap]) (by decide) (by decide) hp
  rw [transcriptIndexD_eq]
  generalize replayD T (replayInit d).1 (replayInit d).2 = r at hs hw hp' ⊢
  obtain ⟨d', ns⟩ := r
  dsimp only at hs hw hp' ⊢
  have hP := keccakEvaluationsFast_eq_views T L hs
  have hI := Inv.preIndex hw L ns.size le_rfl d' [] fun dg len ↦ .inl ⟨hp' _, rfl⟩
  have hQ : (List.range ns.size).reverse.filterMap (fun i ↦ evalOf L (view ns (L + rate) i)) =
      keccakEvaluationsFast T L := by
    rw [hP, views, List.filterMap_map]
    rfl
  rw [List.nil_append, hQ] at hI
  rw [transcriptIndex, preimageIn_preimageIndex, answerPairs_firstAnswers,
    answerPairs_self (hP ▸ hw.pairwise L), preimage_eq_hitsOf]
  unfold preimageInD
  rcases hI dg len with ⟨hc, hh⟩ | ⟨hc, hh⟩ | ⟨j, m, hc, -, -, hj, hl, hh⟩
  · simp [hc, hh, Hits.toOption]
  · simp [hc, hh, Hits.toOption]
  · simp only [hc, hh, Hits.toOption, Nat.add_sub_cancel, show ¬j + 2 < 2 by omega, ↓reduceIte]
    rw [← hl, take_of_evalOf hj]

/-- The dictionary's leaves are `transcriptIndex`'s. -/
theorem leavesInD_transcriptIndexD (T : List (PermutationQuery KeccakState × KeccakState))
    (L : ℕ) {d : Dict} (hi : Fresh d tagIn) (ho : Fresh d tagOut) (hc : Fresh d tagCap)
    (hp : Fresh d tagPre) (w h : ℕ) (root : Digest256) :
    leavesInD (transcriptIndexD T L d).1 (transcriptIndexD T L d).2 w h root =
      leavesIn (transcriptIndex T L) w h root := by
  unfold leavesInD leavesIn
  congr 1
  funext dg len
  exact preimageInD_transcriptIndexD T L hi ho hc hp dg len

end

end LeanVM.Extraction.AS.Direct
