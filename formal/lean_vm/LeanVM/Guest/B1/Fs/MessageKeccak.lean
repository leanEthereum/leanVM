/-
  LeanVM.Guest.B1.Fs.MessageKeccak

  `opening_message`'s `KECCAK`s are exact: each permutation continues the carried sponge.
-/

module

public import LeanVM.Guest.B1.Fs.SqueezePointKeccak

/-!
# `opening_message`'s chain

`opening_message__L{n}_L1` absorbs `n` stream words and a grinding nonce, `n + 1` scalars, in blocks
of four (`omBody n`, checked for the six deployed messages by one kernel evaluation, `om_family`).
Block `j` (`j ≤ n / 4`, `omC n j` scalars, the last one the rest) loads each scalar from the
cursor, copies it and sets its tag (the words also stored at `out`), the first block then sets the
padding run, and the block's permutation continues the token `omTok j` into the values
`omO n j`, `+ 1`, `+ 2`; the last block's are returned through copies.

`opening_message_keccakExact`: on a node whose path holds on a reader `rdm` of the memory, reading
the words `xs` and the nonce `nn` at its cursor, returning the cells of `omState` (what
`MeaningOpeningMessage.sound` gives), its incoming token naming `S`, each permutation's token naming
its output and the non-last permutations' cells their output's, the `KECCAK`s are exact on `rd`.
Permutation `j` is `keccakExact_perm` on the sponge `omSt S xs nn j`: the first `4j + 4` scalars
absorbed on `S`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.EndExec

@[expose] public section

/-! ## The template -/

/-- Block `j`'s number of scalars: four before the last block, the rest in it. -/
def omC (n j : ℕ) : ℕ := if j < n / 4 then 4 else n + 1 - 4 * (n / 4)

/-- Block `j`'s first value. -/
def omV (j : ℕ) : ℕ := if j = 0 then 3 else 6 + 15 * j

/-- Block `j`'s permutation's first written value. -/
def omO (n j : ℕ) : ℕ := 6 + 15 * j + 3 * omC n j

/-- The padding run's first zero. -/
def omZ (n : ℕ) : ℕ := 4 + 3 * omC n 0

/-- Block `j`'s incoming token: the parameter `0`, then the token the block before wrote. -/
def omTok : ℕ → V
  | 0 => .n 0
  | j + 1 => .n (20 + 15 * j)

/-- Scalar `p` of block `j`: a word loaded from the cursor, copied, tagged and stored at `out`, or
the nonce, copied and tagged. -/
def omScal (n j p : ℕ) : List Atom :=
  if 4 * j + p < n then
    [.load (.n (omV j + 3 * p)) (.n 1) (4 * j + p), .copy (.n (omV j + 3 * p + 1)) (.n (omV j + 3 * p)),
      .const (.n (omV j + 3 * p + 2)) (word 0 1), .load (.n (omV j + 3 * p)) (.n 2) (4 * j + p)]
  else
    [.load (.n (omV j + 3 * p)) (.n 1) n, .copy (.n (omV j + 3 * p + 1)) (.n (omV j + 3 * p)),
      .const (.n (omV j + 3 * p + 2)) (word 0 4)]

/-- Block `j`'s rate values: each scalar's copy and tag. -/
def omRate (n j : ℕ) : List V :=
  (List.range (omC n j)).flatMap fun p ↦ [.n (omV j + 3 * p + 1), .n (omV j + 3 * p + 2)]

/-- Block `j`'s permutation. -/
def omPerm (n j : ℕ) : Atom :=
  .keccak (permIns (omC n j) (omRate n j) (omZ n)) (omTok j) [.n (omO n j), .n (omO n j + 1), .n (omO n j + 2)]
    0 fsFlags

/-- The padding run, set in the first block. -/
def omPad (n j : ℕ) : List Atom :=
  if j = 0 then [.const (.n (omZ n - 1)) (word 1 0), .const (.n (omZ n)) (word 0 0), .const (.n (omZ n + 1)) (word 0 0)]
  else []

/-- Block `j`. -/
def omBlock (n j : ℕ) : List Atom :=
  (List.range (omC n j)).flatMap (omScal n j) ++ omPad n j ++ [omPerm n j]

/-- The last permutation's value `0`, then the returns: its three cells copied, the cursor past the
nonce. -/
def omTail (n : ℕ) : List Atom :=
  [.copy (.n (omO n (n / 4) + 3)) (.n (omO n (n / 4))), .copy (.n (omO n (n / 4) + 4)) (.n (omO n (n / 4) + 1)),
    .copy (.n (omO n (n / 4) + 5)) (.n (omO n (n / 4) + 2)), .const (.n (omO n (n / 4) + 6)) (word (2 ^ (n + 1)) 0),
    .mul (.n (omO n (n / 4) + 7)) (.n 1) (.n (omO n (n / 4) + 6)),
    .copy (.n (omO n (n / 4) + 8)) (.n (omO n (n / 4) + 7))]

/-- `opening_message__L{n}_L1`'s atoms. -/
def omAtoms (n : ℕ) : List Atom := (List.range (n / 4 + 1)).flatMap (omBlock n) ++ omTail n

/-- `opening_message__L{n}_L1`'s returned values. -/
def omRets (n : ℕ) : List V :=
  [.n (omO n (n / 4) + 3), .n (omO n (n / 4) + 4), .n (omO n (n / 4) + 5), .n (omO n (n / 4) + 8)]

/-- `opening_message__L{n}_L1`'s body. -/
def omBody (n : ℕ) : List Stmt := (omAtoms n).map .atom ++ [.ret (omRets n)]

/-- **The deployed `opening_message__L{n}_L1` are the template.** -/
theorem om_family : coreRunB [idx% «opening_message__L1_L1», idx% «opening_message__L6_L1»,
      idx% «opening_message__L8_L1», idx% «opening_message__L12_L1», idx% «opening_message__L20_L1»,
      idx% «opening_message__L36_L1»] (fun i ↦ omName (omDeployed.getD i (0, 0)))
    (shapeB [.n 0, .n 1, .n 2] fun i ↦ omBody (omDeployed.getD i (0, 0)).1) = true := by
  decide +kernel

/-! ## The sponge before each permutation -/

/-- **The sponge before permutation `j`**: the first `4j + 4` scalars absorbed on `S`. -/
def omSt (S : KeccakState) (xs : List E) (nn : E) (j : ℕ) : Fs :=
  (⟨S, []⟩ : Fs).absorbPairs ((omPairs xs (some nn)).take (4 * j + 4))

theorem omPairs_length (xs : List E) (nn : E) : (omPairs xs (some nn)).length = xs.length + 1 := by
  simp [omPairs]

/-- Scalar `k` of a message: word `k`, then the nonce. -/
theorem omPairs_getD (xs : List E) (nn : E) (k : ℕ) (hk : k ≤ xs.length) :
    (omPairs xs (some nn)).getD k (0, 0) = if k < xs.length then (xs.getD k 0, dsObserve) else (nn, dsPowNonce) := by
  simp only [omPairs, List.getD_eq_getElem?_getD]
  split_ifs with h
  · rw [List.getElem?_append_left (by simpa using h)]
    simp [List.getElem?_map, List.getElem?_eq_getElem h]
  · have : k = xs.length := by omega
    subst this
    rw [List.getElem?_append_right (by simp)]
    simp

/-- Absorbing after a full queue permutes it first. -/
theorem Fs.absorbPairs_full (s : Fs) (hs : s.pend.length = 4) (c : E × ℕ) (cs : List (E × ℕ))
    (hc : cs.length ≤ 3) : s.absorbPairs (c :: cs) = ⟨s.perm, c :: cs⟩ := by
  have h1 : s.absorb c.1 c.2 = ⟨s.perm, [c]⟩ := by
    simp [Fs.absorb, hs, rateScalars]
  rw [Fs.absorbPairs, List.foldl_cons]
  change (s.absorb c.1 c.2).absorbPairs cs = _
  rw [h1, Fs.absorbPairs_short _ _ (by simp; omega)]
  rfl

theorem omSt_zero (S : KeccakState) (xs : List E) (nn : E) :
    omSt S xs nn 0 = ⟨S, (omPairs xs (some nn)).take 4⟩ := by
  rw [omSt, Fs.absorbPairs_short _ _ (by simp)]
  rfl

theorem omSt_succ (S : KeccakState) (xs : List E) (nn : E) (j : ℕ)
    (h : 4 * j + 4 < (omPairs xs (some nn)).length) (hp : (omSt S xs nn j).pend.length = 4) :
    omSt S xs nn (j + 1) = ⟨(omSt S xs nn j).perm, ((omPairs xs (some nn)).drop (4 * j + 4)).take 4⟩ := by
  have ht : (omPairs xs (some nn)).take (4 * (j + 1) + 4) =
      (omPairs xs (some nn)).take (4 * j + 4) ++ ((omPairs xs (some nn)).drop (4 * j + 4)).take 4 := by
    rw [show 4 * (j + 1) + 4 = (4 * j + 4) + 4 by ring, List.take_add]
  obtain ⟨c, cs, hcs⟩ : ∃ c cs, ((omPairs xs (some nn)).drop (4 * j + 4)).take 4 = c :: cs := by
    cases hl : ((omPairs xs (some nn)).drop (4 * j + 4)).take 4 with
    | nil => simp at hl; omega
    | cons c cs => exact ⟨c, cs, rfl⟩
  have hl : cs.length ≤ 3 := by
    have := List.length_take_le 4 ((omPairs xs (some nn)).drop (4 * j + 4))
    rw [hcs, List.length_cons] at this; omega
  rw [omSt, ht, Fs.absorbPairs, List.foldl_append, ← Fs.absorbPairs, ← Fs.absorbPairs, ← omSt, hcs,
    Fs.absorbPairs_full _ hp c cs hl]

/-- **The waiting scalars before permutation `j`**: the block of four from scalar `4j`. -/
theorem omSt_pend (S : KeccakState) (xs : List E) (nn : E) :
    ∀ j, 4 * j < (omPairs xs (some nn)).length →
      (omSt S xs nn j).pend = ((omPairs xs (some nn)).drop (4 * j)).take 4
  | 0, _ => by rw [omSt_zero]; rfl
  | j + 1, h => by
    have ih := omSt_pend S xs nn j (by omega)
    have hp : (omSt S xs nn j).pend.length = 4 := by
      rw [ih, List.length_take, List.length_drop]; omega
    rw [omSt_succ S xs nn j (by omega) hp]
    rfl

/-- The last permutation is the message's (`omState`). -/
theorem omSt_last (S : KeccakState) (xs : List E) (nn : E) :
    (omSt S xs nn (xs.length / 4)).perm = omState S xs (some nn) := by
  rw [omSt, List.take_of_length_le (by rw [omPairs_length]; omega), absorbPairs_omPairs]

/-! ## Facts about the template -/

theorem omC_le (n j : ℕ) : omC n j ≤ 4 := by unfold omC; split_ifs <;> omega

/-- A block's scalars are scalars of the message. -/
theorem omC_bound {n j : ℕ} (hj : j ≤ n / 4) : 4 * j + omC n j ≤ n + 1 := by
  unfold omC; split_ifs <;> omega

/-- The block of four from scalar `4j`, as a map over the block's places. -/
theorem omChunk_eq {xs : List E} {nn : E} {j : ℕ} (hj : j ≤ xs.length / 4) :
    ((omPairs xs (some nn)).drop (4 * j)).take 4 =
      (List.range (omC xs.length j)).map fun p ↦ (omPairs xs (some nn)).getD (4 * j + p) (0, 0) := by
  have hb := omC_bound (n := xs.length) hj
  have hlen : (((omPairs xs (some nn)).drop (4 * j)).take 4).length = omC xs.length j := by
    rw [List.length_take, List.length_drop, omPairs_length]
    unfold omC at hb ⊢; split_ifs at hb ⊢ <;> omega
  refine List.ext_getElem (by rw [hlen, List.length_map, List.length_range]) fun p h1 h2 ↦ ?_
  rw [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem]
  rfl

/-- `fs_perm`'s message values over a rate of `c` scalars, on the padding run's zeros. -/
theorem permIns_map {σ : Val} {c : ℕ} (hc : c ≤ 4) {rate : List V} (hr : rate.length = 2 * c) {z : ℕ}
    (hz : σ (.n z) = 0) (hz1 : σ (.n (z + 1)) = 0) :
    (permIns c rate z).map σ = rate.map σ ++ List.replicate (9 - 2 * c) 0 := by
  have ht : rate.take (2 * c) = rate := List.take_of_length_le (by omega)
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4) with rfl | rfl | rfl | rfl | rfl
  · simp at hr; subst hr; simp [permIns, hz, hz1]
  all_goals simp only [Nat.mul_one, Nat.reduceMul] at ht; simp [permIns, ht, hz, hz1]

/-! ## The node lemma -/

/-- **A node of the template is exact**: on a path holding on `rdm`, reading the words `xs` and the
nonce `nn` at its cursor, its incoming token naming `S`, permutation `j < n / 4`'s cells and token
those of its output, the last permutation's token naming `omState` and the returned cells its. -/
theorem om_keccakExact_of {n : ℕ} {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hb : fn.body = omBody n) {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ fn.body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ) {S : KeccakState} {xs : List E} {nn : E}
    (hlen : xs.length = n) (hxs : ReadsAt rdm (σ (.n 1)) xs) (hnn : LoadHolds rdm (σ (.n 1)) n nn)
    (hout : (vs.map σ).take 2 = [challengeOf (omState S xs (some nn)), powCell (omState S xs (some nn))])
    (hS : rd.TokenOf (σ (.n 0)) S)
    (htok : ∀ j < n / 4, rd.TokenOf (σ (.n (20 + 15 * j))) (omSt S xs nn j).perm)
    (hcells : ∀ j < n / 4, σ (.n (18 + 15 * j)) = challengeOf (omSt S xs nn j).perm ∧
      σ (.n (19 + 15 * j)) = powCell (omSt S xs nn j).perm)
    (hlast : rd.TokenOf (σ (.n (omO n (n / 4) + 2))) (omState S xs (some nn))) :
    KeccakExactAt coreProgram rd f σ := by
  subst hlen
  have hw0 := hw
  rw [hb, omBody, walk_atoms_ret] at hw0
  obtain ⟨rfl, rfl⟩ := Out.ret.inj hw0
  have hat : ∀ a ∈ omAtoms xs.length, a.Holds rdm σ := fun a ha ↦ hes (.atom a) (List.mem_map_of_mem ha)
  have hblk : ∀ j ≤ xs.length / 4, ∀ a ∈ omBlock xs.length j, a.Holds rdm σ := fun j hj a ha ↦
    hat a (List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by omega), ha⟩))
  have htl : ∀ a ∈ omTail xs.length, a.Holds rdm σ := fun a ha ↦ hat a (List.mem_append_right _ ha)
  -- The padding run's zeros.
  have hpad : ∀ a ∈ omPad xs.length 0, a.Holds rdm σ := fun a ha ↦
    hblk 0 (Nat.zero_le _) a (List.mem_append_left _ (List.mem_append_right _ ha))
  have hz : σ (.n (omZ xs.length)) = 0 :=
    (hpad (.const (.n (omZ xs.length)) (word 0 0)) (by simp [omPad])).trans word_zero
  have hz1 : σ (.n (omZ xs.length + 1)) = 0 :=
    (hpad (.const (.n (omZ xs.length + 1)) (word 0 0)) (by simp [omPad])).trans word_zero
  -- Each scalar's rate cells.
  have hscal : ∀ j ≤ xs.length / 4, ∀ p < omC xs.length j,
      σ (.n (omV j + 3 * p + 1)) = ((omPairs xs (some nn)).getD (4 * j + p) (0, 0)).1 ∧
        σ (.n (omV j + 3 * p + 2)) = word 0 ((omPairs xs (some nn)).getD (4 * j + p) (0, 0)).2 := by
    intro j hj p hp
    have hk : 4 * j + p ≤ xs.length := by have := omC_bound (n := xs.length) hj; omega
    have hs : ∀ a ∈ omScal xs.length j p, a.Holds rdm σ := fun a ha ↦
      hblk j hj a (List.mem_append_left _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨p, List.mem_range.mpr hp, ha⟩)))
    rw [omPairs_getD xs nn _ hk]
    unfold omScal at hs
    split_ifs at hs ⊢ with h
    · have hld : σ (.n (omV j + 3 * p)) = xs.getD (4 * j + p) 0 := by
        have h1 := hs (.load (.n (omV j + 3 * p)) (.n 1) (4 * j + p)) (by simp)
        have h2 := hxs (4 * j + p) h
        rw [loadHolds_unique h1 h2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
        rfl
      refine ⟨?_, hs (.const (.n (omV j + 3 * p + 2)) (word 0 1)) (by simp)⟩
      rw [← hld]
      exact hs (.copy (.n (omV j + 3 * p + 1)) (.n (omV j + 3 * p))) (by simp)
    · have hld : σ (.n (omV j + 3 * p)) = nn :=
        loadHolds_unique (hs (.load (.n (omV j + 3 * p)) (.n 1) xs.length) (by simp)) hnn
      refine ⟨?_, hs (.const (.n (omV j + 3 * p + 2)) (word 0 4)) (by simp)⟩
      rw [← hld]
      exact hs (.copy (.n (omV j + 3 * p + 1)) (.n (omV j + 3 * p))) (by simp)
  -- The message words of permutation `j`.
  have hmsg : ∀ j ≤ xs.length / 4,
      (permIns (omC xs.length j) (omRate xs.length j) (omZ xs.length)).map σ =
        permMsgs (omSt S xs nn j).pend := by
    intro j hj
    have hp4 : 4 * j < (omPairs xs (some nn)).length := by rw [omPairs_length]; omega
    rw [omSt_pend S xs nn j hp4, omChunk_eq hj, ← tagMsgs_eq _ (by simpa using omC_le _ _), tagMsgs,
      permIns_map (omC_le _ _) (by simp [omRate, Nat.mul_comm]) hz hz1, List.length_map, List.length_range, omRate,
      List.map_flatMap, List.flatMap_map]
    congr 1
    refine List.flatMap_congr fun p hp ↦ ?_
    obtain ⟨h1, h2⟩ := hscal j hj p (List.mem_range.mp hp)
    simp only [List.map_cons, List.map_nil, h1, h2]
  -- The exact permutations.
  refine keccakExactAt_of_find hf hw fun a ha hk ↦ ?_
  obtain ⟨b, ha', he⟩ := List.mem_map.mp ha
  obtain rfl := Ev.atom.inj he
  simp only [omAtoms, List.mem_append, List.mem_flatMap, List.mem_range] at ha'
  rcases ha' with ⟨j, hj, ha'⟩ | ha'
  swap
  · simp only [omTail, List.mem_cons, List.not_mem_nil, or_false] at ha'
    rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Atom.isKeccak] at hk
  simp only [omBlock, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at ha'
  rcases ha' with (⟨p, -, ha'⟩ | ha') | rfl
  · unfold omScal at ha'
    split_ifs at ha' <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha' <;>
      rcases ha' with rfl | rfl | rfl | rfl <;> simp [Atom.isKeccak] at hk
  · unfold omPad at ha'
    split_ifs at ha'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
      rcases ha' with rfl | rfl | rfl <;> simp [Atom.isKeccak] at hk
    · simp at ha'
  -- Permutation `j`, on the sponge before it.
  have hj' : j ≤ xs.length / 4 := by omega
  have hp4 : 4 * j < (omPairs xs (some nn)).length := by rw [omPairs_length]; omega
  have hplen : (omSt S xs nn j).pend.length ≤ 4 := by
    rw [omSt_pend S xs nn j hp4]; exact List.length_take_le _ _
  have hin : rd.TokenOf (σ (omTok j)) (omSt S xs nn j).state := by
    cases j with
    | zero => rw [omSt_zero]; exact hS
    | succ i =>
      have hi : i < xs.length / 4 := by omega
      have hp : (omSt S xs nn i).pend.length = 4 := by
        rw [omSt_pend S xs nn i (by rw [omPairs_length]; omega), List.length_take, List.length_drop,
          omPairs_length]
        omega
      rw [omSt_succ S xs nn i (by rw [omPairs_length]; omega) hp]
      exact htok i hi
  rcases Nat.lt_or_ge j (xs.length / 4) with hlt | hge
  · -- A block of four: its cells and token as the hypotheses give them.
    have hc : omC xs.length j = 4 := by simp [omC, hlt]
    have ho : omO xs.length j = 18 + 15 * j := by rw [omO, hc]; ring
    unfold omPerm
    rw [ho]
    exact keccakExact_perm hplen (hmsg j hj') hin (hcells j hlt).1
      (by rw [show 18 + 15 * j + 1 = 19 + 15 * j by ring]; exact (hcells j hlt).2)
      (by rw [show 18 + 15 * j + 2 = 20 + 15 * j by ring]; exact htok j hlt)
  · -- The last block: its cells returned, its token named.
    obtain rfl : j = xs.length / 4 := by omega
    have hcp : ∀ d s, Atom.copy d s ∈ omTail xs.length → σ d = σ s := fun d s h ↦ htl _ h
    have h3 := hcp (.n (omO xs.length (xs.length / 4) + 3)) (.n (omO xs.length (xs.length / 4))) (by simp [omTail])
    have h4 := hcp (.n (omO xs.length (xs.length / 4) + 4)) (.n (omO xs.length (xs.length / 4) + 1))
      (by simp [omTail])
    simp only [omRets, List.map_cons, List.map_nil, List.take_succ_cons, List.take_zero, List.cons.injEq,
      and_true] at hout
    rw [← omSt_last] at hout hlast
    unfold omPerm
    exact keccakExact_perm hplen (hmsg _ hj') hin (h3.symm.trans hout.1) (h4.symm.trans hout.2) hlast

/-- **`opening_message`'s `KECCAK`s are exact**, at every deployed message: on a node whose path holds
on a reader `rdm` of the memory, reading the words `xs` and the nonce `nn` at its cursor, returning
the cells of `omState`, its incoming token naming `S`, each permutation's token naming its output and
the non-last permutations' cells their output's. -/
theorem opening_message_keccakExact {p : ℕ × ℕ} (hp : p ∈ omDeployed) {fn : Fn}
    (hf : coreProgram.find? (omName p) = some fn) {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ fn.body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ) {S : KeccakState} {xs : List E} {nn : E}
    (hlen : xs.length = p.1) (hxs : ReadsAt rdm (σ (.n 1)) xs) (hnn : LoadHolds rdm (σ (.n 1)) p.1 nn)
    (hout : (vs.map σ).take 2 = [challengeOf (omState S xs (some nn)), powCell (omState S xs (some nn))])
    (hS : rd.TokenOf (σ (.n 0)) S)
    (htok : ∀ j < p.1 / 4, rd.TokenOf (σ (.n (20 + 15 * j))) (omSt S xs nn j).perm)
    (hcells : ∀ j < p.1 / 4, σ (.n (18 + 15 * j)) = challengeOf (omSt S xs nn j).perm ∧
      σ (.n (19 + 15 * j)) = powCell (omSt S xs nn j).perm)
    (hlast : rd.TokenOf (σ (.n (omO p.1 (p.1 / 4) + 2))) (omState S xs (some nn))) :
    KeccakExactAt coreProgram rd (omName p) σ := by
  obtain ⟨i, hi, rfl⟩ : ∃ i < 6, omDeployed.getD i (0, 0) = p := by
    simp only [omDeployed, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, by omega, rfl⟩, ⟨1, by omega, rfl⟩, ⟨2, by omega, rfl⟩, ⟨3, by omega, rfl⟩, ⟨4, by omega, rfl⟩,
      ⟨5, by omega, rfl⟩]
  obtain ⟨fn', hf', -, hb⟩ := coreRunB_shape om_family (i := i) (by simpa using hi)
  rw [hf] at hf'
  obtain rfl := Option.some.inj hf'
  exact om_keccakExact_of hf hb hw hes hlen hxs hnn hout hS htok hcells hlast

end
end LeanVM.Guest.B1
