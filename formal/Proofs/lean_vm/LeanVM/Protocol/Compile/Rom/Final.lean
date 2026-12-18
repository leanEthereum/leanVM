module

public import LeanVM.Protocol.Compile.Rom.Potential
public import LeanVM.Protocol.Compile.Rom.History
public import LeanVM.Protocol.KeccakHash

/-!
# The final inequality

In a log without failure the decoder's reading agrees with the compiled verifier's run, and an
accepted run from a doomed boundary has potential at least one. In order:

* stability of the decoding without failure (`known_of_set`);
* the final inequality (`final_ineq`).
-/

namespace LeanVM.Protocol.Compile.Rom

@[expose] public section

variable {dw : ℕ} {kit : HashKit dw}

/-!
## Stability of the decoding without failure

`LeanVM.Protocol.Compile.Rom.Potential` reads a log entry by entry. In a log without failure
(`Fail`), that reading agrees with the compiled verifier's run: these are the facts the
final inequality (below) uses.

* `Known σ P ℓ c inf`: the capacity `c` is the capacity of the output of a permutation entry of
  `ℓ`, and every prefix of `ℓ` past that entry decodes it as `inf`; if `inf` is in the middle of
  a commitment, the entry's input ends with the root's first scalar (`HalfOk`). Once a capacity is
  decoded its decoding is fixed (`known_of_set`): only an entry whose output has that capacity
  could change it, and the capacities of outputs are distinct.
* `duplex_read`: if the state's capacity `c` is `Known` and the log answers the permutation input
  `duplexOf c ps` of the waiting scalars `ps`, the decoder reads that entry with `c`'s decoding,
  consuming `ps`: its record is among the log's records, and the output's decoding is `Known`.
  The entry comes after the state's (`lt_of_cap`); it is not a seed, whose input has the zero
  capacity; and the commitments its scalars complete read the word extracted from the hash
  entries before it, which is the word extracted from the whole log, every root it absorbs
  being answered before it (`lt_of_rootOf`, `extract_take_eq_off`, `consume_congr`).
* `seed_known`: if the seeding of the statement `x` computes the seed `s₀` through the log's
  answers, the entry that computes it is read as `x`'s seed (`SeedsGen.inj`): the record
  `st (rootH x …) …` of `s₀` is among the log's records, and `s₀`'s decoding is `Known`. The
  seeding's hash entries all come before it (`seed_order`, from `SeedsGen.refs`), and so do the
  entries answering the roots the statement gives, whose words are therefore the whole log's
  (`preWords_take`, from `SeedsGen.preRefs`).
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom

variable {X : Type} {σ : SeedsGen kit X} {P : VerifierProgram Bool}

/-! ### Recording decodings -/

theorem setInfo_of_ne {f : (Fin 9 → UInt64) → Option Info} {c c' : Fin 9 → UInt64}
    (o : Option Info) (h : c' ≠ c) : setInfo f c o c' = f c' := by
  rcases o with _ | j
  · rfl
  · simp [setInfo, h]

theorem setInfo_self (f : (Fin 9 → UInt64) → Option Info) (c : Fin 9 → UInt64) {i : Info} :
    setInfo f c (some i) c = some i := by
  simp [setInfo]

theorem decode_take_succ (σ : SeedsGen kit X) (P : VerifierProgram Bool) (ℓ : Log dw) {j : ℕ} (hj : j <
    ℓ.length) :
    decode σ P (ℓ.take (j + 1)) = decStep σ P (ℓ.take j) (decode σ P (ℓ.take j)) ℓ[j] := by
  rw [← List.take_append_getElem hj]
  exact decode_append σ P _ ℓ[j]

/-- The records of a log extend the records of every prefix. -/
theorem kinds_prefix (σ : SeedsGen kit X) (P : VerifierProgram Bool) (l r : Log dw) :
    (decode σ P l).kinds <+: (decode σ P (l ++ r)).kinds := by
  induction r using List.reverseRecOn with
  | nil => simp
  | append_singleton r e ih =>
    rw [← List.append_assoc]
    rcases e with p | ⟨t, u⟩
    · rw [decode_append_inl]; exact ih
    · rw [kinds_decode_append_inr]
      exact ih.trans (List.prefix_append _ _)

theorem kinds_mem_of_take (σ : SeedsGen kit X) (P : VerifierProgram Bool) (ℓ : Log dw) (j : ℕ)
    {κ : Shape × KeccakState} (h : κ ∈ (decode σ P (ℓ.take j)).kinds) :
    κ ∈ (decode σ P ℓ).kinds := by
  have := kinds_prefix σ P (ℓ.take j) (ℓ.drop j)
  rw [List.take_append_drop] at this
  exact this.subset h

/-! ### Known states -/

/-- A decoding in the middle of a commitment was set by an entry whose input ends with the
root's first scalar. -/
def HalfOk (s : KeccakState) (inf : Info) : Prop :=
  ∀ ht w r k x₀, inf.2 = .half ht w r k x₀ → slotE s 3 = x₀ ∧ slotTag s 3 = 1

/-- The capacity `c` is the capacity of the output of the permutation entry `m` of `ℓ`, and every
prefix of `ℓ` past that entry decodes it as `inf`. -/
def Known (σ : SeedsGen kit X) (P : VerifierProgram Bool) (ℓ : Log dw) (c : Fin 9 → UInt64) (inf : Info) :
    Prop :=
  ∃ (m : ℕ) (hm : m < ℓ.length) (s u : KeccakState), ℓ[m] = .inr (s, u) ∧ capOf u = c ∧
    HalfOk s inf ∧ ∀ j, m < j → j ≤ ℓ.length → (decode σ P (ℓ.take j)).info c = some inf

/-- **Decodings are stable without failure.** -/
theorem known_of_set {ℓ : Log dw} (hf : ¬ Fail σ.toHashRefs ℓ) {m : ℕ} (hm : m < ℓ.length) {s u : KeccakState}
    (hem : ℓ[m] = .inr (s, u)) {inf : Info} (hh : HalfOk s inf)
    (h : (decode σ P (ℓ.take (m + 1))).info (capOf u) = some inf) :
    Known σ P ℓ (capOf u) inf := by
  refine ⟨m, hm, s, u, hem, rfl, hh, fun j hj hjl ↦ ?_⟩
  induction j, hj using Nat.le_induction with
  | base => exact h
  | succ j hmj ih =>
    have hjl' : j < ℓ.length := by omega
    rw [decode_take_succ σ P ℓ hjl']
    rcases hej : ℓ[j] with p | ⟨t', u'⟩
    · exact ih (by omega)
    · show setInfo _ (capOf u') _ (capOf u) = some inf
      rw [setInfo_of_ne _ (fCap_ne hf hm hjl' (by omega) hem hej), ih (by omega)]

/-! ### The waiting scalars of a permutation input -/

/-- The slots of a permutation input up to its first zero tag are its parsed scalars. -/
theorem slot_of_parsePending {t : KeccakState} {i : ℕ} (hi : i < (parsePending t).length) :
    slotE t i = ((parsePending t)[i]).1 ∧ (slotTag t i).toNat = ((parsePending t)[i]).2 := by
  have hi' : i < ((List.range 4).takeWhile fun i ↦ slotTag t i ≠ 0).length := by
    simpa [parsePending] using hi
  have hti : ((List.range 4).takeWhile fun i ↦ slotTag t i ≠ 0)[i] = i := by
    have hpre := List.takeWhile_prefix (fun i ↦ decide (slotTag t i ≠ 0)) (l := List.range 4)
    rw [List.IsPrefix.getElem hpre hi', List.getElem_range]
  simp only [parsePending, List.getElem_map]
  rw [hti]
  exact ⟨rfl, rfl⟩

/-- A consumption that ends in the middle of a commitment ended with the root's first scalar, of
tag `1`, unless nothing was consumed. -/
theorem consume_done_half {W : Digest dw → ℕ → ℕ → Word} :
    ∀ (ps : List (E × ℕ)) (h : List Ev) (pos : Pos) {h' : List Ev} {ht w r : ℕ} {k :
        VerifierProgram Bool}
      {x₀ : E}, consume kit W h pos ps = .done h' (.half ht w r k x₀) →
        ps = [] ∨ ps.getLast? = some (x₀, 1)
  | [], _, _, _, _, _, _, _, _, _ => Or.inl rfl
  | (x, tag) :: rest, h, .node p, h', ht, w, r, k, x₀, hc => by
    right
    simp only [consume] at hc
    split at hc
    · split at hc
      · rcases consume_done_half rest _ _ hc with rfl | hl
        · simp only [consume, Cons.done.injEq] at hc
          exact absurd hc.2 (by simp)
        · rcases rest with _ | ⟨y, rest'⟩
          · simp at hl
          · simpa using hl
      · cases hc
    · split at hc
      · rename_i htag
        rcases rest with _ | ⟨y, rest'⟩
        · simp only [consume, Cons.done.injEq, Pos.half.injEq] at hc
          obtain ⟨-, -, -, -, -, rfl⟩ := hc
          simp [htag]
        · rcases consume_done_half (y :: rest') _ _ hc with h0 | hl
          · simp at h0
          · simpa using hl
      · cases hc
    · split at hc <;> cases hc
    · cases hc
  | (x, tag) :: rest, h, .half ht' w' r' k' x₀', h', ht, w, r, k, x₀, hc => by
    right
    simp only [consume] at hc
    split at hc
    · rcases consume_done_half rest _ _ hc with rfl | hl
      · simp only [consume, Cons.done.injEq] at hc
        exact absurd hc.2 (by simp)
      · rcases rest with _ | ⟨y, rest'⟩
        · simp at hl
        · simpa using hl
    · cases hc

/-- Every decoding in the middle of a commitment comes from an input whose last slot is the
root's first scalar. -/
theorem halfOk_stepF (ℓ : Log dw) (δ : Dec) (t u : KeccakState) {inf : Info}
    (h : (stepF σ P ℓ δ t).2 u = some inf) : HalfOk t inf := by
  intro ht w r k x₀ hinf
  obtain ⟨hh, hpos⟩ := inf
  simp only at hinf
  subst hinf
  unfold stepF at h
  split at h
  · unfold rootStep at h
    split at h <;> simp at h
  · split at h
    · rename_i h0 pos0 _
      generalize hc : consume kit (extract (kit.hashAt ℓ)) h0 pos0 (parsePending t) = c at h
      rcases c with ⟨h1, ⟨p1⟩ | ⟨ht1, w1, r1, k1, x1⟩⟩ | ⟨h1, b, k1, n⟩ | _
      · simp only [decodeAt] at h
        split at h
        · simp at h
        · simp only [forced] at h; split at h <;> simp at h
        · simp only [forced] at h; split at h <;> simp at h
        · simp only [forced] at h; split at h <;> simp at h
        · simp at h
      · simp only [decodeAt] at h
        split at h
        · rename_i hlen
          simp only [Option.some.injEq, Prod.mk.injEq, Pos.half.injEq] at h
          obtain ⟨-, -, -, -, -, rfl⟩ := h
          rcases consume_done_half _ _ _ hc with h0 | hl
          · rw [h0] at hlen; simp at hlen
          · have h3 : 3 < (parsePending t).length := by omega
            obtain ⟨he, htg⟩ := slot_of_parsePending h3
            have hlast : (parsePending t)[3] = (x1, 1) := by
              rw [List.getLast?_eq_getElem?, hlen] at hl
              have hl' : (parsePending t)[3]? = some (x1, 1) := by simpa using hl
              exact Option.some.inj ((List.getElem?_eq_getElem h3).symm.trans hl')
            rw [hlast] at he htg
            refine ⟨he, ?_⟩
            apply UInt64.toNat_inj.mp
            simpa using htg
        · simp at h
      · simp only [decodeAt] at h
        split at h <;> simp at h
      · simp [decodeAt] at h
    · simp at h

/-! ### Commitments read stable words -/

/-- The scalar before the waiting ones, at a position in the middle of a commitment. -/
def prePos : Pos → List (E × ℕ)
  | .node _ => []
  | .half _ _ _ _ x₀ => [(x₀, 1)]

/-- The roots adjacent scalars of tag `1` encode. -/
def rootsList (kit : HashKit dw) (l : List (E × ℕ)) : List (Digest dw) :=
  (l.zip l.tail).filterMap fun ab ↦
    if ab.1.2 = 1 ∧ ab.2.2 = 1 then some (kit.ofScalars (ab.1.1, ab.2.1)) else none

theorem rootsList_cons_cons (a b : E × ℕ) (l : List (E × ℕ)) :
    rootsList kit (a :: b :: l) =
      (if a.2 = 1 ∧ b.2 = 1 then some (kit.ofScalars (a.1, b.1)) else none).toList ++
        rootsList kit (b :: l) := by
  simp only [rootsList, List.tail_cons, List.zip_cons_cons, List.filterMap_cons]
  split <;> simp_all

theorem rootsList_subset_cons (a : E × ℕ) (l : List (E × ℕ)) :
    ∀ r ∈ rootsList kit l, r ∈ rootsList kit (a :: l) := by
  intro r hr
  rcases l with _ | ⟨b, l⟩
  · simp [rootsList] at hr
  · rw [rootsList_cons_cons]
    exact List.mem_append_right _ hr

/-- **Consumption reads only the words of the roots it completes.** -/
theorem consume_congr {W W' : Digest dw → ℕ → ℕ → Word} :
    ∀ (ps : List (E × ℕ)) (h : List Ev) (pos : Pos),
      (∀ r ∈ rootsList kit (prePos pos ++ ps), ∀ ht w, W r ht w = W' r ht w) →
        consume kit W h pos ps = consume kit W' h pos ps
  | [], _, _, _ => rfl
  | (x, tag) :: rest, h, .node p, hW => by
    simp only [consume]
    split
    · split
      · exact consume_congr rest _ _ fun r hr ↦ hW r (by
          simpa [prePos] using rootsList_subset_cons (x, tag) rest r (by simpa [prePos] using hr))
      · rfl
    · split
      · rename_i htag
        exact consume_congr rest _ _ fun r hr ↦ hW r (by
          simp only [prePos, List.nil_append] at hr ⊢
          rw [htag]
          simpa using hr)
      · rfl
    · rfl
    · rfl
  | (x, tag) :: rest, h, .half ht w _ k x₀, hW => by
    simp only [consume]
    split
    · rename_i htag
      have hrW : ∀ ht w, W (kit.ofScalars (x₀, x)) ht w = W' (kit.ofScalars (x₀, x)) ht w :=
        hW _ (by
          simp only [prePos, List.singleton_append]
          rw [rootsList_cons_cons]
          simp [htag])
      rw [hrW ht w]
      refine consume_congr rest _ _ fun r' hr' ↦ hW r' ?_
      simp only [prePos, List.nil_append, List.singleton_append] at hr' ⊢
      exact rootsList_subset_cons _ _ r' (rootsList_subset_cons _ _ r' hr')
    · rfl

theorem mem_rootsList {l : List (E × ℕ)} {r : Digest dw} (hr : r ∈ rootsList kit l) :
    ∃ (i : ℕ) (hi : i + 1 < l.length), l[i].2 = 1 ∧ l[i + 1].2 = 1 ∧
      kit.ofScalars (l[i].1, l[i + 1].1) = r := by
  induction l with
  | nil => simp [rootsList] at hr
  | cons a l ih =>
    rcases l with _ | ⟨b, l⟩
    · simp [rootsList] at hr
    · rw [rootsList_cons_cons] at hr
      rcases List.mem_append.mp hr with hr | hr
      · split at hr
        · rename_i htag
          refine ⟨0, by simp, htag.1, htag.2, ?_⟩
          simpa [eq_comm] using hr
        · simp at hr
      · obtain ⟨i, hi, h1, h2, h3⟩ := ih hr
        exact ⟨i + 1, by simpa using hi, h1, h2, h3⟩

/-- The roots a permutation input completes are roots it absorbs (`RootOf`): adjacent waiting
scalars, and, in the middle of a commitment, the first scalar in the last slot of the input that
produced the state. -/
theorem rootOf_of_mem_rootsList {ℓ' : Log dw} {c : Fin 9 → UInt64} {ps : List (E × ℕ)}
    (hv : ValidPending ps) {pos : Pos}
    (hpre : ∀ ht w r k x₀, pos = .half ht w r k x₀ → ∃ s', predIn ℓ' (duplexOf c ps) = some s' ∧
      slotE s' 3 = x₀ ∧ slotTag s' 3 = 1)
    {r : Digest dw} (hr : r ∈ rootsList kit (prePos pos ++ ps)) : RootOf kit ℓ' (duplexOf c ps) r := by
  have htag : ∀ i (hi : i < ps.length), ps[i].2 = 1 → slotTag (duplexOf c ps) i = 1 := by
    intro i hi h1
    rw [slotTag_duplexOf c ps (by have := hv.1; omega)]
    simp [hi, h1]
  have hslot : ∀ i (hi : i < ps.length), slotE (duplexOf c ps) i = ps[i].1 := fun i hi ↦
    slotE_duplexOf c ps hi (by have := hv.1; omega)
  have hpair : ∀ i (hi : i + 1 < ps.length), ps[i].2 = 1 → ps[i + 1].2 = 1 →
      kit.ofScalars (ps[i].1, ps[i + 1].1) = r → RootOf kit ℓ' (duplexOf c ps) r := by
    intro i hi h1 h2 h3
    refine Or.inl ⟨i, by have := hv.1; omega, ?_⟩
    simp only [pairRoot, htag i (by omega) h1, htag (i + 1) hi h2, and_self, ↓reduceIte,
      hslot i (by omega), hslot (i + 1) hi]
    exact congrArg some h3
  rcases pos with p | ⟨ht, w, r', k, x₀⟩
  · obtain ⟨i, hi, h1, h2, h3⟩ := mem_rootsList (by simpa [prePos] using hr)
    exact hpair i hi h1 h2 h3
  · obtain ⟨i, hi, h1, h2, h3⟩ := mem_rootsList hr
    simp only [prePos, List.singleton_append, List.length_cons] at hi h1 h2 h3
    cases i with
    | zero =>
      obtain ⟨s', hs', hx, ht3⟩ := hpre ht w r' k x₀ rfl
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1 h2 h3
      right
      have hp0 : 0 < ps.length := by omega
      rw [straddleRoot, hs', Option.bind_some]
      simp only [ht3, htag 0 hp0 h2, and_self, ↓reduceIte, hx, hslot 0 hp0]
      exact congrArg some h3
    | succ i =>
      simp only [List.getElem_cons_succ] at h1 h2 h3
      exact hpair i (by omega) h1 h2 h3

/-! ### Reading a permutation -/

/-- The predecessor of a permutation input is the input of the entry that produced its state. -/
theorem predIn_take {ℓ : Log dw} (hf : ¬ Fail σ.toHashRefs ℓ) {m j : ℕ} (hm : m < ℓ.length) (hmj : m < j)
    {s u t : KeccakState} (hem : ℓ[m] = .inr (s, u)) (hc : capOf t = capOf u) :
    predIn (ℓ.take j) t = some s := by
  unfold predIn
  refine Option.map_eq_some_iff.mpr ⟨(s, u), ?_, rfl⟩
  -- the first entry with that capacity among the permutation entries of the prefix
  have hsplit : ℓ.take j = ℓ.take m ++ [ℓ[m]] ++ (ℓ.drop (m + 1)).take (j - m - 1) := by
    rw [← List.take_succ_eq_append_getElem hm, ← List.take_add]
    congr 1; omega
  rw [hsplit, rightOf_append, rightOf_append, hem, rightOf_inr, List.find?_append,
    List.find?_append]
  have hnone : (rightOf (ℓ.take m)).find? (fun e ↦ decide (capOf e.2 = capOf t)) = none := by
    rw [List.find?_eq_none]
    intro e he hce
    obtain ⟨i, hi, hei⟩ : ∃ (i : ℕ) (hi : i < (ℓ.take m).length), (ℓ.take m)[i] = .inr e := by
      have := mem_rightOf.mp he
      obtain ⟨i, hi, hei⟩ := List.mem_iff_getElem.mp this
      exact ⟨i, hi, hei⟩
    simp only [List.length_take] at hi
    have hei' : ℓ[i] = .inr (e.1, e.2) := by simpa using hei
    simp only [decide_eq_true_eq] at hce
    exact fCap_ne hf (by omega) hm (by omega) hei' hem (hce.trans hc)
  rw [hnone]
  simp [hc]

/-- **A permutation from a known state is read at its entry.** If the state's capacity `c` is
known at `(h₀, pos₀)` and the log answers the permutation input of the valid waiting scalars
`ps`, the entry is read by consuming `ps` from `(h₀, pos₀)`, with the words of the whole log:
its record is among the log's records, and the output's decoding is known. -/
theorem duplex_read {ℓ : Log dw} (hf : ¬ Fail σ.toHashRefs ℓ) {c : Fin 9 → UInt64} {h₀ : List Ev} {pos₀ : Pos}
    (hk : Known σ P ℓ c (h₀, pos₀)) {ps : List (E × ℕ)} (hv : ValidPending ps) {v : KeccakState}
    (hl : lookF ℓ (duplexOf c ps) = some v) :
    ((decodeAt (consume kit (extract (kit.hashAt ℓ)) h₀ pos₀ ps) ps).1, v) ∈ (decode σ P ℓ).kinds ∧
      ∀ inf, (decodeAt (consume kit (extract (kit.hashAt ℓ)) h₀ pos₀ ps) ps).2 v = some inf →
        Known σ P ℓ (capOf v) inf := by
  obtain ⟨m, hm, s, u, hem, hcu, hhalf, hall⟩ := hk
  obtain ⟨j, hj, hej, hn⟩ := (lookF_eq_some_iff ℓ _ v).mp hl
  have hmj : m < j := lt_of_cap hf hm hj hem hej (by rw [capOf_duplexOf, hcu])
  have hinfo : (decode σ P (ℓ.take j)).info c = some (h₀, pos₀) := hall j hmj hj.le
  have hfj := not_fail_take hf j
  -- not a seed: a seed's input has the zero capacity
  have hroot : rootAt σ (ℓ.take j) (duplexOf c ps) = none := by
    unfold rootAt
    split
    · rename_i hex
      exfalso
      obtain ⟨x, ds, -, hfin⟩ := hex
      have h0 := σ.cap0 x ds
      rw [hfin, capOf_duplexOf] at h0
      exact fCap_ne_zero hf hm hem (hcu.trans h0)
    · rfl
  have hcap0 : capOf (duplexOf c ps) ≠ 0 := by
    rw [capOf_duplexOf, ← hcu]
    exact fCap_ne_zero hf hm hem
  -- the words the entry's commitments read are the whole log's
  have hW : ∀ r ∈ rootsList kit (prePos pos₀ ++ ps), ∀ ht w,
      extract (kit.hashAt (ℓ.take j)) r ht w = extract (kit.hashAt ℓ) r ht w := by
    intro r hr ht w
    refine extract_take_eq_off hf
      (fun i hi x hei hx ↦ lt_of_rootOf hf hi hj hei hej hcap0 ?_ hx) ht w
    refine rootOf_of_mem_rootsList hv (fun ht' w' r' k' x₀ hpos ↦ ?_) hr
    refine ⟨s, predIn_take hf hm hmj hem (by rw [capOf_duplexOf, hcu]), ?_⟩
    exact hhalf ht' w' r' k' x₀ (by rw [hpos])
  have hstep : stepF σ P (ℓ.take j) (decode σ P (ℓ.take j)) (duplexOf c ps) =
      decodeAt (consume kit (extract (kit.hashAt ℓ)) h₀ pos₀ ps) ps := by
    unfold stepF
    rw [hroot, capOf_duplexOf, hinfo, parsePending_duplexOf c hv]
    simp only
    rw [consume_congr ps h₀ pos₀ hW]
  have hdec := decode_take_succ σ P ℓ hj
  rw [hej] at hdec
  refine ⟨?_, fun inf hi ↦ ?_⟩
  · refine kinds_mem_of_take σ P ℓ (j + 1) ?_
    rw [hdec]
    show _ ∈ (decode σ P (ℓ.take j)).kinds ++
      [((stepF σ P (ℓ.take j) (decode σ P (ℓ.take j)) (duplexOf c ps)).1, v)]
    rw [hstep]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  · have hi' : (stepF σ P (ℓ.take j) (decode σ P (ℓ.take j)) (duplexOf c ps)).2 v = some inf := by
      rw [hstep]; exact hi
    refine known_of_set hf hj hej (halfOk_stepF _ _ _ _ hi') ?_
    rw [hdec]
    show setInfo _ (capOf v) ((stepF σ P _ _ (duplexOf c ps)).2 v) (capOf v) = some inf
    rw [hi', setInfo_self]

/-! ### The seed -/

/-- **The seeding's hash entries come before its permutation entry.** The entry answering a hash
step of the seeding comes before the `j`-th, the permutation entry of its input. -/
theorem seed_entry_lt {ℓ : Log dw} (hf : ¬ Fail σ.toHashRefs ℓ) {x : X} {ds : List (Digest dw)}
    (hans : Answered (kit.hashAt ℓ) (σ.seed x) ds) {j : ℕ} (hj : j < ℓ.length) {v : KeccakState}
    (hej : ℓ[j] = .inr ((σ.seed x).fin ds, v)) {i : ℕ} (hi : i < ds.length)
    {f : List (Digest dw) → Bytes} (hfi : (σ.seed x).hs[i]? = some f) {k : ℕ} (hk : k < ℓ.length)
    (hek : ℓ[k] = .inl (f (ds.take i) ++ kit.tag, ds[i])) : k < j := by
  obtain ⟨hlen, hall⟩ := hans
  have key : ∀ n, ∀ i (hi : i < ds.length), ds.length - i ≤ n →
      ∀ f, (σ.seed x).hs[i]? = some f → ∀ k (hk : k < ℓ.length),
        ℓ[k] = .inl (f (ds.take i) ++ kit.tag, ds[i]) → k < j := by
    intro n
    induction n with
    | zero => intro i hi hn; omega
    | succ n ih =>
      intro i hi hn f hf' k hk hek
      have hoff : ¬ σ.prog (f (ds.take i) ++ kit.tag) :=
        σ.seedOff x f (List.mem_of_getElem? hf') _
      rcases σ.refs x ds hlen i hi with hl | ⟨j', f', hij, hf'', o, ho, hc⟩
      · exact lt_of_laneDigest hf hk hj hek hej (σ.cap0 x ds) hl hoff
      · have hj' : j' < ds.length := by
          rw [hlen]; exact (List.getElem?_eq_some_iff.mp hf'').1
        obtain ⟨g, hg, hgl⟩ := hall j' hj'
        rw [hf''] at hg
        cases hg
        obtain ⟨k', hk', hek', -⟩ := (hashAt_eq_some_iff kit ℓ _ _).mp hgl
        have hk'j := ih j' hj' (by omega) f' hf'' k' hk' hek'
        exact lt_trans (lt_of_chunk hf hk hk' hek hek' ho hc hoff) hk'j
  exact key ds.length i hi (by omega) f hfi k hk hek

/-- The seeding's hash steps are answered by the entries before its permutation entry. -/
theorem seed_order {ℓ : Log dw} (hf : ¬ Fail σ.toHashRefs ℓ) {x : X} {ds : List (Digest dw)}
    (hans : Answered (kit.hashAt ℓ) (σ.seed x) ds) {j : ℕ} (hj : j < ℓ.length) {v : KeccakState}
    (hej : ℓ[j] = .inr ((σ.seed x).fin ds, v)) :
    Answered (kit.hashAt (ℓ.take j)) (σ.seed x) ds := by
  refine ⟨hans.1, fun i hi ↦ ?_⟩
  obtain ⟨f, hf', hH⟩ := hans.2 i hi
  refine ⟨f, hf', ?_⟩
  obtain ⟨k, hk, hek, hn⟩ := (hashAt_eq_some_iff kit ℓ _ _).mp hH
  exact hashAt_take_of_first hk hek hn (seed_entry_lt hf hans hj hej hi hf' hk hek)

/-- **The statement's roots are answered before the seeding's permutation entry**: the words
extracted for them from the entries before it are the words extracted from the log. Each root is
held by a hash step of the seeding, whose entry comes before the permutation's. -/
theorem preWords_take {ℓ : Log dw} (hf : ¬ Fail σ.toHashRefs ℓ) {x : X} {ds : List (Digest dw)}
    (hans : Answered (kit.hashAt ℓ) (σ.seed x) ds) {j : ℕ} (hj : j < ℓ.length) {v : KeccakState}
    (hej : ℓ[j] = .inr ((σ.seed x).fin ds, v)) :
    preWords (kit.hashAt (ℓ.take j)) (σ.pre x) = preWords (kit.hashAt ℓ) (σ.pre x) := by
  refine List.map_congr_left fun r hr ↦ extract_take_eq_off hf (fun i hi y hei hy ↦ ?_) _ _
  obtain ⟨j', f, hf', o, ho, hc⟩ := σ.preRefs x ds hans.1 r hr
  have hj' : j' < ds.length := by
    rw [hans.1]; exact (List.getElem?_eq_some_iff.mp hf').1
  obtain ⟨g, hg, hgl⟩ := hans.2 j' hj'
  rw [hf'] at hg
  cases hg
  obtain ⟨k', hk', hek', -⟩ := (hashAt_eq_some_iff kit ℓ _ _).mp hgl
  exact lt_trans (lt_of_chunk hf hi hk' hei hek' ho hc hy)
    (seed_entry_lt hf hans hj hej hj' hf' hk' hek')

/-- The seed of a statement, computed through answers in `Option`. -/
theorem seedRun_option {H : Bytes → Option (Digest dw)} {F : KeccakState → Option KeccakState} {σ₀ : Seed dw}
    {s₀ : KeccakState} (h : σ₀.run H F = some s₀) :
    ∃ ds, Answered H σ₀ ds ∧ F (σ₀.fin ds) = some s₀ := by
  simp only [Seed.run, bind, Option.bind_eq_some_iff] at h
  obtain ⟨ds, hds, hF⟩ := h
  exact ⟨ds, answered_of_hsRun hds, hF⟩

/-- **The seed is decoded.** If the seeding of `x` computes `s₀` through the log's answers and
its root history under them is a root of the program, the record `st` of `s₀` at that history is
among the log's records and `s₀`'s decoding is known. -/
theorem seed_known {ℓ : Log dw} (hf : ¬ Fail σ.toHashRefs ℓ) {x : X} {s₀ : KeccakState}
    (hs : (σ.seed x).run (kit.hashAt ℓ) (lookF ℓ) = some s₀) (hr : Rooted P (σ.rootH x (kit.hashAt ℓ))) :
    (Shape.st (σ.rootH x (kit.hashAt ℓ)) (nodeAt P (σ.rootH x (kit.hashAt ℓ))) none, s₀) ∈
        (decode σ P ℓ).kinds ∧
      Known σ P ℓ (capOf s₀) (σ.rootH x (kit.hashAt ℓ), .node (nodeAt P (σ.rootH x (kit.hashAt ℓ)))) := by
  obtain ⟨ds, hans, hF⟩ := seedRun_option hs
  obtain ⟨j, hj, hej, -⟩ := (lookF_eq_some_iff ℓ _ s₀).mp hF
  have hans' := seed_order hf hans hj hej
  have hfj := not_fail_take hf j
  have hroot : rootAt σ (ℓ.take j) ((σ.seed x).fin ds) = some x := by
    unfold rootAt
    have hex : ∃ x' ds', Answered (kit.hashAt (ℓ.take j)) (σ.seed x') ds' ∧
        (σ.seed x').fin ds' = (σ.seed x).fin ds := ⟨x, ds, hans', rfl⟩
    simp only [hex, ↓reduceDIte]
    obtain ⟨ds', hans'', hfin⟩ := hex.choose_spec
    rw [σ.inj _ (answersInjOff_hashAt hfj) _ _ _ _ hans'' hans' hfin]
  have hstep : stepF σ P (ℓ.take j) (decode σ P (ℓ.take j)) ((σ.seed x).fin ds) =
      (.st (σ.rootH x (kit.hashAt ℓ)) (nodeAt P (σ.rootH x (kit.hashAt ℓ))) none,
        fun _ ↦ some (σ.rootH x (kit.hashAt ℓ), .node (nodeAt P (σ.rootH x (kit.hashAt ℓ))))) := by
    unfold stepF
    rw [hroot]
    simp only [SeedsGen.rootH, preWords_take hf hans hj hej]
    simp only [rootStep, show Rooted P (σ.root x (preWords (kit.hashAt ℓ) (σ.pre x))) from hr,
      ↓reduceIte]
  have hdec := decode_take_succ σ P ℓ hj
  rw [hej] at hdec
  refine ⟨?_, ?_⟩
  · refine kinds_mem_of_take σ P ℓ (j + 1) ?_
    rw [hdec]
    show _ ∈ (decode σ P (ℓ.take j)).kinds ++
      [((stepF σ P (ℓ.take j) (decode σ P (ℓ.take j)) ((σ.seed x).fin ds)).1, s₀)]
    rw [hstep]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  · refine known_of_set hf hj hej (fun _ _ _ _ _ h ↦ by cases h) ?_
    rw [hdec]
    show setInfo _ (capOf s₀) ((stepF σ P _ _ ((σ.seed x).fin ds)).2 s₀) (capOf s₀) = _
    rw [hstep, setInfo_self]

end

/-!
## The final inequality

`final_ineqGen`: let `C : Cert P` be a doom certificate whose escape bound is below one at every
history without proof of work, `ℓ` a log without failure, and `π` a proof the seeded run accepts
with every query answered by `ℓ`. If some boundary prefix of the run's history is doomed, then
`1 ≤ pot C.D σ P ℓ`. `final_ineq` is its form for a stock family of seedings and the seeded
verifier (`verify`, `extractedFrom`).

The run is followed group by group. A *boundary* of the run is the seed or the point right after
a prover move (a scalar, a commitment, a proof of work). At each boundary `h`, with node `p`, the
sponge's state is decoded (`Known`) at a history and position from which its waiting scalars,
consumed, lead to `h` and `p` (`SpInv`), and the group starting at `h` is carried (`Carried`):

* after the seed no scalar waits, and the state's record has term at least `[D h] · gv ℓ u h p`
  (`seed_known`);
* after a proof of work no scalar waits and its permutation's challenge does (`ground`): the
  state's record has term at least `[D h] · gv1 ℓ u h p`, and the run's openings lead to the
  squeeze that returns that challenge, permuting nothing (`followGround`, `move`);
* after a scalar or a commitment, scalars wait, and the group's first squeeze, a permutation of
  them, is decoded as the record `sq h p` (`duplex_read`, `walk`), unless the group has no
  squeeze at all: then it is a run of openings, whose escape probability is `0` or `1`; the
  certificate bounds it by `C.ε h < 1`, so it is `0`.

The run's squeezes and openings until the next prover move or the verdict are the ones `gv`
follows (`follow`): the squeezes are lookups in `ℓ`, and the openings return the extracted rows
because the answers are injective (`answer_of_openWithHashC`). So the record's term is at least
`[D h] · esc D` at the group's end, which is `1` if `D h` holds there and not at the end
(`group`).

The run's final history is not doomed (`Cert.final`) and prover moves keep doom (`Cert.read`,
`Cert.grind`, `Cert.commit`), so from the first doomed boundary some group leaves doom; its record
has term `1` (`from_boundary`). A prover move absorbs its scalars, a permutation being forced
when four wait (`absorb_step`): the decoder reads the forced permutation at its entry, and its
output is decoded at the move's position. Commitments read the word extracted from the entries
before their root is absorbed, which is the word extracted from the whole log (`duplex_read`).
A nonce's permutation is the proof of work's, decoded as the record `st h p (some (b, n))` whose
factor is the proof of work's result on its third lane, `1`.
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom
open scoped ENNReal

/- The enumerations of the digests and of `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

variable {X : Type} {σ : SeedsGen kit X} {P : VerifierProgram Bool} {cmp : Completion}

/-! ### The sponge in `Option` -/

theorem absorb_option (F : KeccakState → Option KeccakState) (sp : Sponge) (x : E) (tag : ℕ)
    (sp' : Sponge) :
    Compile.absorb (m := Option) F sp x tag = some sp' ↔
      if sp.pending.length = 4 then ∃ u, F (duplexInput sp) = some u ∧ sp' = ⟨u, [(x, tag)], sp.ground⟩
      else sp' = { sp with pending := sp.pending ++ [(x, tag)] } := by
  unfold Compile.absorb duplex
  split
  · rename_i h4
    simp only [rateScalars] at h4
    simp only [h4, ↓reduceIte, bind, pure, Option.bind_eq_some_iff, Option.some.injEq]
    constructor
    · rintro ⟨sp1, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, [], sp.ground⟩, ⟨u, hu, rfl⟩, rfl⟩
  · rename_i h4
    simp only [rateScalars] at h4
    simp [h4, pure, eq_comm]

theorem squeeze_option (F : KeccakState → Option KeccakState) {sp : Sponge}
    (hg : sp.ground = none) (r : E × Sponge) :
    squeeze (m := Option) F sp = some r ↔
      ∃ u, F (duplexInput sp) = some u ∧ r = (challengeOf u, ⟨u, [], none⟩) := by
  unfold squeeze duplex
  rw [hg]
  simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq]
  constructor
  · rintro ⟨sp1, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, [], none⟩, ⟨u, hu, rfl⟩, rfl⟩

/-- A squeeze returns the challenge a grind drew, permuting nothing. -/
theorem squeeze_ground (F : KeccakState → Option KeccakState) {sp : Sponge} {c : E}
    (hg : sp.ground = some c) :
    squeeze (m := Option) F sp = some (c, { sp with ground := none }) := by
  unfold squeeze
  rw [hg]
  rfl

/-- A grind's nonce: absorbed, then a permutation, whose third lane is the proof of work and whose
first two lanes the challenge kept for the next squeeze. -/
theorem absorbNonce_option (F : KeccakState → Option KeccakState) (sp : Sponge) (n : E)
    (r : UInt64 × Sponge) :
    absorbNonce (m := Option) F sp n = some r ↔
      ∃ sp1, Compile.absorb (m := Option) F sp n dsPowNonce = some sp1 ∧
        ∃ u, F (duplexInput sp1) = some u ∧
          r = (Keccak.lane u 3, ⟨u, [], some (challengeOf u)⟩) := by
  unfold absorbNonce duplex
  simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq]
  constructor
  · rintro ⟨sp1, h1, sp2, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨sp1, h1, u, hu, rfl⟩
  · rintro ⟨sp1, h1, u, hu, rfl⟩; exact ⟨sp1, h1, _, ⟨u, hu, rfl⟩, rfl⟩

/-! ### Histories without boundaries -/

/-- No prefix of `h'` strictly longer than `h` is a boundary. -/
def NoBnd (h h' : List Ev) : Prop :=
  ∀ n, h.length < n → n ≤ h'.length → ¬ Boundary (h'.take n)

theorem noBnd_refl (h : List Ev) : NoBnd h h := fun _ h1 h2 ↦ absurd h1 (by omega)

theorem noBnd_append_single {h : List Ev} {e : Ev} (he : ¬ Boundary (h ++ [e])) :
    NoBnd h (h ++ [e]) := by
  intro n h1 h2
  have : n = h.length + 1 := by simp at h2; omega
  subst this
  rw [List.take_of_length_le (by simp)]
  exact he

theorem noBnd_trans {h h₁ h₂ : List Ev} (h01 : NoBnd h h₁) (h12 : NoBnd h₁ h₂)
    (hp : h₁ <+: h₂) : NoBnd h h₂ := by
  intro n hn hn2
  by_cases hn1 : n ≤ h₁.length
  · obtain ⟨r, rfl⟩ := hp
    rw [List.take_append_of_le_length hn1]
    exact h01 n hn hn1
  · exact h12 n (by omega) hn2

/-- A prover move or the accepting verdict: where a group of challenges ends. -/
def Move : VerifierProgram Bool → Prop
  | .ret true => True
  | .read _ => True
  | .grind _ _ => True
  | .commit _ _ _ _ => True
  | _ => False

theorem esc_move {D : List Ev → Prop} {h : List Ev} {p : VerifierProgram Bool} (hm : Move p)
    (hD : ¬ D h) : esc D h p = 1 := by
  cases p with
  | ret a => cases a <;> simp_all [Move, esc]
  | read _ => simp [esc, hD]
  | grind _ _ => simp [esc, hD]
  | commit _ _ _ _ => simp [esc, hD]
  | sample _ => exact absurd hm id
  | query _ _ _ => exact absurd hm id
  | fail => exact absurd hm id

theorem not_query_of_move {p : VerifierProgram Bool} (hm : Move p) : ∀ i ps k, p ≠ .query i ps
    k := by
  rintro i ps k rfl; exact hm

/-! ### Openings between absorptions -/

/-- The run goes from `(h, p)` to `(h', p')` through openings only, each answered from the
history's words. -/
inductive QSteps : List Ev → VerifierProgram Bool → List Ev → VerifierProgram Bool → Prop where
  | refl (h : List Ev) (p : VerifierProgram Bool) : QSteps h p h p
  | step {h : List Ev} {i : ℕ} {ps : List ℕ} {k : List (List K) → VerifierProgram Bool}
      {rows : List (List K)} {h' : List Ev} {p' : VerifierProgram Bool} :
      answer h i ps = some rows → QSteps (h ++ [Ev.query rows]) (k rows) h' p' →
      QSteps h (.query i ps k) h' p'

theorem QSteps.snoc {h₁ h : List Ev} {p₁ : VerifierProgram Bool} {i : ℕ} {ps : List ℕ}
    {k : List (List K) → VerifierProgram Bool} {rows : List (List K)}
    (hq : QSteps h₁ p₁ h (.query i ps k)) (ha : answer h i ps = some rows) :
    QSteps h₁ p₁ (h ++ [Ev.query rows]) (k rows) := by
  generalize hp : (VerifierProgram.query i ps k : VerifierProgram Bool) = q at hq
  induction hq with
  | refl => subst hp; exact .step ha (.refl _ _)
  | step ha' _ ih => exact .step ha' (ih ha hp)

theorem settle_eq_of_qsteps {h₁ h : List Ev} {p₁ p : VerifierProgram Bool} (hq : QSteps h₁ p₁ h p) :
    settle h₁ p₁ = settle h p := by
  induction hq with
  | refl => rfl
  | step ha _ ih => simp only [settle, ha]; exact ih

theorem settle_self {h : List Ev} {q : VerifierProgram Bool} (hq : ∀ i ps k, q ≠ .query i ps k) :
    settle h q = some (h, q) := by
  cases q with
  | query i ps k => exact absurd rfl (hq i ps k)
  | _ => rfl

theorem esc_eq_of_qsteps (D : List Ev → Prop) {h h' : List Ev} {p p' : VerifierProgram Bool}
    (hq : QSteps h p h' p') : esc D h p = esc D h' p' := by
  induction hq with
  | refl => rfl
  | step ha _ ih => rw [esc_query, ha]; exact ih

theorem gv1_eq_of_qsteps (D : List Ev → Prop) (ℓ : Log dw) (u : KeccakState) {h h' : List Ev}
    {p : VerifierProgram Bool} {k : E → VerifierProgram Bool} (hq : QSteps h p h' (.sample k)) :
    gv1 D ℓ u h p = gv D ℓ u (h' ++ [Ev.sample (challengeOf u)]) (k (challengeOf u)) := by
  generalize hs : (VerifierProgram.sample k : VerifierProgram Bool) = q at hq
  induction hq with
  | refl => subst hs; rfl
  | step ha _ ih => simp only [gv1, ha]; exact ih hs

theorem gv1_eq_of_qsteps' (D : List Ev → Prop) (ℓ : Log dw) (u : KeccakState) {h h' : List Ev}
    {p p' : VerifierProgram Bool} (hq : QSteps h p h' p') : gv1 D ℓ u h p = gv1 D ℓ u h' p' := by
  induction hq with
  | refl => rfl
  | step ha _ ih => simp only [gv1, ha]; exact ih

/-! ### Consumption, continued -/

/-- Consuming more scalars continues from where the first ones left. -/
theorem consume_append_done {W : Digest dw → ℕ → ℕ → Word} :
    ∀ (ps : List (E × ℕ)) (h : List Ev) (pos : Pos) {h' : List Ev} {pos' : Pos}
      (qs : List (E × ℕ)), consume kit W h pos ps = .done h' pos' →
        consume kit W h pos (ps ++ qs) = consume kit W h' pos' qs
  | [], h, pos, h', pos', qs, hc => by
    simp only [consume, Cons.done.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    rfl
  | (x, tag) :: rest, h, .node p, h', pos', qs, hc => by
    simp only [List.cons_append, consume] at hc ⊢
    split at hc
    · split at hc
      · rename_i hs _
        simp only [↓reduceIte, *]
        exact consume_append_done rest _ _ qs hc
      · cases hc
    · split at hc
      · rename_i hs _
        simp only [↓reduceIte, *]
        exact consume_append_done rest _ _ qs hc
      · cases hc
    · split at hc <;> cases hc
    · cases hc
  | (x, tag) :: rest, h, .half ht w r k x₀, h', pos', qs, hc => by
    simp only [List.cons_append, consume] at hc ⊢
    by_cases htag : tag = 1
    · simp only [htag, ↓reduceIte] at hc ⊢
      exact consume_append_done rest _ _ qs hc
    · simp only [htag, ↓reduceIte] at hc
      cases hc

/-- A node at which the program absorbs a scalar. -/
def Absorbs : VerifierProgram Bool → Prop
  | .read _ => True
  | .grind _ _ => True
  | .commit _ _ _ _ => True
  | _ => False

/-! ### The sponge's invariant -/

/-- **The sponge at a point of the run.** Its waiting scalars are as the verifier keeps them; its
state's capacity is known at `(h₀, pos₀)`; consuming the waiting scalars from there, with the
whole log's words, reaches `(h₁, p₁)`, from which openings reach the run's `(h, p)`. -/
def SpInv (σ : SeedsGen kit X) (P : VerifierProgram Bool) (ℓ : Log dw) (sp : Sponge) (h : List Ev) (p :
    VerifierProgram Bool) :
    Prop :=
  ValidPending sp.pending ∧ sp.ground = none ∧ ∃ h₀ pos₀ h₁ p₁, Known σ P ℓ (capOf sp.state) (h₀, pos₀) ∧
    consume kit (extract (kit.hashAt ℓ)) h₀ pos₀ sp.pending = .done h₁ (.node p₁) ∧ QSteps h₁ p₁ h p

theorem SpInv.snoc {ℓ : Log dw} {sp : Sponge} {h : List Ev} {i : ℕ} {ps : List ℕ}
    {k : List (List K) → VerifierProgram Bool} {rows : List (List K)}
    (hs : SpInv σ P ℓ sp h (.query i ps k)) (ha : answer h i ps = some rows) :
    SpInv σ P ℓ sp (h ++ [Ev.query rows]) (k rows) := by
  obtain ⟨hv, hg, h₀, pos₀, h₁, p₁, hk, hc, hq⟩ := hs
  exact ⟨hv, hg, h₀, pos₀, h₁, p₁, hk, hc, hq.snoc ha⟩

/-- **An absorption under the invariant.** Absorbing one scalar, when the program absorbs next,
keeps the state known, a forced permutation being read by the decoder, and the waiting scalars
consume as before, then the new one. -/
theorem absorb_step {ℓ : Log dw} (hf : ¬ Fail σ.toHashRefs ℓ) {sp : Sponge} {h₀ h₁ : List Ev} {pos₀ pos₁ : Pos}
    (hk : Known σ P ℓ (capOf sp.state) (h₀, pos₀)) (hv : ValidPending sp.pending)
    (hc : consume kit (extract (kit.hashAt ℓ)) h₀ pos₀ sp.pending = .done h₁ pos₁)
    (habs : ∀ p₁, pos₁ = .node p₁ → ∃ h' q, settle h₁ p₁ = some (h', q) ∧ Absorbs q)
    {x : E} {tag : ℕ} (htag : tag = 1 ∨ tag = 4) {sp' : Sponge}
    (ha : Compile.absorb (m := Option) (lookF ℓ) sp x tag = some sp') :
    ValidPending sp'.pending ∧ sp'.pending ≠ [] ∧ sp'.ground = sp.ground ∧
      ∃ h₀' pos₀', Known σ P ℓ (capOf sp'.state) (h₀', pos₀') ∧
        consume kit (extract (kit.hashAt ℓ)) h₀' pos₀' sp'.pending =
          consume kit (extract (kit.hashAt ℓ)) h₁ pos₁ [(x, tag)] := by
  rw [absorb_option] at ha
  split at ha
  · rename_i h4
    obtain ⟨v, hl, rfl⟩ := ha
    refine ⟨⟨by simp, by simpa using htag⟩, by simp, rfl, ?_⟩
    rw [duplexInput_eq] at hl
    obtain ⟨-, hkn⟩ := duplex_read hf hk hv hl
    rw [hc] at hkn
    rcases pos₁ with p₁ | ⟨ht, w, r, k, x₀⟩
    · obtain ⟨h', q, hs, habq⟩ := habs p₁ rfl
      have hq : ∀ i ps k, q ≠ .query i ps k := by rintro i ps k rfl; exact habq
      have hcons : consume kit (extract (kit.hashAt ℓ)) h' (.node q) [(x, tag)] =
          consume kit (extract (kit.hashAt ℓ)) h₁ (.node p₁) [(x, tag)] := by
        simp only [consume, settle_self hq, hs]
      cases q with
      | read k =>
        refine ⟨h', .node (.read k), hkn _ ?_, hcons⟩
        simp [decodeAt, hs, forced, h4]
      | commit ht w r k =>
        refine ⟨h', .node (.commit ht w r k), hkn _ ?_, hcons⟩
        simp [decodeAt, hs, forced, h4]
      | grind b k =>
        refine ⟨h', .node (.grind b k), hkn _ ?_, hcons⟩
        simp [decodeAt, hs, forced, h4]
      | _ => exact absurd habq id
    · exact ⟨h₁, .half ht w r k x₀, hkn _ (by simp [decodeAt, h4]), rfl⟩
  · rename_i h4
    subst ha
    refine ⟨⟨by have := hv.1; simp; omega, ?_⟩, by simp, rfl, h₀, pos₀, hk, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact hv.2 e he
      · rw [List.mem_singleton] at he; subst he; exact htag
    · exact consume_append_done _ _ _ _ hc

/-- What the decoder knows of the state a grind's permutation left at `(h, p)`, its challenge
waiting: after the openings, at the squeeze that returns that challenge. -/
def GroundKnown (σ : SeedsGen kit X) (P : VerifierProgram Bool) (ℓ : Log dw) (u : KeccakState)
    (h : List Ev) (p : VerifierProgram Bool) : Prop :=
  ∀ h₁ k, settle h p = some (h₁, .sample k) →
    Known σ P ℓ (capOf u) (h₁ ++ [Ev.sample (challengeOf u)], .node (k (challengeOf u)))

/-! ### Following a group -/

section Follow

variable {G : List Ev → Prop} (C : CertG P G) {ℓ : Log dw}

/-- **Following a group with no scalar waiting.** From a state the decoder knows, the run's
squeezes and openings up to the next prover move or the verdict are those `gv` follows. -/
theorem follow (hf : ¬ Fail σ.toHashRefs ℓ) (hcmp : cmp.Fits P) :
    ∀ (p : VerifierProgram Bool) (s : RunState dw) (h : List Ev) {s_f :
        RunState dw} {hist : List Ev},
      RootsInv (kit.hashAt ℓ) s.roots h → P.Reachable h → P.after h = some p →
      s.sponge.pending = [] → SpInv σ P ℓ s.sponge h p →
      xrunC kit cmp (kit.hashAt ℓ) (lookF ℓ) p s h = some (true, s_f, hist) →
      ∃ (p_e : VerifierProgram Bool) (s_e : RunState dw) (h_e : List Ev),
        gv C.D ℓ s.sponge.state h p = esc C.D h_e p_e ∧
        xrunC kit cmp (kit.hashAt ℓ) (lookF ℓ) p_e s_e h_e = some (true, s_f, hist) ∧
        RootsInv (kit.hashAt ℓ) s_e.roots h_e ∧ P.Reachable h_e ∧ P.after h_e = some p_e ∧
        SpInv σ P ℓ s_e.sponge h_e p_e ∧ Move p_e ∧ h <+: h_e ∧ NoBnd h h_e ∧
        s_e.proof.length ≤ s.proof.length
  | .ret true, s, h, _, _, hR, hr, ha, _, hsp, hx =>
    ⟨.ret true, s, h, rfl, hx, hR, hr, ha, hsp, trivial, List.prefix_refl _, noBnd_refl h, le_rfl⟩
  | .ret false, s, h, _, _, _, _, _, _, _, hx => by simp [xrunC] at hx
  | .fail, s, h, _, _, _, _, _, _, _, hx => by simp [xrunC] at hx
  | .read k, s, h, _, _, hR, hr, ha, _, hsp, hx =>
    ⟨.read k, s, h, rfl, hx, hR, hr, ha, hsp, trivial, List.prefix_refl _, noBnd_refl h, le_rfl⟩
  | .grind b k, s, h, _, _, hR, hr, ha, _, hsp, hx =>
    ⟨.grind b k, s, h, rfl, hx, hR, hr, ha, hsp, trivial, List.prefix_refl _, noBnd_refl h,
      le_rfl⟩
  | .commit ht w r k, s, h, _, _, hR, hr, ha, _, hsp, hx =>
    ⟨.commit ht w r k, s, h, rfl, hx, hR, hr, ha, hsp, trivial, List.prefix_refl _, noBnd_refl h,
      le_rfl⟩
  | .sample k, s, h, s_f, hist, hR, hr, ha, hpe, hsp, hx => by
    simp only [xrunC, Option.bind_eq_some_iff] at hx
    obtain ⟨r, hr0, hx⟩ := hx
    obtain ⟨hv, hg0, h₀, pos₀, h₁, p₁, hk, hc, hq⟩ := hsp
    obtain ⟨u, hu, rfl⟩ := (squeeze_option _ hg0 _).mp hr0
    rw [duplexInput_eq, hpe] at hu
    rw [hpe] at hc
    simp only [consume, Cons.done.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    have hsq : settle h₀ p₁ = some (h, .sample k) := by
      rw [settle_eq_of_qsteps hq]; rfl
    obtain ⟨-, hkn⟩ := duplex_read hf hk (ps := []) ⟨by simp, by simp⟩ hu
    have hk' : Known σ P ℓ (capOf u)
        (h ++ [Ev.sample (challengeOf u)], .node (k (challengeOf u))) :=
      hkn _ (by simp [consume, decodeAt, hsq])
    have hr' := VerifierProgram.Reachable.sample (challengeOf u) hr ha
    have ha' := after_sample_step ha (challengeOf u)
    obtain ⟨p_e, s_e, h_e, hg, hx', hR', hre, hae, hse, hm, hp, hnb, hst⟩ :=
      follow hf hcmp (k (challengeOf u)) { s with sponge := ⟨u, [], none⟩ } _
        (rootsInv_append_sample hR _) hr' ha' rfl
        ⟨⟨by simp, by simp⟩, rfl, _, _, _, _, hk', rfl, .refl _ _⟩ hx
    refine ⟨p_e, s_e, h_e, ?_, hx', hR', hre, hae, hse, hm,
      (List.prefix_append _ _).trans hp, ?_, hst⟩
    · have hsqIn : sqIn s.sponge.state = duplexOf (capOf s.sponge.state) [] := rfl
      simp only [gv, hsqIn, hu]
      exact hg
    · exact noBnd_trans (noBnd_append_single (not_boundary_append_sample h _)) hnb hp
  | .query i ps k, s, h, s_f, hist, hR, hr, ha, hpe, hsp, hx => by
    simp only [xrunC] at hx
    split at hx
    · next root ht w row hroot =>
      split at hx
      · next openings rest ho =>
        have hans := answer_of_openWithHashC (answersInjOff_hashAt hf) hR hroot (hcmp.at hR hr ha hroot) ho
        have hr' := VerifierProgram.Reachable.query hr ha hans
        have ha' := after_query_step ha (openings.map (·.leaf))
        obtain ⟨p_e, s_e, h_e, hg, hx', hR', hre, hae, hse, hm, hp, hnb, hst⟩ :=
          follow hf hcmp (k (openings.map (·.leaf)))
            { s with proof := rest } _
            (rootsInv_append_query hR _)
            hr' ha' hpe (hsp.snoc hans) hx
        refine ⟨p_e, s_e, h_e, ?_, hx', hR', hre, hae, hse, hm,
          (List.prefix_append _ _).trans hp, ?_, hst.trans (length_le_of_openWithHashC ho)⟩
        · simp only [gv, hans]
          exact hg
        · exact noBnd_trans (noBnd_append_single (not_boundary_append_query h _)) hnb hp
      · simp at hx
    · simp at hx

/-- **Walking a group's openings with scalars waiting.** From a boundary `(h, p)` at which the
waiting scalars, consumed, end, the run's openings lead either to the group's first squeeze, a
permutation of the waiting scalars decoded as the record `sq h p`, and the rest of the group, or
to a prover move or the verdict with no squeeze at all. -/
theorem walk (hf : ¬ Fail σ.toHashRefs ℓ) (hcmp : cmp.Fits P) {h : List Ev} {p : VerifierProgram Bool} {h₀ : List Ev} {pos₀
    : Pos} :
    ∀ (p' : VerifierProgram Bool) (s : RunState dw) (h' : List Ev) {s_f :
        RunState dw} {hist : List Ev},
      Known σ P ℓ (capOf s.sponge.state) (h₀, pos₀) → ValidPending s.sponge.pending →
      s.sponge.ground = none → s.sponge.pending ≠ [] →
      consume kit (extract (kit.hashAt ℓ)) h₀ pos₀ s.sponge.pending = .done h (.node p) →
      QSteps h p h' p' →
      RootsInv (kit.hashAt ℓ) s.roots h' → P.Reachable h' → P.after h' = some p' →
      xrunC kit cmp (kit.hashAt ℓ) (lookF ℓ) p' s h' = some (true, s_f, hist) →
      ∃ (p_e : VerifierProgram Bool) (s_e : RunState dw) (h_e : List Ev),
        xrunC kit cmp (kit.hashAt ℓ) (lookF ℓ) p_e s_e h_e = some (true, s_f, hist) ∧
        RootsInv (kit.hashAt ℓ) s_e.roots h_e ∧ P.Reachable h_e ∧ P.after h_e = some p_e ∧
        (p_e ≠ .ret true → SpInv σ P ℓ s_e.sponge h_e p_e) ∧ Move p_e ∧ h' <+: h_e ∧
        NoBnd h' h_e ∧ s_e.proof.length ≤ s.proof.length ∧
        ((∃ κ ∈ (decode σ P ℓ).kinds, ind (C.D h) * esc C.D h_e p_e ≤ term C.D ℓ κ) ∨
          esc C.D h p = esc C.D h_e p_e)
  | .sample k, s, h', s_f, hist, hk, hv, hg0, hne, hc, hq, hR, hr, ha, hx => by
    simp only [xrunC, Option.bind_eq_some_iff] at hx
    obtain ⟨r, hr0, hx⟩ := hx
    obtain ⟨u, hu, rfl⟩ := (squeeze_option _ hg0 _).mp hr0
    rw [duplexInput_eq] at hu
    obtain ⟨hkind, hkn⟩ := duplex_read hf hk hv hu
    rw [hc] at hkind hkn
    have hsq : settle h p = some (h', .sample k) := by
      rw [settle_eq_of_qsteps hq]; rfl
    have hdec : decodeAt (.done h (.node p)) s.sponge.pending =
        (.sq h p, fun u ↦ some (h' ++ [Ev.sample (challengeOf u)], .node (k (challengeOf u)))) := by
      simp [decodeAt, hsq, hne]
    rw [hdec] at hkind hkn
    have hk' := hkn _ rfl
    have hr' := VerifierProgram.Reachable.sample (challengeOf u) hr ha
    have ha' := after_sample_step ha (challengeOf u)
    obtain ⟨p_e, s_e, h_e, hg, hx', hR', hre, hae, hse, hm, hp, hnb, hst⟩ :=
      follow C hf hcmp (k (challengeOf u)) { s with sponge := ⟨u, [], none⟩ } _
        (rootsInv_append_sample hR _) hr' ha' rfl
        ⟨⟨by simp, by simp⟩, rfl, _, _, _, _, hk', rfl, .refl _ _⟩ hx
    refine ⟨p_e, s_e, h_e, hx', hR', hre, hae, fun _ ↦ hse, hm, (List.prefix_append _ _).trans hp,
      noBnd_trans (noBnd_append_single (not_boundary_append_sample h' _)) hnb hp, hst,
      Or.inl ⟨_, hkind, ?_⟩⟩
    simp only [term, gv1_eq_of_qsteps C.D ℓ u hq]
    rw [← hg]
  | .query i ps k, s, h', s_f, hist, hk, hv, hg0, hne, hc, hq, hR, hr, ha, hx => by
    simp only [xrunC] at hx
    split at hx
    · next root ht w row hroot =>
      split at hx
      · next openings rest ho =>
        have hans := answer_of_openWithHashC (answersInjOff_hashAt hf) hR hroot (hcmp.at hR hr ha hroot) ho
        have hr' := VerifierProgram.Reachable.query hr ha hans
        have ha' := after_query_step ha (openings.map (·.leaf))
        obtain ⟨p_e, s_e, h_e, hx', hR', hre, hae, hse, hm, hp, hnb, hst, hres⟩ :=
          walk hf hcmp (k (openings.map (·.leaf)))
            { s with proof := rest } _
            hk hv hg0 hne hc (hq.snoc hans)
            (rootsInv_append_query hR _) hr' ha' hx
        exact ⟨p_e, s_e, h_e, hx', hR', hre, hae, hse, hm, (List.prefix_append _ _).trans hp,
          noBnd_trans (noBnd_append_single (not_boundary_append_query h' _)) hnb hp,
          hst.trans (length_le_of_openWithHashC ho), hres⟩
      · simp at hx
    · simp at hx
  | .ret true, s, h', _, _, hk, hv, hg0, _, hc, hq, hR, hr, ha, hx =>
    ⟨.ret true, s, h', hx, hR, hr, ha, fun _ ↦ ⟨hv, hg0, _, _, _, _, hk, hc, hq⟩, trivial,
      List.prefix_refl _, noBnd_refl _, le_rfl, Or.inr (esc_eq_of_qsteps C.D hq)⟩
  | .ret false, s, h', _, _, _, _, _, _, _, _, _, _, _, hx => by simp [xrunC] at hx
  | .fail, s, h', _, _, _, _, _, _, _, _, _, _, _, hx => by simp [xrunC] at hx
  | .read k', s, h', _, _, hk, hv, hg0, _, hc, hq, hR, hr, ha, hx =>
    ⟨.read k', s, h', hx, hR, hr, ha, fun _ ↦ ⟨hv, hg0, _, _, _, _, hk, hc, hq⟩, trivial,
      List.prefix_refl _, noBnd_refl _, le_rfl, Or.inr (esc_eq_of_qsteps C.D hq)⟩
  | .grind b k', s, h', _, _, hk, hv, hg0, _, hc, hq, hR, hr, ha, hx =>
    ⟨.grind b k', s, h', hx, hR, hr, ha, fun _ ↦ ⟨hv, hg0, _, _, _, _, hk, hc, hq⟩, trivial,
      List.prefix_refl _, noBnd_refl _, le_rfl, Or.inr (esc_eq_of_qsteps C.D hq)⟩
  | .commit ht w r k', s, h', _, _, hk, hv, hg0, _, hc, hq, hR, hr, ha, hx =>
    ⟨.commit ht w r k', s, h', hx, hR, hr, ha, fun _ ↦ ⟨hv, hg0, _, _, _, _, hk, hc, hq⟩, trivial,
      List.prefix_refl _, noBnd_refl _, le_rfl, Or.inr (esc_eq_of_qsteps C.D hq)⟩

/-- **Following a group whose first challenge a grind drew.** From the state a grind's
permutation left, its challenge waiting, the run's openings lead to the squeeze that returns that
challenge, and from there the group is followed as `gv` follows it; or to the verdict with no
squeeze. -/
theorem followGround (hf : ¬ Fail σ.toHashRefs ℓ) (hcmp : cmp.Fits P) {h : List Ev} {p : VerifierProgram Bool} :
    ∀ (p' : VerifierProgram Bool) (s : RunState dw) (h' : List Ev) {s_f :
        RunState dw} {hist : List Ev},
      s.sponge.pending = [] → s.sponge.ground = some (challengeOf s.sponge.state) →
      GroundKnown σ P ℓ s.sponge.state h p → QSteps h p h' p' →
      RootsInv (kit.hashAt ℓ) s.roots h' → P.Reachable h' → P.after h' = some p' →
      xrunC kit cmp (kit.hashAt ℓ) (lookF ℓ) p' s h' = some (true, s_f, hist) →
      ∃ (p_e : VerifierProgram Bool) (s_e : RunState dw) (h_e : List Ev),
        gv1 C.D ℓ s.sponge.state h p = esc C.D h_e p_e ∧
        xrunC kit cmp (kit.hashAt ℓ) (lookF ℓ) p_e s_e h_e = some (true, s_f, hist) ∧
        RootsInv (kit.hashAt ℓ) s_e.roots h_e ∧ P.Reachable h_e ∧ P.after h_e = some p_e ∧
        (p_e ≠ .ret true → SpInv σ P ℓ s_e.sponge h_e p_e) ∧ Move p_e ∧ h' <+: h_e ∧
        NoBnd h' h_e ∧ s_e.proof.length ≤ s.proof.length
  | .sample k, s, h', s_f, hist, hpe, hg, hgk, hq, hR, hr, ha, hx => by
    simp only [xrunC, squeeze_ground _ hg, Option.bind_some] at hx
    have hsq : settle h p = some (h', .sample k) := by
      rw [settle_eq_of_qsteps hq]; rfl
    have hk' := hgk _ _ hsq
    have hr' := VerifierProgram.Reachable.sample (challengeOf s.sponge.state) hr ha
    have ha' := after_sample_step ha (challengeOf s.sponge.state)
    obtain ⟨p_e, s_e, h_e, hgv, hx', hR', hre, hae, hse, hm, hp, hnb, hst⟩ :=
      follow C hf hcmp (k (challengeOf s.sponge.state))
        { s with sponge := { s.sponge with ground := none } } _
        (rootsInv_append_sample hR _) hr' ha' hpe
        ⟨⟨by simp [hpe], by simp [hpe]⟩, rfl, _, _, _, _, hk', by simp [hpe, consume],
          .refl _ _⟩ hx
    refine ⟨p_e, s_e, h_e, ?_, hx', hR', hre, hae, fun _ ↦ hse, hm,
      (List.prefix_append _ _).trans hp,
      noBnd_trans (noBnd_append_single (not_boundary_append_sample h' _)) hnb hp, hst⟩
    rw [gv1_eq_of_qsteps C.D ℓ _ hq]
    exact hgv
  | .query i ps k, s, h', s_f, hist, hpe, hg, hgk, hq, hR, hr, ha, hx => by
    simp only [xrunC] at hx
    split at hx
    · next root ht w row hroot =>
      split at hx
      · next openings rest ho =>
        have hans := answer_of_openWithHashC (answersInjOff_hashAt hf) hR hroot (hcmp.at hR hr ha hroot) ho
        have hr' := VerifierProgram.Reachable.query hr ha hans
        have ha' := after_query_step ha (openings.map (·.leaf))
        obtain ⟨p_e, s_e, h_e, hgv, hx', hR', hre, hae, hse, hm, hp, hnb, hst⟩ :=
          followGround hf hcmp (k (openings.map (·.leaf)))
            { s with proof := rest } _
            hpe hg hgk (hq.snoc hans)
            (rootsInv_append_query hR _) hr' ha' hx
        exact ⟨p_e, s_e, h_e, hgv, hx', hR', hre, hae, hse, hm,
          (List.prefix_append _ _).trans hp,
          noBnd_trans (noBnd_append_single (not_boundary_append_query h' _)) hnb hp,
          hst.trans (length_le_of_openWithHashC ho)⟩
      · simp at hx
    · simp at hx
  | .ret true, s, h', _, _, _, _, _, hq, hR, hr, ha, hx =>
    ⟨.ret true, s, h', by rw [gv1_eq_of_qsteps' C.D ℓ _ hq]; rfl, hx, hR, hr, ha,
      fun hne ↦ absurd rfl hne, trivial, List.prefix_refl _, noBnd_refl _, le_rfl⟩
  | .ret false, s, h', _, _, _, _, _, _, _, _, _, hx => by simp [xrunC] at hx
  | .fail, s, h', _, _, _, _, _, _, _, _, _, hx => by simp [xrunC] at hx
  | .read k', s, h', _, _, _, hg, _, _, _, _, _, hx => by
    simp only [xrunC, hg] at hx
    split at hx <;> simp_all
  | .grind b k', s, h', _, _, _, hg, _, _, _, _, _, hx => by
    simp only [xrunC, hg] at hx
    split at hx <;> simp_all
  | .commit ht w r k', s, h', _, _, _, hg, _, _, _, _, _, hx => by
    simp only [xrunC, hg] at hx
    split at hx <;> simp_all

/-- The group at a boundary is carried: after the seed, with no scalar waiting, by the state's
record; after a scalar or a commitment, with scalars waiting, at a history without proof of work,
by the record of the group's first squeeze. -/
def Carried {G : List Ev → Prop} (C : CertG P G) (ℓ : Log dw) (s : RunState dw) (h : List Ev) (p : VerifierProgram
    Bool) : Prop :=
  (s.sponge.pending = [] ∧ ∃ κ ∈ (decode σ P ℓ).kinds,
    ind (C.D h) * gv C.D ℓ s.sponge.state h p ≤ term C.D ℓ κ) ∨
  (s.sponge.pending ≠ [] ∧ grindBits h = 0)

/-- **The run at a boundary.** Either no challenge waits, the sponge's state is known at a
history and position from which its waiting scalars lead to `(h, p)`, and the group is carried;
or a grind's permutation left the state, its challenge waiting, and the group is carried by the
grind's record. -/
def BInv {G : List Ev → Prop} (C : CertG P G) (ℓ : Log dw) (s : RunState dw) (h : List Ev)
    (p : VerifierProgram Bool) : Prop :=
  (s.sponge.ground = none ∧ ValidPending s.sponge.pending ∧
    (∃ h₀ pos₀, Known σ P ℓ (capOf s.sponge.state) (h₀, pos₀) ∧
      consume kit (extract (kit.hashAt ℓ)) h₀ pos₀ s.sponge.pending = .done h (.node p)) ∧
    Carried (σ := σ) C ℓ s h p) ∨
  (s.sponge.pending = [] ∧ s.sponge.ground = some (challengeOf s.sponge.state) ∧
    GroundKnown σ P ℓ s.sponge.state h p ∧
    ∃ κ ∈ (decode σ P ℓ).kinds, ind (C.D h) * gv1 C.D ℓ s.sponge.state h p ≤ term C.D ℓ κ)

/-- **A group.** From a boundary whose group is carried, the run reaches the next prover move or
the verdict; either a record bounds `[D h]` times the escape probability there, or the group has
no squeeze and its escape probability is the one at its start. -/
theorem group (hf : ¬ Fail σ.toHashRefs ℓ) (hcmp : cmp.Fits P) {p : VerifierProgram Bool} {s : RunState dw} {h : List Ev}
    {s_f : RunState dw}
    {hist : List Ev} (hR : RootsInv (kit.hashAt ℓ) s.roots h) (hr : P.Reachable h)
    (ha : P.after h = some p) (hB : BInv (σ := σ) C ℓ s h p)
    (hx : xrunC kit cmp (kit.hashAt ℓ) (lookF ℓ) p s h = some (true, s_f, hist)) :
    ∃ (p_e : VerifierProgram Bool) (s_e : RunState dw) (h_e : List Ev),
      xrunC kit cmp (kit.hashAt ℓ) (lookF ℓ) p_e s_e h_e = some (true, s_f, hist) ∧
      RootsInv (kit.hashAt ℓ) s_e.roots h_e ∧ P.Reachable h_e ∧ P.after h_e = some p_e ∧
      (p_e ≠ .ret true → SpInv σ P ℓ s_e.sponge h_e p_e) ∧ Move p_e ∧ h <+: h_e ∧
      NoBnd h h_e ∧ s_e.proof.length ≤ s.proof.length ∧
      ((∃ κ ∈ (decode σ P ℓ).kinds, ind (C.D h) * esc C.D h_e p_e ≤ term C.D ℓ κ) ∨
        (esc C.D h p = esc C.D h_e p_e ∧ grindBits h = 0)) := by
  rcases hB with ⟨hg0, hv, ⟨h₀, pos₀, hk, hc⟩, hcar⟩ | ⟨hpe, hg, hgk, κ, hκ, hterm⟩
  · rcases hcar with ⟨hpe, κ, hκ, hterm⟩ | ⟨hne, hg⟩
    · obtain ⟨p_e, s_e, h_e, hgv, hx', hR', hre, hae, hse, hm, hp, hnb, hst⟩ :=
        follow C hf hcmp p s h hR hr ha hpe ⟨hv, hg0, h₀, pos₀, h, p, hk, hc, .refl _ _⟩ hx
      exact ⟨p_e, s_e, h_e, hx', hR', hre, hae, fun _ ↦ hse, hm, hp, hnb, hst,
        Or.inl ⟨κ, hκ, by rw [← hgv]; exact hterm⟩⟩
    · obtain ⟨p_e, s_e, h_e, hx', hR', hre, hae, hse, hm, hp, hnb, hst, hres⟩ :=
        walk C hf hcmp p s h hk hv hg0 hne hc (.refl _ _) hR hr ha hx
      exact ⟨p_e, s_e, h_e, hx', hR', hre, hae, hse, hm, hp, hnb, hst,
        hres.imp id fun he ↦ ⟨he, hg⟩⟩
  · obtain ⟨p_e, s_e, h_e, hgv, hx', hR', hre, hae, hse, hm, hp, hnb, hst⟩ :=
      followGround C hf hcmp p s h hpe hg hgk (.refl _ _) hR hr ha hx
    exact ⟨p_e, s_e, h_e, hx', hR', hre, hae, hse, hm, hp, hnb, hst,
      Or.inl ⟨κ, hκ, by rw [← hgv]; exact hterm⟩⟩

end Follow

/-! ### Prover moves -/

section Move

variable {G : List Ev → Prop} (C : CertG P G) {ℓ : Log dw}

/-- **A prover move.** From the run at a prover move, with the sponge's invariant, the run
reaches the next boundary, where the run's invariant holds and the group is carried; doom is
kept. -/
theorem move (hf : ¬ Fail σ.toHashRefs ℓ) (hfit : RowsFit P) {p : VerifierProgram Bool} (hm : Move p)
    (hp : ∀ a, p ≠ .ret a) {s : RunState dw}
    {h : List Ev} {s_f : RunState dw} {hist : List Ev} (hR : RootsInv (kit.hashAt ℓ) s.roots h)
    (hr : P.Reachable h) (ha : P.after h = some p) (hsp : SpInv σ P ℓ s.sponge h p)
    (hx : xrunC kit cmp (kit.hashAt ℓ) (lookF ℓ) p s h = some (true, s_f, hist)) :
    ∃ (s' : RunState dw) (h' : List Ev) (p' : VerifierProgram Bool),
      s'.proof.length < s.proof.length ∧ RootsInv (kit.hashAt ℓ) s'.roots h' ∧ P.Reachable h' ∧
      Boundary h' ∧ P.after h' = some p' ∧ BInv (σ := σ) C ℓ s' h' p' ∧
      xrunC kit cmp (kit.hashAt ℓ) (lookF ℓ) p' s' h' = some (true, s_f, hist) ∧
      (C.D h → C.D h') ∧ h <+: h' ∧ h'.length = h.length + 1 := by
  obtain ⟨hv, hg0, h₀, pos₀, h₁, p₁, hk, hc, hq⟩ := hsp
  have hset : settle h₁ p₁ = some (h, p) := by
    rw [settle_eq_of_qsteps hq, settle_self (not_query_of_move hm)]
  cases p with
  | ret a => exact absurd rfl (hp a)
  | sample _ => exact absurd hm id
  | query _ _ _ => exact absurd hm id
  | fail => exact absurd hm id
  | read k =>
    rcases hs : takeScalar s.proof with _ | ⟨x, rest⟩
    · simp [xrunC, hs] at hx
    · simp only [xrunC, hs, hg0, Option.bind_eq_some_iff] at hx
      obtain ⟨sp', hab, hx⟩ := hx
      obtain ⟨hv', hne', hg', h₀', pos₀', hk', hc'⟩ := absorb_step hf hk hv hc
        (fun p₁' he ↦ by cases he; exact ⟨h, _, hset, trivial⟩) (Or.inl rfl) hab
      have hr' := VerifierProgram.Reachable.read x hr ha
      have ha' := after_read_step ha x
      refine ⟨{ s with sponge := sp', proof := rest },
        h ++ [Ev.read x], k x, length_lt_of_takeScalar hs, rootsInv_append_read hR x, hr',
        boundary_append_read h x, ha', Or.inl ⟨hg'.trans hg0, hv', ⟨h₀', pos₀', hk', ?_⟩,
        Or.inr ⟨hne', grindBits_append_read h x⟩⟩, hx, fun hD ↦ C.read x hr ha hD,
        List.prefix_append _ _, by simp⟩
      rw [hc']
      simp [consume, hset]
  | grind b k =>
    rcases hs : takeScalar s.proof with _ | ⟨n, rest⟩
    · simp [xrunC, hs] at hx
    · simp only [xrunC, hs, hg0, Option.bind_eq_some_iff] at hx
      obtain ⟨r, hr0, hx⟩ := hx
      obtain ⟨sp1, hab, u, hu, rfl⟩ := (absorbNonce_option _ _ _ _).mp hr0
      obtain ⟨hv', -, -, h₀', pos₀', hk', hc'⟩ := absorb_step hf hk hv hc
        (fun p₁' he ↦ by cases he; exact ⟨h, _, hset, trivial⟩) (Or.inr rfl) hab
      have hgrd : consume kit (extract (kit.hashAt ℓ)) h₀' pos₀' sp1.pending = .grd h b k n := by
        rw [hc']
        simp [consume, hset]
      split at hx
      · rename_i hpow
        rw [duplexInput_eq] at hu
        obtain ⟨hkind, hkn⟩ := duplex_read hf hk' hv' hu
        rw [hgrd] at hkind hkn
        simp only [decodeAt] at hkind hkn
        have hgk : GroundKnown σ P ℓ u (h ++ [Ev.grind b]) k := by
          intro h₁' k' hs'
          exact hkn _ (by rw [hs'])
        have hr' := VerifierProgram.Reachable.grind hr ha
        have ha' := after_grind_step ha
        refine ⟨{ s with sponge := ⟨u, [], some (challengeOf u)⟩, proof := rest },
          h ++ [Ev.grind b], k, length_lt_of_takeScalar hs, rootsInv_append_grind hR b, hr',
          boundary_append_grind h b, ha', Or.inr ⟨rfl, rfl, hgk, _, hkind, ?_⟩, hx,
          fun hD ↦ C.grind hr ha hD, List.prefix_append _ _, by simp⟩
        simp only [term, powF, stGv, ind_of hpow, one_mul, le_refl]
      · simp at hx
  | commit ht w row k =>
    rcases hs : kit.takeRoot s.proof with _ | ⟨root, rest⟩
    · simp [xrunC, hs] at hx
    · simp only [xrunC, hs, hg0, Option.bind_eq_some_iff] at hx
      obtain ⟨sp0, h0, sp1, h1, hx⟩ := hx
      obtain ⟨hv0, -, hg0', h₀', pos₀', hk0, hc0⟩ := absorb_step hf hk hv hc
        (fun p₁' he ↦ by cases he; exact ⟨h, _, hset, trivial⟩) (Or.inl rfl) h0
      have hc0' : consume kit (extract (kit.hashAt ℓ)) h₀' pos₀' sp0.pending =
          .done h (.half ht w row k (kit.scalars root).1) := by
        rw [hc0]
        simp [consume, hset]
      obtain ⟨hv1, hne1, hg1, h₀'', pos₀'', hk1, hc1⟩ := absorb_step hf hk0 hv0 hc0'
        (fun p₁' he ↦ by cases he) (Or.inl rfl) h1
      have hr' := VerifierProgram.Reachable.commit (extract (kit.hashAt ℓ) root ht w) hr ha
        (wellShaped_extract _ _ _ _)
      have ha' := after_commit_step ha (extract (kit.hashAt ℓ) root ht w)
      refine ⟨{ s with sponge := sp1, proof := rest, roots := s.roots ++ [(root, ht, w, row)] },
        _, k, length_lt_of_takeRoot hs,
        rootsInv_append_commit hR root ht (hfit h ht w row k ha), hr',
        boundary_append_commit _ _ _ _, ha',
        Or.inl ⟨hg1.trans (hg0'.trans hg0), hv1, ⟨h₀'', pos₀'', hk1, ?_⟩,
          Or.inr ⟨hne1, grindBits_append_commit _ _ _ _⟩⟩, hx,
        fun hD ↦ C.commit _ hr ha (wellShaped_extract _ _ _ _) hD,
        List.prefix_append _ _, by simp⟩
      rw [hc1]
      simp [consume, kit.ofScalars_scalars]

end Move

/-! ### The final inequality -/

section Final

variable {G : List Ev → Prop} (C : CertG P G) {ℓ : Log dw}

theorem eq_take_of_prefix {h₀ h₁ hist : List Ev} (h0 : h₀ <+: hist) (h1 : h₁ <+: hist)
    (hl : h₀.length ≤ h₁.length) : h₀ = h₁.take h₀.length :=
  List.prefix_iff_eq_take.mp (List.prefix_of_prefix_length_le h0 h1 hl)

theorem term_le_termSum {κ : Shape × KeccakState} (hκ : κ ∈ (decode σ P ℓ).kinds) :
    term C.D ℓ κ ≤ termSum C.D σ P ℓ :=
  List.single_le_sum (fun _ _ ↦ bot_le) _ (List.mem_map_of_mem hκ)

/-- **The run from a boundary.** From a boundary of an accepting run whose group is carried, if a
boundary at least as long on the extracted history is doomed, the records' terms sum to at least
one. -/
theorem from_boundary (hf : ¬ Fail σ.toHashRefs ℓ) (hcmp : cmp.Fits P) (hfit : RowsFit P)
    (hε1 : ∀ h, grindBits h = 0 → C.ε h < 1) {s_f : RunState dw}
    {hist : List Ev} (hG : ¬ G hist) :
    ∀ (n : ℕ) (s : RunState dw) (h : List Ev) (p : VerifierProgram Bool),
        s.proof.length < n →
      RootsInv (kit.hashAt ℓ) s.roots h → P.Reachable h → P.after h = some p → Boundary h →
      BInv (σ := σ) C ℓ s h p → xrunC kit cmp (kit.hashAt ℓ) (lookF ℓ) p s h = some (true, s_f, hist) →
      (∃ h₀, h₀ <+: hist ∧ h.length ≤ h₀.length ∧ Boundary h₀ ∧ C.D h₀) →
      1 ≤ termSum C.D σ P ℓ
  | 0, _, _, _, hn, _, _, _, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, s, h, p, hn, hR, hr, ha, hb, hB, hx, hbad => by
    obtain ⟨p_e, s_e, h_e, hx', hR', hre, hae, hse, hm, hpre, hnb, hst, hres⟩ :=
      group C hf hcmp hR hr ha hB hx
    have hhist : h <+: hist := xrunC_prefix _ _ _ _ _ _ _ hx
    have hehist : h_e <+: hist := xrunC_prefix _ _ _ _ _ _ _ hx'
    by_cases hesc : C.D h ∧ ¬ C.D h_e
    · -- the group leaves doom
      rcases hres with ⟨κ, hκ, hterm⟩ | ⟨heq, hg⟩
      · calc (1 : ℝ≥0∞) = ind (C.D h) * esc C.D h_e p_e := by
              rw [ind_of hesc.1, one_mul, esc_move hm hesc.2]
          _ ≤ term C.D ℓ κ := hterm
          _ ≤ termSum C.D σ P ℓ := term_le_termSum C hκ
      · -- a group of openings only escapes with probability `0` or `1`; the certificate makes
        -- it `0`
        exfalso
        have h1 : esc C.D h p = 1 := by rw [heq, esc_move hm hesc.2]
        have h2 := esc_le_eps C hr hb ha hesc.1
        rw [h1] at h2
        exact absurd (hε1 h hg) (not_lt.mpr h2)
    have hcase : C.D h_e ∨ ¬ C.D h := by tauto
    -- a doomed boundary past `h` is past the group
    have hpast : ¬ C.D h → ∀ h₀, h₀ <+: hist → h.length ≤ h₀.length → Boundary h₀ → C.D h₀ →
        h_e.length < h₀.length := by
      intro hD h₀ hh₀ hl hb₀ hD₀
      by_contra hle
      rw [not_lt] at hle
      rcases Nat.lt_or_eq_of_le hl with hlt | heq
      · rw [eq_take_of_prefix hh₀ hehist hle] at hb₀
        exact hnb _ hlt hle hb₀
      · have : h₀ = h := by
          rw [eq_take_of_prefix hh₀ hhist (by omega), ← heq, List.take_length]
        exact hD (this ▸ hD₀)
    by_cases hret : p_e = .ret true
    · subst hret
      simp only [xrunC, Option.some.injEq, Prod.mk.injEq] at hx'
      obtain ⟨-, -, rfl⟩ := hx'
      rcases hcase with hD | hD
      · exact absurd (C.final hre hae hD) hG
      · obtain ⟨h₀, hh₀, hl, hb₀, hD₀⟩ := hbad
        have := hpast hD h₀ hh₀ hl hb₀ hD₀
        have := hh₀.length_le
        omega
    have hpm : ∀ a, p_e ≠ .ret a := by
      intro a hpa
      subst hpa
      cases a
      · exact hm
      · exact hret rfl
    obtain ⟨s', h', p', hlt, hR'', hr'', hb'', ha'', hB'', hx'', hDD, -, hlen'⟩ :=
      move C hf hfit hm hpm hR' hre hae (hse hret) hx'
    refine from_boundary hf hcmp hfit hε1 hG n s' h' p' (by omega) hR'' hr'' ha'' hb''
      hB'' hx'' ?_
    rcases hcase with hD | hD
    · exact ⟨h', xrunC_prefix _ _ _ _ _ _ _ hx'', le_rfl, hb'', hDD hD⟩
    · obtain ⟨h₀, hh₀, hl, hb₀, hD₀⟩ := hbad
      exact ⟨h₀, hh₀, by have := hpast hD h₀ hh₀ hl hb₀ hD₀; omega, hb₀, hD₀⟩

/-- **The final inequality.** If the seeded run of the statement `x`, from its roots and its root
history under the answers of a log without failure, a root of the program, its opened leaves
completed by a completion that fits the program, accepts `π` with every query answered by the
log, and some boundary prefix of the run's history past the root is doomed,
while the history fails `G`, the potential of the log is at least one. The certificate's escape
bounds are below one at histories without proof of work. -/
theorem final_ineqGen (hf : ¬ Fail σ.toHashRefs ℓ) (hcmp : cmp.Fits P) (hfit : RowsFit P)
    (hε1 : ∀ h, grindBits h = 0 → C.ε h < 1) {x : X} {π : Proof}
    (hroot : Rooted P (σ.rootH x (kit.hashAt ℓ)))
    (hR : RootsInv (kit.hashAt ℓ) (σ.pre x) (σ.rootH x (kit.hashAt ℓ)))
    {seed : KeccakState} {s : RunState dw} {hist : List Ev}
    (hseed : (σ.seed x).run (kit.hashAt ℓ) (lookF ℓ) = some seed)
    (hx : xrunC kit cmp (kit.hashAt ℓ) (lookF ℓ) (nodeAt P (σ.rootH x (kit.hashAt ℓ)))
      ⟨⟨seed, [], none⟩, π, σ.pre x⟩ (σ.rootH x (kit.hashAt ℓ)) = some (true, s, hist))
    (hG : ¬ G hist)
    (hbad : ∃ h₀, h₀ <+: hist ∧ (σ.rootH x (kit.hashAt ℓ)).length ≤ h₀.length ∧ Boundary h₀ ∧
      C.D h₀) :
    1 ≤ pot C.D σ P ℓ := by
  obtain ⟨hkind, hknown⟩ := seed_known (P := P) hf hseed hroot
  have hS : 1 ≤ termSum C.D σ P ℓ := by
    refine from_boundary C hf hcmp hfit hε1 hG (π.length + 1)
      ⟨⟨seed, [], none⟩, π, σ.pre x⟩ (σ.rootH x (kit.hashAt ℓ))
      (nodeAt P (σ.rootH x (kit.hashAt ℓ)))
      (Nat.lt_succ_self _) hR hroot.1 (after_nodeAt hroot) hroot.2.1
      (Or.inl ⟨rfl, ⟨by simp, by simp⟩, ⟨_, _, hknown, rfl⟩, Or.inl ⟨rfl, _, hkind, ?_⟩⟩) hx hbad
    simp only [term, powF, stGv, one_mul, le_refl]
  simp only [pot, hf, ↓reduceIte]
  exact le_min le_rfl hS

/-- **The final inequality, for a stock family of seedings.** If the seeded verifier of the
statement `x`, whose root is a root of the program, accepts `π` with every query answered by a log
without failure, and some boundary prefix of the extracted history past the root is doomed, while
the extracted history fails `G`, the potential of the log is at least one. The certificate's escape
bounds are below one at histories without proof of work. -/
theorem final_ineq {σ : Seeds X} {P : VerifierProgram Bool} {G : List Ev → Prop} (C : CertG P G)
    {ℓ : Log 4} (hf : ¬ Fail σ.refsOf ℓ) (hfit : RowsFit P)
    (hε1 : ∀ h, grindBits h = 0 → C.ε h < 1) {x : X}
    {π : Proof} (hroot : RootOk P (σ.root x))
    (hv : verify (lookH ℓ) (lookF ℓ) (σ.seed x) (nodeAt P (σ.root x)) π = some true)
    (hG : ¬ G (extractedFrom (lookH ℓ) (lookF ℓ) (σ.seed x) (nodeAt P (σ.root x)) (σ.root x) π))
    (hbad : ∃ h₀, h₀ <+: extractedFrom (lookH ℓ) (lookF ℓ) (σ.seed x) (nodeAt P (σ.root x))
      (σ.root x) π ∧ (σ.root x).length ≤ h₀.length ∧ Boundary h₀ ∧ C.D h₀) :
    1 ≤ pot C.D σ.gen P ℓ := by
  obtain ⟨seed, s, hseed, hx⟩ := xrun_of_verify_from (σ.root x) hv
  obtain ⟨c, hc⟩ := (xrun_iff_xrunC _ _ _ _ _ _ _).mp ⟨s, hx⟩
  rw [← hashAt_keccak ℓ] at hseed hc hG hbad
  exact final_ineqGen (σ := σ.gen) C hf (Completion.fits_stock P) hfit hε1 hroot.rooted
    ⟨hroot.2.2.2.1, fun _ hr ↦ absurd hr List.not_mem_nil⟩ hseed hc hG hbad

end Final

end

end

end LeanVM.Protocol.Compile.Rom
