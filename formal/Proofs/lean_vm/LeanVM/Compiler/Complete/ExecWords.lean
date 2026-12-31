/-
  LeanVM.Compiler.Complete.ExecWords

  The words of witness and computed hints (`HintWordsStmt`): a placed hint that is its core hint
  finds in the memory the words it writes.
-/

module

public import LeanVM.Compiler.Complete.ExecSpec

/-!
# The words of witness and computed hints

`hint_words : HintWordsStmt`. A core hint `ch` placed as `rh` (`hintForB`) names, in `rh`, the
cells of `ch`'s values, so the words the executor reads at the frame are the values' words, and the
words it writes are `ch`'s destination words:

* a witness pops its stream's entry after the pops `pre`, which `StreamsOf` puts at the index
  `cur` counts (`streamV_of`); its destination's words are the entry, in frame cells
  (`runA_stack`) or in the heap run from its pointer (`runA_heap`, a pointer kept shifted pinned
  by the exponents' uniqueness);
* a computed hint's destination words are its formula of what it reads (`Hint.Exact`), in frame
  cells or the heap run (`dest_run`); `log2Ceil` reads its bits from that run (`log2CeilM_eq`).
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Prover.Exec

@[expose] public section

variable {M : ℕ → E} {U fp : ℕ} {rd : Reader} {σ : Val} {locs : VMap Loc}

/-! ## Cells -/

theorem cellIs_get {v : V} {n : Cell} (h : cellIs locs v n = true) : locs[v]? = some (.cell n) := by
  unfold cellIs at h
  split at h
  · next m hm => rw [hm, beq_iff_eq.mp h]
  · exact absurd h (by simp)

theorem runIs_get {vs : List V} {base : Cell} (h : runIs locs vs base = true) (k : ℕ)
    (hk : k < vs.length) : locs[vs[k]]? = some (.cell (base + k)) := by
  unfold runIs at h
  rw [List.all_eq_true] at h
  exact cellIs_get (h (vs[k], k) (List.mem_zipIdx_iff_getElem?.mpr (by simp)))

/-- **Frame cells**: values in the cells from `base` on hold their words there. -/
theorem runA_stack {vs : List V} {base : Cell} (hU : U ≤ maxCells) (hr : runIs locs vs base = true)
    (hc : ∀ v ∈ vs, ∀ n, locs[v]? = some (.cell n) → fp + n < U ∧ M (fp + n) = σ v) :
    RunA M U (fp + base) (vs.map σ) := by
  intro k hk
  rw [List.length_map] at hk
  obtain ⟨h1, h2⟩ := hc _ (List.getElem_mem hk) _ (runIs_get hr k hk)
  refine ⟨by omega, hU, ?_⟩
  rw [List.getElem_map, ← h2, Nat.add_assoc]

/-- **A heap run**: the words a heap destination names from the pointer `g^b` are the memory's. -/
theorem runA_heap {p : V} {off len b : ℕ} (hU : U ≤ maxCells)
    (hrd : ∀ i < U, rd (addressOfIndex i) = some (M i)) (hp : σ p = ofK (g ^ b))
    (hb : b + off + len ≤ U) : RunA M U (b + off) ((Dest.heap p off len).words rd σ) := by
  intro k hk
  simp only [Dest.words, List.length_map, List.length_range] at hk
  refine ⟨by omega, hU, ?_⟩
  have ha : g ^ b * addressOfIndex (off + k) = addressOfIndex (b + off + k) := by
    simp only [addressOfIndex, ← pow_add, Nat.add_assoc]
  have hl : (σ p).limb 0 = g ^ b := by rw [hp]; simp
  simp only [Dest.words, List.getElem_map, List.getElem_range, hl, ha,
    hrd _ (show b + off + k < U by omega), Option.getD_some]

theorem words_heap_length {p : V} {off len : ℕ} : ((Dest.heap p off len).words rd σ).length = len := by
  simp [Dest.words]

/-- **A destination's run**: where `destIs` places it, from the frame or from the pointer its cell
holds, its words are the memory's. -/
theorem dest_run {d : Dest} {bd : BitsDest} {len : ℕ} (hU : U ≤ maxCells)
    (hrd : ∀ i < U, rd (addressOfIndex i) = some (M i)) (hlen : 0 < len)
    (hd : destIs locs d bd len = true)
    (hc : ∀ v ∈ destUses d, ∀ n, locs[v]? = some (.cell n) → fp + n < U ∧ M (fp + n) = σ v)
    (hh : ∀ p off len', d = .heap p off len' → ∃ b, σ p = ofK (g ^ b) ∧ b + off + len ≤ U) :
    ∃ b, DestV M fp b (destOf bd) ∧ b + len ≤ U ∧ RunA M U b (d.words rd σ) ∧
      (d.words rd σ).length = len := by
  cases d with
  | stack vs =>
    cases bd with
    | stack base =>
      simp only [destIs, Bool.and_eq_true, beq_iff_eq] at hd
      obtain ⟨hl, hr⟩ := hd
      have hR := runA_stack hU hr hc
      have hlast := (hR (len - 1) (by simp; omega)).1
      exact ⟨fp + base, rfl, by omega, hR, by simp [Dest.words, hl]⟩
    | heap _ => exact absurd hd (by simp [destIs])
  | heap p off len' =>
    cases bd with
    | stack _ => exact absurd hd (by simp [destIs])
    | heap ptr =>
      simp only [destIs, Bool.and_eq_true, beq_iff_eq] at hd
      obtain ⟨⟨rfl, rfl⟩, hcp⟩ := hd
      obtain ⟨b, hp, hb⟩ := hh p 0 _ rfl
      obtain ⟨-, hm⟩ := hc p (by simp [destUses]) ptr (cellIs_get hcp)
      refine ⟨b, ⟨hm.trans hp, by omega⟩, by omega, ?_, words_heap_length⟩
      simpa using runA_heap (off := 0) hU hrd hp hb

/-! ## Streams -/

theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {s : α} {v : β} :
    ∀ {l : List (α × β)}, l.lookup s = some v → (s, v) ∈ l
  | [], h => by simp [List.lookup] at h
  | (k, b) :: l, h => by
    unfold List.lookup at h
    split at h
    · next hk =>
      rw [beq_iff_eq.mp hk, Option.some_inj.mp h]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

/-- **A witness pops its stream's next entry**: after the pops `pre`, at the cursor counting
them. -/
theorem streamV_of {C : LeanVM.Prover.Exec.Ctx} {streams : List (String × List (List E))} {pre post : List Pop}
    {s : String} {e : List E} {cur : String → ℕ}
    (hC : C.streams = Std.HashMap.ofList (streams.map fun q => (q.1, q.2.toArray)))
    (hst : StreamsOf (pre ++ [(s, e)] ++ post) streams)
    (hcur : ∀ s, cur s = (pre.filter (·.1 == s)).length) : StreamV C cur s e := by
  obtain ⟨hnd, hl⟩ := hst
  have h : (pre.filter (·.1 == s)).map (·.2) ++ e :: (post.filter (·.1 == s)).map (·.2) =
      (streams.lookup s).getD [] := by
    rw [← hl s]
    simp [List.filter_append]
  cases hlk : streams.lookup s with
  | none => rw [hlk] at h; simp at h
  | some l =>
    rw [hlk, Option.getD_some] at h
    refine ⟨l.toArray, ?_, ?_⟩
    · rw [hC]
      refine Std.HashMap.getElem?_ofList_of_mem (k := s) (beq_self_eq_true s) ?_ ?_
      · rw [List.pairwise_map]
        have hnd' : streams.Pairwise fun a b => a.1 ≠ b.1 := List.pairwise_map.mp hnd
        exact hnd'.imp fun hne => beq_eq_false_iff_ne.mpr hne
      · exact List.mem_map.mpr ⟨(s, l), mem_of_lookup hlk, rfl⟩
    · rw [hcur, List.getElem?_toArray, ← h]
      simp

/-! ## `log2Ceil`'s read -/

theorem foldl_eq_of_mem {f f' : ℕ → ℕ → ℕ} :
    ∀ (l : List ℕ) (a : ℕ), (∀ w, ∀ j ∈ l, f w j = f' w j) → l.foldl f a = l.foldl f' a
  | [], _, _ => rfl
  | j :: l, a, h => by
    simp only [List.foldl_cons]
    rw [h a j List.mem_cons_self]
    exact foldl_eq_of_mem l _ fun w i hi => h w i (List.mem_cons_of_mem _ hi)

theorem log2CeilM_eq {ws : List E} {b nbits : ℕ} (h : ∀ j < nbits, ws.getD j 0 = M (b + j)) :
    log2CeilM M b nbits = clog2 (bitsNat ws nbits) := by
  have hf : (List.range nbits).foldl (fun w j ↦ if M (b + j) = 0 then w else w + 2 ^ j) 0 =
      bitsNat ws nbits := by
    unfold bitsNat
    exact foldl_eq_of_mem _ _ fun w j hj => by rw [h j (List.mem_range.mp hj)]
  unfold log2CeilM
  rw [hf]
  rfl

/-! ## The statement -/

/-- **D/E. The words of witness and computed hints.** -/
theorem hint_words : HintWordsStmt := by
  intro C streams M U fp cur rd σ locs ch rh pre post hU hC hfor hbuf hrd hcell hshift hheap hex
    hst hcur
  have hmc : maxCells = 1073741824 := by norm_num [maxCells_eq]
  have h64 : (2 : ℕ) ^ 64 - 1 = 18446744073709551615 := by norm_num
  cases ch with
  | witness s d =>
    cases d with
    | stack vs =>
      cases rh <;> try (simp [hintForB] at hfor; done)
      case witnessStack s' base len =>
        simp only [hintForB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfor
        obtain ⟨⟨⟨rfl, rfl⟩, h0⟩, hr⟩ := hfor
        dsimp only [execHint, WordVal]
        exact ⟨vs.map σ, streamV_of hC hst hcur, by simp, h0,
          runA_stack hU hr fun v hv => hcell v (by simpa [hintUses, destUses] using hv)⟩
    | heap p off len =>
      cases rh <;> try (simp [hintForB] at hfor; done)
      case witnessHeap s' ptr lo len' =>
        simp only [hintForB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfor
        obtain ⟨⟨⟨rfl, rfl⟩, h0⟩, hr⟩ := hfor
        dsimp only [execHint, WordVal]
        obtain ⟨b, hp, hb⟩ := hheap _ _ _ rfl
        have hR := runA_heap hU hrd hp hb
        have hS := streamV_of (e := (Dest.heap p off len).words rd σ) hC hst hcur
        unfold slotIs at hr
        split at hr
        · next n hn =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          obtain ⟨-, hm⟩ := hcell p (by simp [hintUses, destUses]) _ hn
          exact ⟨b, _, ⟨hm.trans hp, by omega⟩, hS, words_heap_length, h0, hR⟩
        · next n ex hn =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          obtain ⟨-, hσ, b', hb'1, hb'2⟩ := hshift p (by simp [ptrOf, Memory.Hint.heapDest]) _ _ hn
          have hk : ofK (g ^ b) = ofK (g ^ (b' + ex)) := by
            rw [← hp, hσ, hb'1, pow_add, ofK_mul]
          have hbe : b = b' + ex :=
            gpow_injOn (show b < 2 ^ 64 - 1 by rw [h64]; omega)
              (show b' + ex < 2 ^ 64 - 1 by rw [h64]; omega)
              (ofK_injective hk)
          refine ⟨b', _, ⟨hb'1, by omega⟩, hS, words_heap_length, h0, ?_⟩
          rw [← Nat.add_assoc, ← hbe]
          exact hR
        · exact absurd hr (by simp)
  | bits v start nbits d =>
    cases rh <;> try (simp [hintForB] at hfor; done)
    case bitDecompose c b nbits' =>
      simp only [hintForB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfor
      obtain ⟨⟨⟨⟨rfl, rfl⟩, h0⟩, hc⟩, hd⟩ := hfor
      dsimp only [execHint, WordVal]
      obtain ⟨-, hm⟩ := hcell v (by simp [hintUses]) c (cellIs_get hc)
      obtain ⟨b0, hdv, -, hR, -⟩ := dest_run hU hrd h0 hd
        (fun u hu => hcell u (by simp [hintUses, hu]))
        (fun p off len' hdp => by subst hdp; exact hheap _ _ _ rfl)
      have hx : d.words rd σ = _ := hex
      refine ⟨h0, b0, hdv, ?_⟩
      rw [hm]
      simpa [hx] using hR
  | bitsExp v nbits d =>
    cases rh <;> try (simp [hintForB] at hfor; done)
    case bitDecomposeExp c b nbits' =>
      simp only [hintForB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfor
      obtain ⟨⟨⟨⟨rfl, h0⟩, h62⟩, hc⟩, hd⟩ := hfor
      dsimp only [execHint, WordVal]
      obtain ⟨-, hm⟩ := hcell v (by simp [hintUses]) c (cellIs_get hc)
      obtain ⟨b0, hdv, -, hR, -⟩ := dest_run hU hrd h0 hd
        (fun u hu => hcell u (by simp [hintUses, hu]))
        (fun p off len' hdp => by subst hdp; exact hheap _ _ _ rfl)
      obtain ⟨n, hn, hv, hx⟩ := hex
      refine ⟨h62, h0, n, b0, hm.trans hv, hn, hdv, ?_⟩
      rw [← hx]
      exact hR
  | digitsExp v nbits nd db st sc d =>
    cases rh <;> try (simp [hintForB] at hfor; done)
    case digitDecomposeExp c b nbits' nd' db' st' sc' =>
      simp only [hintForB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfor
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, h0⟩, h62⟩, hc⟩, hsc⟩, hd⟩ := hfor
      dsimp only [execHint, WordVal]
      obtain ⟨-, hm⟩ := hcell v (by simp [hintUses]) c (cellIs_get hc)
      obtain ⟨b0, hdv, -, hR, -⟩ := dest_run hU hrd h0 hd
        (fun u hu => hcell u (by simp [hintUses, hu]))
        (fun p off len' hdp => by subst hdp; exact hheap _ _ _ rfl)
      obtain ⟨n, st0, hn, hv, hs, hx⟩ := hex
      refine ⟨h62, h0, n, st0, b0, hm.trans hv, hn, ?_, hdv, ?_⟩
      · cases sc with
        | none =>
          cases sc' with
          | none => exact hs
          | some _ => exact absurd hsc (by simp)
        | some x =>
          cases sc' with
          | none => exact absurd hsc (by simp)
          | some y =>
            obtain ⟨-, hy⟩ := hcell x (by simp [hintUses]) y (cellIs_get (v := x) (n := y) hsc)
            obtain ⟨hs1, hs2⟩ := hs
            exact ⟨hy.trans hs2, hs1⟩
      · rw [← hx]
        exact hR
  | windowsExp v start width count d =>
    cases rh <;> try (simp [hintForB] at hfor; done)
    case windowsExp c b skip start' width' count' =>
      simp only [hintForB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfor
      obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, h0⟩, hc⟩, hd⟩ := hfor
      dsimp only [execHint, WordVal]
      obtain ⟨-, hm⟩ := hcell v (by simp [hintUses]) c (cellIs_get hc)
      have hx : d.words rd σ = _ := hex
      refine ⟨h0, ?_⟩
      rw [hm, ← hx]
      cases d with
      | stack vs =>
        cases b with
        | stack base =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hd
          obtain ⟨hl, hr⟩ := hd
          have hR := runA_stack hU hr fun u hu => hcell u (by simp [hintUses, destUses, hu])
          have hlast := (hR (count - 1) (by simp; omega)).1
          refine ⟨fp + base, rfl, by omega, ?_⟩
          rw [Nat.add_assoc]
          exact hR
        | heap _ => exact absurd hd (by simp)
      | heap p off len =>
        cases b with
        | stack _ => exact absurd hd (by simp)
        | heap ptr =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hd
          obtain ⟨⟨rfl, rfl⟩, hcp⟩ := hd
          obtain ⟨b0, hp, hb⟩ := hheap _ _ _ rfl
          obtain ⟨-, hpm⟩ := hcell p (by simp [hintUses, destUses]) ptr (cellIs_get hcp)
          exact ⟨b0, ⟨hpm.trans hp, by omega⟩, by omega, runA_heap hU hrd hp hb⟩
  | limbs v ds =>
    cases rh <;> try (simp [hintForB] at hfor; done)
    case fieldLimbs c base len =>
      simp only [hintForB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfor
      obtain ⟨⟨⟨rfl, h0⟩, hc⟩, hr⟩ := hfor
      dsimp only [execHint, WordVal]
      obtain ⟨-, hm⟩ := hcell v (by simp [hintUses]) c (cellIs_get hc)
      have hx : ds.map σ = _ := hex
      refine ⟨h0, ?_⟩
      rw [hm, ← hx]
      exact runA_stack hU hr fun u hu => hcell u (by simp [hintUses, hu])
  | log2Ceil bits nbits floor dst =>
    cases rh <;> try (simp [hintForB] at hfor; done)
    case log2Ceil b c nbits' floor' =>
      simp only [hintForB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfor
      obtain ⟨⟨⟨⟨rfl, rfl⟩, h0⟩, hc⟩, hd⟩ := hfor
      dsimp only [execHint, WordVal]
      obtain ⟨hcu, hm⟩ := hcell dst (by simp [hintUses]) c (cellIs_get hc)
      obtain ⟨b0, hdv, hb0, hR, hl⟩ := dest_run hU hrd h0 hd
        (fun u hu => hcell u (by simp [hintUses, hu]))
        (fun p off len' hdp => by subst hdp; exact hheap _ _ _ rfl)
      have hx : σ dst = _ := hex
      refine ⟨b0, hdv, by omega, by omega, hcu, ?_⟩
      have hL := log2CeilM_eq (M := M) (b := b0) (nbits := nbits) (ws := bits.words rd σ)
        fun j hj => by
          obtain ⟨-, -, hj'⟩ := hR j (by omega)
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, hj']
      rw [hm, hx, hL]
  | inverse x dst =>
    cases rh <;> try (simp [hintForB] at hfor; done)
    case inverse c d =>
      simp only [hintForB, Bool.and_eq_true] at hfor
      obtain ⟨hc, hd⟩ := hfor
      dsimp only [execHint, WordVal]
      obtain ⟨-, hmx⟩ := hcell x (by simp [hintUses]) c (cellIs_get hc)
      obtain ⟨hdu, hmd⟩ := hcell dst (by simp [hintUses]) d (cellIs_get hd)
      have hx : σ dst = _ := hex
      exact ⟨by omega, hdu, by rw [hmd, hmx, hx]⟩
  | alloc _ _ => exact absurd hbuf (by simp [isHeapBufB])
  | allocDyn _ _ => exact absurd hbuf (by simp [isHeapBufB])

end
end LeanVM.Compiler.Complete

/-- info: 'LeanVM.Compiler.Complete.hint_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Compiler.Complete.hint_words
