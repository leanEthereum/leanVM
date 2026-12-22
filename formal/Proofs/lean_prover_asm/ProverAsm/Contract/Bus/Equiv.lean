module

public import Bridge.ProverAsm.Statement.Bus.X64
public import ProverAsm.Model.Gkr.Vertical.Kernels
public import ProverAsm.Model.Table.Top
import Mathlib.Tactic.Ring

/-!
# The bus's statements are the models'

The trusted contracts of `gkr::prove_products_with` and `table_sumcheck::prove`
(`ProverAsm.Statement.Bus.X64`) state the transcript's moves as the specification's scripts. The machine proofs
follow the Rust-shaped models (`ProverAsm.Model.Gkr`, `ProverAsm.Model.Table`); this module proves that the models
make those moves, on the values the contracts' memory holds:

- `transcriptRun_bind`: a script's run on the transcript, stage by stage.
- `leavesOk_of`, `proveProducts_spec`: `Leaves` holding the leaves of the trees of `P` (`LeavesOf`) are the
  model's `LeavesOk`, and the model's `proveProducts` on them makes `productsA`'s moves, to the same point and
  values (the model's `proveProducts_vertical_eq`), for every thread count, with the model's vertical kernels
  (`Vertical.kernels`).
- `productsInto_spec`: the model's `products_into` forms the level two above (`mulPairsA` twice).
- `represents_busFormTerms`, `prove_spec`: a table's summand as monomials (`busFormTerms`) represents the
  model's `Summand.new` of its `BusForm`, and the model's `prove` on the inputs makes `tableSumcheckA`'s moves,
  to every table's claims `tableClaim` at the point the rounds bind, the challenges reversed (`rounds_eq_chi`, the
  model's `rounds_eq` with the point tracked, and `claims_eq`, `claimsOf_eq`).
-/

public section

namespace ProverAsm.Contract.Bus

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Protocol.Verifier
open ProverAsm.Statement.Bus

/-! ## A script on the transcript -/

/-- **A script's run, stage by stage**: the run of `s` then of `f` on its value, the bytes appended. -/
theorem transcriptRun_bind {α β : Type} (f : α → Script β) :
    ∀ (s : Script α) (sp : Sponge), transcriptRun (s.bind f) sp =
      (transcriptRun s sp).bind fun r ↦
        (transcriptRun (f r.1) r.2.1).map fun q ↦ (q.1, q.2.1, r.2.2 ++ q.2.2)
  | .ret a, sp => by
    show transcriptRun (f a) sp = (transcriptRun (f a) sp).map _
    rcases transcriptRun (f a) sp with _ | q <;> rfl
  | .send x k, sp => by
    show (transcriptRun (k.bind f) (ProverAsm.Statement.Transcript.observed sp x)).map _ = _
    rw [transcriptRun_bind f k]
    show _ = ((transcriptRun k (ProverAsm.Statement.Transcript.observed sp x)).map _).bind _
    rcases transcriptRun k (ProverAsm.Statement.Transcript.observed sp x) with _ | r
    · rfl
    · rcases h : transcriptRun (f r.1) r.2.1 with _ | q
      · simp [Option.map, Option.bind, h]
      · simp [Option.map, Option.bind, h, List.append_assoc]
  | .sample k, sp => transcriptRun_bind f (k _) _
  | .grind _, _ => rfl
  | .commit _ _, _ => rfl
  | .query _, _ => rfl

/-! ## The GKR -/

/-- The model's `Leaves` of what a `Leaves` holds. -/
def toLeaves (l : LeafVecs) : ProverAsm.Model.Gkr.Leaves :=
  ⟨l.values.toArray, l.fours.toArray, l.sixteens.toArray, l.ones⟩

/-- The specification's `log2Ceil` is `log2_ceil_usize`'s model. -/
theorem log2Ceil_eq (n : Nat) : ProverAsm.Model.Gkr.log2Ceil n = LeanVM.log2Ceil n := by
  unfold ProverAsm.Model.Gkr.log2Ceil LeanVM.log2Ceil LeanVM.bitLength
  by_cases h : n ≤ 1
  · simp only [h, ↓reduceIte, show n - 1 = 0 by omega]
  · simp only [h, ↓reduceIte, show n - 1 ≠ 0 by omega]

theorem levelRep_of {s : List E} {T : Array E} (h : StoresLevel s T) :
    ProverAsm.Model.Gkr.LevelRep s.toArray T := by
  obtain ⟨h0, hle, hv⟩ := h
  refine ⟨by simpa using h0, by simpa using hle, fun i hi ↦ ?_⟩
  rw [hv i hi, List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, List.getElem?_toArray]

/-- **Stored leaves are the model's**: `LeavesOf` is the model's `LeavesOk`. -/
theorem leavesOk_of {P : Array E} {D : Nat} {l : LeafVecs} (h : LeavesOf P D l) :
    ProverAsm.Model.Gkr.LeavesOk P D (toLeaves l) := by
  obtain ⟨hsize, hv, h4, h16, hpw, hones⟩ := h
  refine ⟨hsize, levelRep_of hv, fun hD ↦ ?_, fun hD ↦ ?_, ⟨hpw, fun r hr ↦ (hones r hr).1⟩,
    fun r hr ↦ (hones r hr).2⟩
  · have := levelRep_of (h4 hD)
    rwa [ProverAsm.Model.Gkr.getD_treeLayers D P 2 hD] at this
  · have := levelRep_of (h16 hD)
    rwa [ProverAsm.Model.Gkr.getD_treeLayers D P 4 hD] at this

/-- **The model's products' prover makes `productsA`'s moves**: on `Leaves` holding the leaves of the trees of
`P`, the first tree `log2Ceil` deep, the first two roots equal, for every thread count, with the model's vertical
kernels. -/
theorem proveProducts_spec (threads D : Nat)
    (leaves : Fin 3 → LeafVecs) (P : Fin 3 → Array E) (hD : D = LeanVM.log2Ceil (leaves 0).values.length)
    (hok : ∀ t, LeavesOf (P t) D (leaves t))
    (hroot : ((treeLayers D (P 1)).getD D #[]).getD 0 0 = ((treeLayers D (P 0)).getD D #[]).getD 0 0) :
    (ProverAsm.Model.Gkr.proveProducts ProverAsm.Model.Gkr.Vertical.kernels threads
        fun t ↦ toLeaves (leaves t)).bind
        (fun p ↦ .ret (p.point, [p.values 0, p.values 1, p.values 2])) = productsA D P := by
  refine ProverAsm.Model.Gkr.Vertical.proveProducts_vertical_eq threads D _ P ?_
    (fun t ↦ leavesOk_of (hok t)) ?_
  · simp only [toLeaves, List.size_toArray, log2Ceil_eq, hD]
  · rwa [← ProverAsm.Model.Gkr.getD_treeLayers D (P 1) D le_rfl,
      ← ProverAsm.Model.Gkr.getD_treeLayers D (P 0) D le_rfl]

/-- **The model's `products_into` forms the level two above** (`mulPairsA` twice), with the model's vertical
kernels. -/
theorem productsInto_spec (c : Array E) :
    (ProverAsm.Model.Gkr.productsInto ProverAsm.Model.Gkr.Vertical.kernels c).toList =
      (mulPairsA (mulPairsA c)).toList := by
  rw [ProverAsm.Model.Gkr.productsInto_toList ProverAsm.Model.Gkr.Vertical.kernels_sound]
  apply List.ext_getElem
  · simp [ProverAsm.Model.Gkr.size_mulPairsA, Nat.div_div_eq_div_mul]
  · intro i h1 h2
    have hi : i < c.size / 4 := by simpa using h1
    have h2' : i < (mulPairsA c).size / 2 := by rw [ProverAsm.Model.Gkr.size_mulPairsA]; omega
    rw [List.getElem_map, List.getElem_range, Array.getElem_toList, Array.getElem_eq_getD 0,
      ProverAsm.Model.Gkr.getD_mulPairsA _ h2', ProverAsm.Model.Gkr.getD_mulPairsA _ (by omega),
      ProverAsm.Model.Gkr.getD_mulPairsA _ (by omega), ProverAsm.Model.Gkr.prod4]
    rw [show 2 * (2 * i) = 4 * i by omega,
      show 2 * (2 * i + 1) = 4 * i + 2 by omega]

/-! ## The table sumcheck -/

/-- The model's `BusForm` of a table's input. -/
def toForm (t : TableInputData) : ProverAsm.Model.Table.BusForm := ⟨t.coeffs, t.prods, t.constant⟩

/-- The model's `TableInput` of a table's input. -/
def toInput (t : TableInputData) : ProverAsm.Model.Table.TableInput :=
  ⟨t.tau, t.cols.map List.toArray, toForm t⟩

/-- **A summand's monomials represent it**: `busFormTerms` is, at every point, the model's summand of the
form, of degree at most two, when its products read its columns. -/
theorem represents_busFormTerms (t : TableInputData)
    (hp : ∀ p ∈ t.prods, p.1 < t.coeffs.length ∧ p.2.1 < t.coeffs.length) :
    ProverAsm.Model.Table.Represents (ProverAsm.Model.Table.Summand.new (toForm t)) (busFormTerms t) := by
  refine ⟨fun v ↦ ?_, fun term hterm ↦ ?_⟩
  · rw [ProverAsm.Model.Table.Summand.new_eval (toForm t) hp v, ProverAsm.Model.Table.evaluate_eq]
    simp only [busFormTerms, ProverAsm.Model.Table.BusForm.eval, toForm, List.map_cons, List.map_append,
      List.map_map, List.sum_cons, List.sum_append, List.foldl_nil]
    rw [add_assoc]
    exact congrArg (t.constant + ·) (congrArg₂ (· + ·)
      (congrArg List.sum (List.map_congr_left fun ci _ ↦ by obtain ⟨c, i⟩ := ci; rfl))
      (congrArg List.sum (List.map_congr_left fun p _ ↦ by
        obtain ⟨a, b, q⟩ := p
        show q * v a * v b = v a * v b * q
        ring)))
  · simp only [busFormTerms, List.mem_cons, List.mem_append, List.mem_map] at hterm
    rcases hterm with (rfl | ⟨ci, -, rfl⟩) | ⟨p, -, rfl⟩ <;> simp

/-- The setup of the inputs `ts` at the point `zeta`. -/
def setupOf (zeta : List E) (ts : List TableInputData) : ProverAsm.Model.Table.Setup :=
  let logs := ts.map (·.tau)
  let terms := (ts.map busFormTerms).toArray
  let F0 := tableColsA ts
  ⟨zeta, logs, terms, tableSigmas zeta logs terms F0,
    fun t ↦ ProverAsm.Model.Table.Summand.new (toForm (ts.getD t default)),
    fun t ↦ (ts.getD t default).cols.map List.toArray, F0, logs.foldl max 0⟩

theorem getD_map_default {α β : Type} [Inhabited α] [Inhabited β] (f : α → β) (l : List α) {i : Nat}
    (hi : i < l.length) : (l.map f).getD i default = f (l.getD i default) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem getD_tableColsA (ts : List TableInputData) {t : Nat} (ht : t < ts.length) (i : Nat) :
    ((tableColsA ts).getD t #[]).getD i #[] =
      (((ts.getD t default).cols.map List.toArray).getD i #[]).map ofK := by
  simp only [tableColsA, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.map_some, Option.getD_some]
  rcases Nat.lt_or_ge i (ts[t]).cols.length with hi | hi
  · simp [List.getElem?_eq_getElem hi]
  · simp [List.getElem?_eq_none hi]

theorem size_tableColsA (ts : List TableInputData) {t : Nat} (ht : t < ts.length) :
    ((tableColsA ts).getD t #[]).size = (ts.getD t default).cols.length := by
  simp [tableColsA, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]

/-- **The inputs' setup holds the model's facts**, under `table_sumcheck::prove`'s preconditions. -/
theorem setupOf_ok (zeta : List E) (ts : List TableInputData) (hlen : ts.length = 6)
    (hshape : ∀ t ∈ ts, (∀ c ∈ t.cols, c.length = 2 ^ t.tau) ∧
      ∀ p ∈ t.prods, p.1 < t.coeffs.length ∧ p.2.1 < t.coeffs.length)
    (hn : (ts.map (·.tau)).foldl max 0 ≤ zeta.length) :
    (setupOf zeta ts).Ok ∧ ProverAsm.Model.Table.InputsOf (setupOf zeta ts) (ts.map toInput) := by
  have hmem : ∀ t < 6, ts.getD t default ∈ ts := fun t ht ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
  have htau : ∀ t < 6, (ts.map (·.tau)).getD t 0 = (ts.getD t default).tau := fun t ht ↦ by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show t < ts.length by omega)]
  refine ⟨⟨fun t ht ↦ ?_, hn, fun t ht ↦ ?_, fun t _ ↦ ProverAsm.Model.Table.usedCovers_new _,
    fun t ht i ↦ ?_, fun t ht ↦ ?_, fun t ht i hi ↦ ?_, fun t ht hlt ↦ ?_⟩,
    ⟨by simp [hlen], fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩⟩
  · show (ts.map (·.tau)).getD t 0 ≤ (ts.map (·.tau)).foldl max 0
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]
    exact (ProverAsm.Model.Table.le_foldl_max _ 0).2 _ (List.getElem_mem _)
  · have e : ((ts.map busFormTerms).toArray).getD t [] = busFormTerms (ts.getD t default) := by
      simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show t < ts.length by omega)]
    show ProverAsm.Model.Table.Represents _ (((ts.map busFormTerms).toArray).getD t [])
    rw [e]
    exact represents_busFormTerms _ (hshape _ (hmem t ht)).2
  · exact (getD_tableColsA ts (by omega) i).symm
  · show ((ts.getD t default).cols.map List.toArray).length = ((tableColsA ts).getD t #[]).size
    rw [size_tableColsA ts (by omega), List.length_map]
  · show (((tableColsA ts).getD t #[]).getD i #[]).size = 2 ^ (ts.map (·.tau)).getD t 0
    change i < ((tableColsA ts).getD t #[]).size at hi
    have hi' : i < (ts.getD t default).cols.length := by rwa [size_tableColsA ts (by omega)] at hi
    rw [getD_tableColsA ts (by omega), htau t ht, Array.size_map, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some, Option.getD_some, List.size_toArray]
    exact (hshape _ (hmem t ht)).1 _ (List.getElem_mem _)
  · show (tableSigmas zeta (ts.map (·.tau)) (ts.map busFormTerms).toArray (tableColsA ts)).getD t 0 = _
    simp only [tableSigmas]
    rw [ProverAsm.Model.Table.getD_ofFn6 _ ht]
    have hlt' : (ts.map (·.tau)).getD t 0 < (ts.map (·.tau)).foldl max 0 := hlt
    simp only [tableSigma, hlt', ↓reduceIte, ProverAsm.Model.Table.nat_fold_sum]
    rfl
  · rw [getD_map_default toInput ts (by omega)]; exact (htau t ht).symm
  · rw [getD_map_default toInput ts (by omega)]; rfl
  · rw [getD_map_default toInput ts (by omega)]; rfl
  · show ((ts.map toInput).map (·.tau)).foldl max 0 = (ts.map (·.tau)).foldl max 0
    rw [List.map_map]; rfl

/-- **The claims are `tableClaim`'s**: each table's point `chi[..τ]` and its columns' evaluations there, each
sent in order. -/
theorem claimsOf_eq (chi : List E) :
    ∀ ts : List ProverAsm.Model.Table.Table, ProverAsm.Model.Table.claimsOf chi ts =
      (Script.sendList (ts.flatMap (ProverAsm.Model.Table.evalsOf chi))).bind
        fun _ ↦ .ret (ts.map fun T ↦ ⟨chi.take T.tau, ProverAsm.Model.Table.evalsOf chi T⟩)
  | [] => rfl
  | T :: ts => by
    rw [ProverAsm.Model.Table.claimsOf, claimsOf_eq chi ts, List.flatMap_cons,
      ← ProverAsm.Model.Table.sendList_append]
    simp only [ProverAsm.Model.Table.Script.bind_assoc]
    rfl

theorem set_replicate (a : E) (acc : List E) :
    ∀ left, (List.replicate (left + 1) (0 : E) ++ acc).set left a = List.replicate left 0 ++ a :: acc
  | 0 => rfl
  | l + 1 => by
    rw [List.replicate_succ, List.cons_append, List.set_cons_succ, set_replicate a acc l]
    rfl

/-- The model's rounds are the specification's sumcheck, for continuations of any type, the point the rounds bind
the challenges reversed (the model's `rounds_eq`, with the point tracked). -/
theorem rounds_eq_chi {S : ProverAsm.Model.Table.Setup} (hS : S.Ok) {γ : Type} :
    ∀ (left : Nat) (d : ProverAsm.Model.Table.Driver) (st : TableState) (acc : List E),
    ProverAsm.Model.Table.Rel S left d st → d.chi = List.replicate left 0 ++ acc →
    ∀ (K : ProverAsm.Model.Table.Driver → Script γ) (K' : List E × TableState → Script γ),
      (∀ d' st' cs, ProverAsm.Model.Table.Rel S 0 d' st' → d'.chi = cs.reverse ++ acc → K d' = K' (cs, st')) →
      (ProverAsm.Model.Table.rounds S.zeta left d).bind K =
        (sumcheckBy (tableRound S.zeta S.logs S.terms S.sigma) (tableFold S.zeta S.logs)
          (List.replicate left none) st).bind K'
  | 0, d, st, acc, hR, hc, K, K', hK => hK d st [] hR (by simpa using hc)
  | left + 1, d, st, acc, hR, hc, K, K', hK => by
    obtain ⟨hwire, hnext⟩ := ProverAsm.Model.Table.round_step hS hR
    simp only [ProverAsm.Model.Table.rounds, List.replicate_succ, sumcheckBy,
      ProverAsm.Model.Table.Script.bind_assoc, ProverAsm.Model.Table.round_eq, hwire]
    refine congrArg _ (funext fun _ ↦ congrArg Script.sample (funext fun rk ↦ ?_))
    refine rounds_eq_chi hS left _ _ (rk :: acc) (hnext rk) ?_ K (fun r ↦ K' (rk :: r.1, r.2))
      (fun d' st' cs h hc' ↦ hK d' st' (rk :: cs) h (by rw [hc']; simp))
    show d.chi.set left rk = _
    rw [hc, set_replicate]

/-- **The model's table sumcheck makes `tableSumcheckA`'s moves**, to every table's claims at the point the rounds
bind (`tableClaim`), under `table_sumcheck::prove`'s preconditions: six tables, each column `2^τ` words, the
products over the columns, the point covering the tallest table. -/
theorem prove_spec (zeta : List E) (ts : List TableInputData) (hlen : ts.length = 6)
    (hshape : ∀ t ∈ ts, (∀ c ∈ t.cols, c.length = 2 ^ t.tau) ∧
      ∀ p ∈ t.prods, p.1 < t.coeffs.length ∧ p.2.1 < t.coeffs.length)
    (hn : (ts.map (·.tau)).foldl max 0 ≤ zeta.length) :
    ProverAsm.Model.Table.prove (ts.map toInput) zeta =
      (tableSumcheckA zeta ts).bind fun r ↦
        .ret (ts.map fun t ↦ (⟨(tableClaim r.1 t).1, (tableClaim r.1 t).2⟩ : ProverAsm.Model.Table.Claims)) := by
  obtain ⟨hS, hI⟩ := setupOf_ok zeta ts hlen hshape hn
  unfold ProverAsm.Model.Table.prove
  simp only [hI.n, tableSumcheckA, tableRounds, ProverAsm.Model.Table.Script.bind_assoc,
    ProverAsm.Model.Gkr.script_ret_bind]
  refine rounds_eq_chi hS _ _ _ [] (ProverAsm.Model.Table.rel_init hS hI) (List.append_nil _).symm
    (fun d ↦ ProverAsm.Model.Table.claimsOf d.chi d.tables) _ fun d' st' cs h hc ↦ ?_
  rw [claimsOf_eq, ProverAsm.Model.Table.claims_eq hS h, hc, List.append_nil]
  refine congrArg _ (funext fun _ ↦ congrArg Script.ret ?_)
  apply List.ext_getElem (by simp [h.length, hlen])
  intro i h1 h2
  have hi : i < 6 := by simpa [hlen] using h2
  have hT := h.table i hi
  have h1' : i < d'.tables.length := by simpa using h1
  have hd : d'.tables[i] = d'.tables.getD i default := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1']; rfl
  have ht : ts[i]'(by omega) = ts.getD i default := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  simp only [List.getElem_map, hd, ht, ProverAsm.Model.Table.evalsOf, tableClaim, hT.tau, hT.cols]
  simp [setupOf, ProverAsm.Model.Table.Setup.h, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show i < ts.length by omega), List.map_map, Function.comp_def]

end ProverAsm.Contract.Bus

end
