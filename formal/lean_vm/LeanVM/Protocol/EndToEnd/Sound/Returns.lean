/-
  LeanVM.Protocol.EndToEnd.Sound.Returns

  What a verifier program returns: a return invariant on programs of the verifier language, its
  rules, and the bound on the number of column claims the front phases of leanVM's deployed
  verifier program return.
-/

module

public import LeanVM.Protocol.Verifier.Claims
public import LeanVM.Protocol.Verifier.BusEv
import LeanVM.Protocol.Compile.SpecRules.Basic
public import LeanVM.Protocol.Compile.Prog

/-!
# The returns of the leanVM verifier

`RetOK Q p` says that every value `p` returns, along any history, satisfies `Q`. It is a
property of the program alone, with no probability, and it composes through `bind`
(`RetOK.bind`): a sequence returns only what its continuation returns on a value its first part
returns.

The instances bound the column claims the front phases of `verifyExecutionClaims`
(`LeanVM.Protocol.Verifier.Claims`, the claim-list form of `Statement/Verifier/Lib.lean`'s
`verifyExecution`) return:

* `retOK_verifyBusBalance`: the bus phase returns four framework claims (the two memory limbs'
  columns and the two final counters);
* `retOK_busTable`: the bus phase followed by the table sumcheck returns at most `4 + 220 = 224`
  claims, every one of the six tables contributing one claim per column (`tables_width_sum`);
  `retOK_busTable_idx`: its claim on `KECCAK`'s `idx` is the verifier's own, `indexMle` at its
  point (`IdxClaimsOk`);
* `retOK_publicInputPhase`: the public-input phase returns two claims, one per memory limb.
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {α β : Type}

/-! ## The return invariant -/

/-- Every return of `p` satisfies `Q`. -/
def RetOK (Q : α → Prop) (p : VerifierProgram α) : Prop :=
  ∀ (l : List Ev) (a : α), p.after l = some (.ret a) → Q a

/-- A weaker predicate holds of every return. -/
theorem RetOK.mono {Q Q' : α → Prop} {p : VerifierProgram α} (h : RetOK Q p) (hQ : ∀ a, Q a →
    Q' a) :
    RetOK Q' p :=
  fun l a hl ↦ hQ a (h l a hl)

/-- A program that returns at once returns its value. -/
theorem RetOK.ret {Q : α → Prop} {a : α} (h : Q a) : RetOK Q (VerifierProgram.ret a) := by
  intro l b hl
  cases l with
  | nil =>
    simp only [VerifierProgram.after, Option.some.injEq, VerifierProgram.ret.injEq] at hl
    exact hl ▸ h
  | cons e l => cases e <;> simp [VerifierProgram.after] at hl

/-- A rejecting program returns nothing. -/
theorem RetOK.fail {Q : α → Prop} : RetOK Q (VerifierProgram.fail : VerifierProgram α) := by
  intro l b hl
  cases l with
  | nil => simp [VerifierProgram.after] at hl
  | cons e l => cases e <;> simp [VerifierProgram.after] at hl

/-- The trivial predicate holds of every return. -/
theorem RetOK.true (p : VerifierProgram α) : RetOK (fun _ ↦ True) p :=
  fun _ _ _ ↦ trivial

/-- A pure step that may fail returns the option's value. -/
theorem RetOK.liftOption (o : Option α) : RetOK (fun a ↦ o = some a) (Verifier.liftOption o) := by
  cases o with
  | none => exact RetOK.fail
  | some a => exact RetOK.ret rfl

/-- A sequence that returns at once: both parts return. -/
private theorem bind_eq_ret' {p : VerifierProgram α} {f : α → VerifierProgram β} {b : β} (h : p.bind
    f = .ret b) :
    ∃ a, p = .ret a ∧ f a = .ret b := by
  cases p <;> simp_all [VerifierProgram.bind]

/-- A sequence returns what its continuation returns on a return of its first part. -/
theorem RetOK.bind {Q' : α → Prop} {Q : β → Prop} {p : VerifierProgram α} {f : α →
    VerifierProgram β}
    (hp : RetOK Q' p) (hf : ∀ a, Q' a → RetOK Q (f a)) : RetOK Q (p.bind f) := by
  intro l b hl
  rcases VerifierProgram.after_bind_cases f hl with ⟨q, hq, hr⟩ | ⟨a, l₁, l₂, -, h1, -, h2⟩
  · obtain ⟨a, rfl, hfa⟩ := bind_eq_ret' hr.symm
    exact hf a (hp l a hq) [] b (by simp [VerifierProgram.after, hfa])
  · exact hf a (hp l₁ a h1) l₂ b h2

/-- A sequence whose continuation's returns satisfy `Q` whatever the first part returns. -/
theorem RetOK.bind_true {Q : β → Prop} {p : VerifierProgram α} {f : α → VerifierProgram β}
    (hf : ∀ a, RetOK Q (f a)) : RetOK Q (p.bind f) :=
  (RetOK.true p).bind fun a _ ↦ hf a

/-- A list's `mapM` returns, entry by entry, what each call returns. -/
theorem RetOK.mapM {γ : Type} (f : γ → VerifierProgram β) (P : γ → β → Prop)
    (hf : ∀ a, RetOK (P a) (f a)) : ∀ l : List γ, RetOK (fun r ↦ List.Forall₂ P l r) (l.mapM f)
  | [] => by rw [List.mapM_nil]; exact RetOK.ret .nil
  | a :: l => by
    rw [List.mapM_cons]
    simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    exact (hf a).bind fun b hb ↦ (RetOK.mapM f P hf l).bind fun r hr ↦ RetOK.ret (.cons hb hr)

/-- `readN n` returns `n` scalars. -/
theorem RetOK.readN : ∀ n : ℕ, RetOK (fun xs : List E ↦ xs.length = n)
    (VerifierProgram.readScalars n)
  | 0 => RetOK.ret rfl
  | n + 1 => RetOK.bind_true fun _ ↦ (RetOK.readN n).bind fun xs hxs ↦
      RetOK.ret (by simp [hxs])

/-! ## The front phases of the leanVM verifier -/

/-- The bus phase returns four framework claims. -/
theorem retOK_verifyBusBalance (layout : Layout) :
    RetOK (fun bus : BusResult ↦ bus.claims.length ≤ 4 ∧ ∀ c ∈ bus.claims, c.column ∈ Claims.framework)
      (verifyBusBalance layout) := by
  unfold verifyBusBalance
  refine RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦
    RetOK.bind_true fun _ ↦ RetOK.bind_true fun r ↦ ?_
  obtain ⟨countRoot, point, treeValues⟩ := r
  refine RetOK.bind_true fun _ ↦ (RetOK.readN 2).bind fun memory hm ↦ RetOK.bind_true fun _ ↦
    RetOK.bind_true fun _ ↦ RetOK.bind_true fun r ↦ ?_
  obtain ⟨share, bytecodePoint, value⟩ := r
  refine RetOK.ret ⟨?_, fun c hc ↦ ?_⟩
  · simp only [List.length_append, List.length_zipWith, List.length_cons, List.length_nil, hm]
    omega
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
    rcases hc with hc | rfl | rfl
    · have := Claims.zipWith_columns _ _ _ id c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      tauto
    · tauto
    · tauto

/-- The bus phase with its bytecode check returns four framework claims, whatever the check. -/
theorem retOK_verifyBusBalanceEv (ev : List K → List E → E → VerifierProgram Unit) (layout : Layout) :
    RetOK (fun bus : BusResult ↦ bus.claims.length ≤ 4 ∧ ∀ c ∈ bus.claims, c.column ∈ Claims.framework)
      (verifyBusBalanceEv ev layout) :=
  (retOK_verifyBusBalance layout).bind fun _ hb ↦ RetOK.bind_true fun _ ↦ RetOK.ret hb

/-- A table's evaluations: one per column, the one the verifier evaluates (`sent` false) the index's
extension at the point. -/
theorem retOK_readTableEvaluations (table : Table) (point : List E) :
    RetOK (fun evs ↦ List.Forall₂ (fun l v ↦ sent table.opcode l = false → v = indexMle point)
      (List.range table.width) evs) (readTableEvaluations table point) := by
  unfold readTableEvaluations
  refine RetOK.mapM _ _ (fun l ↦ ?_) _
  split
  · rename_i h
    exact (RetOK.true _).mono fun _ _ hs ↦ absurd hs (by simp [h])
  · exact RetOK.ret fun _ ↦ rfl

/-- The tables' row evaluations: one claim per column of each row's table, added to the claims
so far. -/
theorem retOK_tableTerms (constraintPowers formPowers point : List E) :
    ∀ (rows : List (Table × ℕ × List Form × E)) (cursor : ℕ) (final : E)
      (claims : List ColumnClaim),
      RetOK (fun r : E × List ColumnClaim ↦
          r.2.length ≤ claims.length + (rows.map fun r ↦ r.1.width).sum)
        (tableTermsClaims constraintPowers formPowers point rows cursor final claims)
  | [], _, _, _ => RetOK.ret (by simp)
  | (table, h, forms, weight) :: rest, cursor, final, claims => by
    refine ((retOK_readTableEvaluations table _).mono fun _ h ↦ h.length_eq.symm.trans
        List.length_range).bind fun evaluations he ↦
      (retOK_tableTerms constraintPowers formPowers point rest _ _ _).mono fun r hr ↦ ?_
    simp only [List.length_append, List.length_map, List.length_zipIdx, he,
      List.map_cons, List.sum_cons] at hr ⊢
    omega

/-- A sum over the first components of a zip is at most the sum over the first list. -/
theorem sum_map_zip_fst_le {α β : Type} (f : α → ℕ) :
    ∀ (l₁ : List α) (l₂ : List β), ((l₁.zip l₂).map fun r ↦ f r.1).sum ≤ (l₁.map f).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: l₁, _ :: l₂ => by
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
    exact Nat.add_le_add_left (sum_map_zip_fst_le f l₁ l₂) _

/-- The six tables have `220` columns in all (`KECCAK`'s `159` the widest). -/
theorem tables_width_sum : (tables.map Table.width).sum = 220 := by decide +kernel

/-- The table sumcheck returns at most `220` claims, one per column of the six tables. -/
theorem retOK_tableSumcheck (heights : List ℕ) (busForms : List (List Form))
    (constraintPowers formPowers equalityPoint : List E) (target : E) :
    RetOK (fun claims : List ColumnClaim ↦ claims.length ≤ 220)
      (tableSumcheckClaims heights busForms constraintPowers formPowers equalityPoint target) := by
  unfold tableSumcheckClaims
  refine RetOK.bind_true fun r ↦ ?_
  obtain ⟨challenges, claim⟩ := r
  refine (retOK_tableTerms _ _ _ _ 0 0 []).bind fun r hr ↦ ?_
  obtain ⟨final, claims⟩ := r
  refine RetOK.bind_true fun _ ↦ RetOK.ret ?_
  have hs := sum_map_zip_fst_le Table.width tables (List.zip heights (List.zip busForms
    (tableWeights heights equalityPoint challenges.reverse)))
  rw [tables_width_sum] at hs
  simp only [List.length_nil, Nat.zero_add] at hr
  omega

/-- The table phase returns the bus's claims and at most `220` more. -/
theorem retOK_tablePhase (layout : Layout) (bus : BusResult) :
    RetOK (fun claims : List ColumnClaim ↦ claims.length ≤ bus.claims.length + 220)
      (tablePhaseClaims layout bus) := by
  unfold tablePhaseClaims
  refine RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦
    (retOK_tableSumcheck _ _ _ _ _ _).bind fun claims hc ↦ RetOK.ret ?_
  simp only [List.length_append]
  omega

/-- The bus phase and the table sumcheck return at most `4 + 220 = 224` claims. -/
theorem retOK_busTable (ev : List K → List E → E → VerifierProgram Unit) (layout : Layout) :
    RetOK (fun claims : List ColumnClaim ↦ claims.length ≤ 224)
      ((verifyBusBalanceEv ev layout).bind (tablePhaseClaims layout)) :=
  (retOK_verifyBusBalanceEv ev layout).bind fun bus hb ↦
    (retOK_tablePhase layout bus).mono fun _ h ↦ by omega

/-! ### The index claim -/

/-- The global column of `KECCAK`'s `idx`. -/
abbrev idxColumn : ℕ := globalColumnBases.getD opKeccak 0 + keccakIdx

/-- The claims on `KECCAK`'s `idx` hold the index's extension at their point. -/
def IdxClaimsOk (claims : List ColumnClaim) : Prop :=
  ∀ c ∈ claims, c.column = idxColumn → c.value = indexMle c.point

theorem IdxClaimsOk.append {a b : List ColumnClaim} (ha : IdxClaimsOk a) (hb : IdxClaimsOk b) :
    IdxClaimsOk (a ++ b) := fun c hc ↦ by
  rcases List.mem_append.mp hc with hc | hc
  · exact ha c hc
  · exact hb c hc

/-- Only `KECCAK`'s column `idx` is global column `idxColumn`, and the prover sends every other. -/
theorem idxColumn_iff : ∀ t ∈ tables, ∀ j < t.width,
    globalColumnBases.getD t.opcode 0 + j = idxColumn → sent t.opcode j = false := by
  decide +kernel

theorem framework_ne_idx : ∀ x ∈ Claims.framework, x ≠ idxColumn := by decide +kernel

theorem retOK_tableTerms_idx (constraintPowers formPowers point : List E) :
    ∀ (rows : List (Table × ℕ × List Form × E)) (cursor : ℕ) (final : E)
      (claims : List ColumnClaim), (∀ r ∈ rows, r.1 ∈ tables) → IdxClaimsOk claims →
      RetOK (fun r : E × List ColumnClaim ↦ IdxClaimsOk r.2)
        (tableTermsClaims constraintPowers formPowers point rows cursor final claims)
  | [], _, _, _, _, hc => RetOK.ret hc
  | (table, h, forms, weight) :: rest, cursor, final, claims, hr, hc => by
    refine (retOK_readTableEvaluations table _).bind fun evs he ↦
      retOK_tableTerms_idx constraintPowers formPowers point rest _ _ _
        (fun r hr' ↦ hr r (List.mem_cons_of_mem _ hr')) (hc.append fun c hc' hcol ↦ ?_)
    obtain ⟨⟨v, col⟩, hm, rfl⟩ := List.mem_map.mp hc'
    have hcl := List.snd_lt_of_mem_zipIdx hm
    rw [List.mem_zipIdx_iff_getElem?] at hm
    have hlen := he.length_eq
    simp only [List.length_range] at hlen
    have hsent := idxColumn_iff table (hr _ List.mem_cons_self) col (by omega) hcol
    have hv : evs[col]? = some v := by simpa using hm
    obtain ⟨hcol', hget⟩ := List.getElem?_eq_some_iff.mp hv
    have := List.forall₂_iff_get.mp he
    have key := this.2 col (by simp; omega) hcol'
    simp only [List.get_eq_getElem, List.getElem_range] at key
    rw [← hget]
    exact key hsent

/-- The table sumcheck's claim on `idx` is the verifier's own. -/
theorem retOK_tableSumcheck_idx (heights : List ℕ) (busForms : List (List Form))
    (constraintPowers formPowers equalityPoint : List E) (target : E) :
    RetOK IdxClaimsOk
      (tableSumcheckClaims heights busForms constraintPowers formPowers equalityPoint target) := by
  unfold tableSumcheckClaims
  refine RetOK.bind_true fun r ↦ ?_
  refine (retOK_tableTerms_idx _ _ _ _ 0 0 [] (fun r hr ↦ (List.of_mem_zip hr).1)
    (fun _ h ↦ by simp at h)).bind fun r hr ↦ RetOK.bind_true fun _ ↦ RetOK.ret hr

/-- **The bus phase and the table sumcheck's claim on `idx` is the verifier's own.** -/
theorem retOK_busTable_idx (ev : List K → List E → E → VerifierProgram Unit) (layout : Layout) :
    RetOK IdxClaimsOk ((verifyBusBalanceEv ev layout).bind (tablePhaseClaims layout)) :=
  (retOK_verifyBusBalanceEv ev layout).bind fun bus hb ↦ by
    unfold tablePhaseClaims
    refine RetOK.bind_true fun _ ↦ RetOK.bind_true fun _ ↦
      (retOK_tableSumcheck_idx _ _ _ _ _ _).bind fun cl hcl ↦ RetOK.ret ?_
    refine IdxClaimsOk.append (fun c hc hcol ↦ absurd hcol (framework_ne_idx _ (hb.2 c hc))) hcl

/-- The public-input phase returns two claims. -/
theorem retOK_publicInputPhase (layout : Layout) (publicInput : Digest256) :
    RetOK (fun claims : List ColumnClaim ↦ claims.length ≤ 2)
      (publicInputPhase layout publicInput) := by
  rw [publicInputPhase_eq]
  refine RetOK.bind_true fun _ ↦ (RetOK.liftOption _).mono fun cl h ↦ ?_
  rw [publicClaimsOf_spec h]
  simp only [publicClaims, List.length_zipWith, List.length_cons, List.length_nil]
  omega

/-- The public-input phase claims nothing on `idx`. -/
theorem retOK_publicInputPhase_idx (layout : Layout) (publicInput : Digest256) :
    RetOK IdxClaimsOk (publicInputPhase layout publicInput) := by
  rw [publicInputPhase_eq]
  refine RetOK.bind_true fun _ ↦ (RetOK.liftOption _).mono fun cl h c hc hcol ↦ ?_
  rw [publicClaimsOf_spec h] at hc
  have hm := Claims.zipWith_columns _ _ _ id c hc
  exact absurd hcol (framework_ne_idx _ (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h | h <;> simp [h]))

end
end LeanVM.Protocol.EndToEnd.Sound
