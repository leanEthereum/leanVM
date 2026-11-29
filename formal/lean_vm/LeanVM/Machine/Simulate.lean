module

public import LeanVM.Machine.Translate
public import LeanVM.Cost.Spec

/-!
# The translation simulates the compiler's machine

**`simulate`**: a run of a supported program `P` of the compiler's machine, on values without
closures, is a run of `translate P` on the translated values, of the translated value, at most `8`
times the price. Each step of `P` is a step of `translate P` but for `bitwiseOr`, `equal` and
`modulo` (a call of a helper, at most `7` times the operation's price, `modulo`'s the most) and a
closure's application (a call of a dispatcher, then of the function).
-/

namespace LeanVM.Machine

open LeanVM.Cost (MachineValue PrimitiveOperation MachineProgram)

@[expose] public section

/-! ## Lists -/

theorem trValues_eq (keys : List (ℕ × ℕ)) : ∀ vs, trValues keys vs = vs.map (trValue keys)
  | [] => rfl
  | v :: vs => by simp [trValues, trValues_eq keys vs]

theorem trTerms_eq (L : Layout) : ∀ ts, trTerms L ts = ts.map (trTerm L)
  | [] => rfl
  | t :: ts => by simp [trTerms, trTerms_eq L ts]

@[simp] theorem trValue_nat (keys : List (ℕ × ℕ)) (n : ℕ) : trValue keys (.nat n) = .nat n := by
  simp [trValue]

@[simp] theorem trValue_constructor (keys : List (ℕ × ℕ)) (k : ℕ) (fs : List MachineValue) :
    trValue keys (.constructor k fs) = .block k (fs.map (trValue keys)).toArray := by
  simp [trValue, trValues_eq]

@[simp] theorem trValue_array (keys : List (ℕ × ℕ)) (xs : Array MachineValue) :
    trValue keys (.array xs) = .block 0 (xs.map (trValue keys)) := by
  simp only [trValue, trValues_eq, Value.block.injEq, true_and]
  apply Array.ext' ; simp

@[simp] theorem trValue_closure (keys : List (ℕ × ℕ)) (f : ℕ) (us : List MachineValue) :
    trValue keys (.closure f us) =
      .block (keys.idxOf (f, us.length)) (us.map (trValue keys)).toArray := by
  simp [trValue, trValues_eq]

theorem trValue_ofBool (keys : List (ℕ × ℕ)) (b : Bool) :
    trValue keys (MachineValue.ofBool b) = Value.ofBool b := by
  cases b <;> simp [MachineValue.ofBool, Value.ofBool]

theorem trValue_ofList (keys : List (ℕ × ℕ)) :
    ∀ l : List MachineValue,
      trValue keys (MachineValue.ofList l) = Value.ofList (l.map (trValue keys))
  | [] => by simp [MachineValue.ofList, Value.ofList]
  | x :: xs => by simp [MachineValue.ofList, Value.ofList, trValue_ofList keys xs]

theorem toList?_trValue (keys : List (ℕ × ℕ)) :
    ∀ (l : MachineValue) (xs : List MachineValue), MachineValue.toList? l = some xs →
      Value.toList? (trValue keys l) = some (xs.map (trValue keys))
  | .constructor 0 [], xs, h => by
    simp only [MachineValue.toList?, Option.some.injEq] at h
    subst h
    simp [Value.toList?]
  | .constructor 1 [x, l], xs, h => by
    simp only [MachineValue.toList?, Option.map_eq_some_iff] at h
    obtain ⟨ys, hy, rfl⟩ := h
    have := toList?_trValue keys l ys hy
    simp [Value.toList?, this]
  | .nat _, _, h | .array _, _, h | .closure _ _, _, h => by simp [MachineValue.toList?] at h
  | .constructor 0 (_ :: _), _, h => by simp [MachineValue.toList?] at h
  | .constructor 1 [], _, h | .constructor 1 [_], _, h => by simp [MachineValue.toList?] at h
  | .constructor 1 (_ :: _ :: _ :: _), _, h => by simp [MachineValue.toList?] at h
  | .constructor (_ + 2) _, _, h => by simp [MachineValue.toList?] at h

/-! ## Every closure's key is in the table -/

mutual

/-- Every closure inside the value has its key in `keys`. -/
def Keyed (keys : List (ℕ × ℕ)) : MachineValue → Prop
  | .nat _ => True
  | .constructor _ fs => KeyedList keys fs
  | .array xs => KeyedList keys xs.toList
  | .closure f us => (f, us.length) ∈ keys ∧ KeyedList keys us

/-- Every closure inside the values has its key in `keys`. -/
def KeyedList (keys : List (ℕ × ℕ)) : List MachineValue → Prop
  | [] => True
  | v :: vs => Keyed keys v ∧ KeyedList keys vs

end

theorem keyedList_iff (keys : List (ℕ × ℕ)) :
    ∀ l : List MachineValue, KeyedList keys l ↔ ∀ x ∈ l, Keyed keys x
  | [] => by simp [KeyedList]
  | x :: xs => by simp [KeyedList, keyedList_iff keys xs]

theorem keyedList_append {keys : List (ℕ × ℕ)} {l l' : List MachineValue} :
    KeyedList keys (l ++ l') ↔ KeyedList keys l ∧ KeyedList keys l' := by
  simp [keyedList_iff, or_imp, forall_and]

mutual

theorem keyed_of_closureFree (keys : List (ℕ × ℕ)) :
    ∀ v : MachineValue, closureFree v = true → Keyed keys v
  | .nat _, _ => trivial
  | .constructor _ fs, h => keyedList_of_closureFree keys fs (by simpa [closureFree] using h)
  | .array xs, h => keyedList_of_closureFree keys xs.toList (by simpa [closureFree] using h)
  | .closure _ _, h => by simp [closureFree] at h

theorem keyedList_of_closureFree (keys : List (ℕ × ℕ)) :
    ∀ l : List MachineValue, closureFreeList l = true → KeyedList keys l
  | [], _ => trivial
  | v :: vs, h => by
    simp only [closureFreeList, Bool.and_eq_true] at h
    exact ⟨keyed_of_closureFree keys v h.1, keyedList_of_closureFree keys vs h.2⟩

end

theorem keyed_ofList (keys : List (ℕ × ℕ)) :
    ∀ l : List MachineValue, KeyedList keys l → Keyed keys (MachineValue.ofList l)
  | [], _ => by simp [MachineValue.ofList, Keyed, KeyedList]
  | x :: xs, h => by
    simp only [KeyedList] at h
    simp [MachineValue.ofList, Keyed, KeyedList, h.1, keyed_ofList keys xs h.2]

theorem keyedList_of_toList? (keys : List (ℕ × ℕ)) :
    ∀ (l : MachineValue) (xs : List MachineValue), MachineValue.toList? l = some xs →
      Keyed keys l → KeyedList keys xs
  | .constructor 0 [], xs, h, _ => by
    simp only [MachineValue.toList?, Option.some.injEq] at h
    subst h; trivial
  | .constructor 1 [x, l], xs, h, hk => by
    simp only [MachineValue.toList?, Option.map_eq_some_iff] at h
    obtain ⟨ys, hy, rfl⟩ := h
    simp only [Keyed, KeyedList] at hk
    exact ⟨hk.1, keyedList_of_toList? keys l ys hy hk.2.1⟩
  | .nat _, _, h, _ | .array _, _, h, _ | .closure _ _, _, h, _ => by
    simp [MachineValue.toList?] at h
  | .constructor 0 (_ :: _), _, h, _ => by simp [MachineValue.toList?] at h
  | .constructor 1 [], _, h, _ | .constructor 1 [_], _, h, _ => by simp [MachineValue.toList?] at h
  | .constructor 1 (_ :: _ :: _ :: _), _, h, _ => by simp [MachineValue.toList?] at h
  | .constructor (_ + 2) _, _, h, _ => by simp [MachineValue.toList?] at h

/-! ## Limbs -/

theorem limbCount_and_le (a b : ℕ) : limbCount (a &&& b) ≤ limbCount a :=
  Cost.limbs_mono Nat.and_le_left

theorem xor_xor_and (a b : ℕ) : (a ^^^ b) ^^^ (a &&& b) = a ||| b := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or]
  cases a.testBit i <;> cases b.testBit i <;> rfl

theorem xor_lt_one_iff (a b : ℕ) : a ^^^ b < 1 ↔ a = b := by
  rw [Nat.lt_one_iff]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have := congrArg (Nat.testBit · i) h
    simp only [Nat.testBit_xor, Nat.zero_testBit] at this
    revert this
    cases a.testBit i <;> cases b.testBit i <;> simp
  · rintro rfl; simp

/-! ## Operations -/

attribute [local simp] Cost.one_le_limbs

/-- An operation's price is at least `1`. -/
theorem apply_price_pos {o : PrimitiveOperation} {vs : List MachineValue} {v : MachineValue} {d : ℕ}
    (h : o.apply vs = some (v, d)) : 1 ≤ d := by
  unfold PrimitiveOperation.apply at h
  split at h <;>
    simp only [Cost.linearlyPricedResult, Cost.quadraticallyPricedResult, Option.some.injEq,
      Prod.mk.injEq, Option.map_eq_some_iff, reduceCtorEq] at h
  all_goals first
    | (obtain ⟨-, rfl⟩ := h; simp [le_max_iff])
    | (obtain ⟨-, -, ⟨-, rfl⟩⟩ := h; omega)

theorem keyed_array_iff {keys : List (ℕ × ℕ)} {xs : Array MachineValue} :
    Keyed keys (.array xs) ↔ ∀ x ∈ xs.toList, Keyed keys x := by
  simp only [Keyed, keyedList_iff]

theorem keyed_getD {keys : List (ℕ × ℕ)} {xs : Array MachineValue} {i : ℕ} {d : MachineValue}
    (h : Keyed keys (.array xs)) (hd : Keyed keys d) : Keyed keys (xs.getD i d) := by
  rw [keyed_array_iff] at h
  rw [Array.getD_eq_getD_getElem?]
  rcases hx : xs[i]? with _ | x
  · exact hd
  · exact h x (Array.mem_toList_iff.2 (Array.mem_of_getElem? hx))

theorem keyed_set {keys : List (ℕ × ℕ)} {xs : Array MachineValue} {i : ℕ} {w : MachineValue}
    (h : Keyed keys (.array xs)) (hw : Keyed keys w) :
    Keyed keys (.array (xs.setIfInBounds i w)) := by
  rw [keyed_array_iff] at h ⊢
  intro x hx
  rw [Array.toList_setIfInBounds] at hx
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  exacts [h x hx, hw]

theorem keyed_push {keys : List (ℕ × ℕ)} {xs : Array MachineValue} {w : MachineValue}
    (h : Keyed keys (.array xs)) (hw : Keyed keys w) : Keyed keys (.array (xs.push w)) := by
  rw [keyed_array_iff] at h ⊢
  intro x hx
  rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  exacts [h x hx, hw]

theorem keyed_toArray {keys : List (ℕ × ℕ)} {l : List MachineValue} (h : KeyedList keys l) :
    Keyed keys (.array l.toArray) := by
  rw [keyed_array_iff]
  simpa [keyedList_iff] using h

theorem keyed_append {keys : List (ℕ × ℕ)} {xs ys : Array MachineValue}
    (h : Keyed keys (.array xs)) (h' : Keyed keys (.array ys)) :
    Keyed keys (.array (xs ++ ys)) := by
  rw [keyed_array_iff] at h h' ⊢
  intro x hx
  rw [Array.toList_append, List.mem_append] at hx
  rcases hx with hx | hx
  exacts [h x hx, h' x hx]

theorem keyed_extract {keys : List (ℕ × ℕ)} {xs : Array MachineValue} {i j : ℕ}
    (h : Keyed keys (.array xs)) : Keyed keys (.array (xs.extract i j)) := by
  rw [keyed_array_iff] at h ⊢
  intro x hx
  rw [Array.toList_extract, List.extract_eq_take_drop] at hx
  exact h x (List.mem_of_mem_drop (List.mem_of_mem_take hx))

theorem keyed_replicate {keys : List (ℕ × ℕ)} {n : ℕ} {w : MachineValue} (hw : Keyed keys w) :
    Keyed keys (.array (Array.replicate n w)) := by
  rw [keyed_array_iff]
  intro x hx
  rw [Array.toList_replicate, List.mem_replicate] at hx
  rw [hx.2]; exact hw

/-- An operation's value keeps every closure's key in the table. -/
theorem apply_keyed {keys : List (ℕ × ℕ)} {o : PrimitiveOperation} {vs : List MachineValue}
    {v : MachineValue} {d : ℕ} (h : o.apply vs = some (v, d)) (hk : KeyedList keys vs) :
    Keyed keys v := by
  rw [keyedList_iff] at hk
  unfold PrimitiveOperation.apply at h
  split at h <;>
    simp only [Cost.linearlyPricedResult, Cost.quadraticallyPricedResult, Option.some.injEq,
      Prod.mk.injEq, Option.map_eq_some_iff, reduceCtorEq] at h
  all_goals first
    | (obtain ⟨rfl, -⟩ := h; trivial)
    | (obtain ⟨rfl, -⟩ := h; exact keyed_getD (hk _ (by simp)) (hk _ (by simp)))
    | (obtain ⟨rfl, -⟩ := h; exact keyed_set (hk _ (by simp)) (hk _ (by simp)))
    | (obtain ⟨rfl, -⟩ := h; exact keyed_push (hk _ (by simp)) (hk _ (by simp)))
    | (obtain ⟨rfl, -⟩ := h; exact keyed_append (hk _ (by simp)) (hk _ (by simp)))
    | (obtain ⟨rfl, -⟩ := h; exact keyed_extract (hk _ (by simp)))
    | (obtain ⟨rfl, -⟩ := h; exact keyed_replicate (hk _ (by simp)))
    | (obtain ⟨a, ha, rfl, -⟩ := h
       exact keyed_toArray (keyedList_of_toList? keys _ _ ha (hk _ (by simp))))
    | (obtain ⟨rfl, -⟩ := h
       exact keyed_ofList keys _ ((keyedList_iff keys _).2 (keyed_array_iff.1 (hk _ (by simp)))))

/-- The operation of the statement's machine an operation of the compiler's is, if it is one. -/
def directOp : PrimitiveOperation → Option Op
  | .bitwiseAnd => some .and
  | .bitwiseXor => some .xor
  | .shiftLeft => some .shiftLeft
  | .shiftRight => some .shiftRight
  | .add => some .add
  | .truncatedSubtract => some .sub
  | .lessThan => some .lessThan
  | .multiply => some .mul
  | .divide => some .div
  | .carrylessMultiply => some .carrylessMultiply
  | .arraySize => some .size
  | .arrayGet => some .get
  | .arraySet => some .set
  | .arrayOfList => some .ofList
  | .arrayToList => some .toList
  | .arrayAppend => some .append
  | .arrayReplicate => some .replicate
  | _ => none

theorem trPrim_direct {L : Layout} {o : PrimitiveOperation} {o' : Op} (ho : directOp o = some o')
    (ts : List Term) : trPrim L o ts = .op o' ts := by
  cases o <;> simp [directOp] at ho <;> subst ho <;> rfl

/-- **A direct operation**: its value on the translated arguments is the translated value, at the
same price. -/
theorem apply_direct (keys : List (ℕ × ℕ)) {o : PrimitiveOperation} {o' : Op}
    (ho : directOp o = some o') {vs : List MachineValue} {v : MachineValue} {d : ℕ}
    (h : o.apply vs = some (v, d)) :
    o'.apply (vs.map (trValue keys)) = some (trValue keys v, d) := by
  unfold PrimitiveOperation.apply at h
  split at h
  all_goals try simp only [reduceCtorEq] at h
  all_goals try (simp only [directOp, reduceCtorEq] at ho; done)
  all_goals simp only [directOp, Option.some.injEq] at ho
  all_goals subst ho
  all_goals simp only [Cost.linearlyPricedResult, Cost.quadraticallyPricedResult, Option.some.injEq,
      Prod.mk.injEq, Option.map_eq_some_iff] at h
  all_goals first
    | (obtain ⟨rfl, rfl⟩ := h
       simp [Op.apply, linearlyPricedResult, quadraticallyPricedResult,
         trValue_ofBool, trValue_ofList, Array.toList_map])
    | (obtain ⟨a, ha, rfl, rfl⟩ := h
       simp [Op.apply, toList?_trValue keys _ _ ha])

/-! ## The helpers -/

theorem runs_op2 {Q : Program} {env : List Value} {o : Op} {t u : Term} {x y v : Value}
    {c₁ c₂ d : ℕ} (ht : Runs Q env t x c₁) (hu : Runs Q env u y c₂)
    (ho : o.apply [x, y] = some (v, d)) : Runs Q env (.op o [t, u]) v (c₁ + c₂ + d) := by
  have := Runs.op (RunsList.cons ht (RunsList.cons hu RunsList.nil)) ho
  simpa using this

/-- **`orBody`**: `a ||| b`, at most `7` times `bitwiseOr`'s price. -/
theorem orBody_runs (Q : Program) (a b : ℕ) :
    ∃ H, Runs Q [.nat a, .nat b] orBody (.nat (a ||| b)) H ∧
      H ≤ 7 * max (limbCount (a ||| b)) (max (limbCount a) (limbCount b)) := by
  have v0 : Runs Q [.nat a, .nat b] (.var 0) (.nat a) 1 := Runs.var rfl
  have v1 : Runs Q [.nat a, .nat b] (.var 1) (.nat b) 1 := Runs.var rfl
  have hx := runs_op2 v0 v1 (o := .xor) rfl
  have hy := runs_op2 v0 v1 (o := .and) rfl
  have hz := runs_op2 hx hy (o := .xor) rfl
  rw [xor_xor_and] at hz
  refine ⟨_, hz, ?_⟩
  have e1 := Cost.limbs_xor_le a b
  have e2 := limbCount_and_le a b
  have e3 := Cost.one_le_limbs a
  omega

/-- **`eqBody`**: `a = b`, at most `5` times `equal`'s price. -/
theorem eqBody_runs (Q : Program) (a b : ℕ) :
    ∃ H, Runs Q [.nat a, .nat b] eqBody (Value.ofBool (decide (a = b))) H ∧
      H ≤ 5 * max (limbCount a) (limbCount b) := by
  have v0 : Runs Q [.nat a, .nat b] (.var 0) (.nat a) 1 := Runs.var rfl
  have v1 : Runs Q [.nat a, .nat b] (.var 1) (.nat b) 1 := Runs.var rfl
  have hx := runs_op2 v0 v1 (o := .xor) rfl
  have hz := runs_op2 hx (Runs.lit (.nat 1)) (o := .lessThan) rfl
  have e : decide (a ^^^ b < 1) = decide (a = b) := by
    simp only [decide_eq_decide]; exact xor_lt_one_iff a b
  rw [e] at hz
  refine ⟨_, hz, ?_⟩
  have e1 := Cost.limbs_xor_le a b
  have e3 := Cost.one_le_limbs a
  have e4 : limbCount 1 = 1 := rfl
  omega

/-- **`modBody`**: `a % b`, at most `7` times `modulo`'s price. -/
theorem modBody_runs (Q : Program) (a b : ℕ) :
    ∃ H, Runs Q [.nat a, .nat b] modBody (.nat (a % b)) H ∧
      H ≤ 7 * max (limbCount (a % b)) (limbCount a * limbCount b) := by
  have v0 : Runs Q [.nat a, .nat b] (.var 0) (.nat a) 1 := Runs.var rfl
  have v1 : Runs Q [.nat a, .nat b] (.var 1) (.nat b) 1 := Runs.var rfl
  have hq := runs_op2 v0 v1 (o := .div) rfl
  have hp := runs_op2 v1 hq (o := .mul) rfl
  have hr := runs_op2 v0 hp (o := .sub) rfl
  rw [← Nat.mod_eq_sub_mul_div] at hr
  refine ⟨_, hr, ?_⟩
  have e1 : limbCount (a / b) ≤ limbCount a := Cost.limbs_mono (Nat.div_le_self a b)
  have e2 : limbCount (b * (a / b)) ≤ limbCount a := Cost.limbs_mono (Nat.mul_div_le a b)
  have e3 := Cost.one_le_limbs a
  have e4 := Cost.one_le_limbs b
  have e5 : limbCount a ≤ limbCount a * limbCount b := Nat.le_mul_of_pos_right _ e4
  have e6 : limbCount b * limbCount (a / b) ≤ limbCount a * limbCount b := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ e1
  generalize limbCount a * limbCount b = P at *
  generalize limbCount b * limbCount (a / b) = P' at *
  omega

/-! ## The translated program -/

section Program

variable (P : MachineProgram)

theorem translate_body {f : ℕ} {b : Cost.Term} (h : P[f]? = some b) :
    (translate P)[f]? = some (trTerm (Layout.ofProgram P) b) := by
  have hf : f < Array.size P := by
    rcases Array.getElem?_eq_some_iff.1 h with ⟨hf, -⟩; exact hf
  unfold translate
  simp only
  rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left (by simpa using hf),
    Array.getElem?_map, h]
  rfl

theorem translate_helper (i : ℕ) (hi : i < 3) :
    (translate P)[Array.size P + i]? = (#[orBody, eqBody, modBody] : Array Term)[i]? := by
  unfold translate
  simp only
  rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_right (by simp)]
  simp

theorem translate_or : (translate P)[(Layout.ofProgram P).base]? = some orBody := by
  have := translate_helper P 0 (by norm_num)
  simpa [Layout.ofProgram] using this

theorem translate_eq : (translate P)[(Layout.ofProgram P).base + 1]? = some eqBody := by
  have := translate_helper P 1 (by norm_num)
  simpa [Layout.ofProgram] using this

theorem translate_mod : (translate P)[(Layout.ofProgram P).base + 2]? = some modBody := by
  have := translate_helper P 2 (by norm_num)
  simpa [Layout.ofProgram] using this

theorem translate_apply {n : ℕ} (hn : n ∈ (Layout.ofProgram P).arities) :
    (translate P)[(Layout.ofProgram P).applyFn n]? =
      some (applyBody (Layout.ofProgram P).keys n) := by
  have hi : (Layout.ofProgram P).arities.idxOf n < (Layout.ofProgram P).arities.length :=
    List.idxOf_lt_length_of_mem hn
  have e : translate P = (P.map (trTerm (Layout.ofProgram P)) ++ #[orBody, eqBody, modBody]) ++
      ((Layout.ofProgram P).arities.map (applyBody (Layout.ofProgram P).keys)).toArray := rfl
  have hs : (P.map (trTerm (Layout.ofProgram P)) ++ #[orBody, eqBody, modBody]).size =
      (Layout.ofProgram P).base + 3 := by simp [Layout.ofProgram]
  rw [e, Layout.applyFn, Array.getElem?_append_right (by omega), hs,
    show (Layout.ofProgram P).base + 3 + (Layout.ofProgram P).arities.idxOf n -
      ((Layout.ofProgram P).base + 3) = (Layout.ofProgram P).arities.idxOf n by omega,
    List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem_idxOf hi]
  rfl

end Program

/-! ## What the translation covers, term by term -/

/-- A term `translate` covers in the layout `L`: supported, its closures' keys and its
applications' arities in `L`. -/
def Good (L : Layout) (t : Cost.Term) : Prop :=
  supported t = true ∧ closureKeys t ⊆ L.keys ∧ applyArities t ⊆ L.arities

/-- Terms `translate` covers in the layout `L`. -/
def GoodList (L : Layout) (ts : List Cost.Term) : Prop :=
  supportedList ts = true ∧ closureKeysList ts ⊆ L.keys ∧ applyAritiesList ts ⊆ L.arities

theorem goodList_cons {L : Layout} {t : Cost.Term} {ts : List Cost.Term} :
    GoodList L (t :: ts) ↔ Good L t ∧ GoodList L ts := by
  simp only [GoodList, Good, supportedList, closureKeysList, applyAritiesList, Bool.and_eq_true,
    List.append_subset]
  exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ ↦ ⟨⟨h1, h3, h5⟩, h2, h4, h6⟩,
    fun ⟨⟨h1, h3, h5⟩, h2, h4, h6⟩ ↦ ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩⟩

theorem good_of_mem {L : Layout} : ∀ {ts : List Cost.Term} {t : Cost.Term}, GoodList L ts →
    t ∈ ts → Good L t
  | _ :: _, _, h, .head _ => (goodList_cons.1 h).1
  | _ :: _, _, h, .tail _ hm => good_of_mem (goodList_cons.1 h).2 hm

/-- A body of a supported program is covered in its layout. -/
theorem good_body {P : MachineProgram} (hP : Supported P) {f : ℕ} {b : Cost.Term}
    (h : P[f]? = some b) : Good (Layout.ofProgram P) b := by
  have hb : b ∈ P.toList := Array.mem_toList_iff.2 (Array.mem_of_getElem? h)
  refine ⟨List.all_eq_true.1 hP b hb, ?_, ?_⟩ <;> intro k hk <;>
    simpa only [Layout.ofProgram, List.mem_dedup, List.mem_flatMap] using ⟨b, hb, hk⟩

/-! ## Variables -/

theorem runsList_vars (Q : Program) (post : List Value) :
    ∀ (l pre : List Value), RunsList Q (pre ++ (l ++ post))
      ((List.range l.length).map fun i ↦ .var (pre.length + i)) l l.length
  | [], pre => by simpa using (RunsList.nil (P := Q) (env := pre ++ post))
  | x :: xs, pre => by
    have hx : Runs Q (pre ++ (x :: xs ++ post)) (.var pre.length) x 1 := Runs.var (by simp)
    have ih := runsList_vars Q post xs (pre ++ [x])
    have e1 : pre ++ [x] ++ (xs ++ post) = pre ++ (x :: xs ++ post) := by simp
    have e2 : ((List.range xs.length).map fun i ↦ Term.var ((pre ++ [x]).length + i)) =
        (List.range xs.length).map fun i ↦ Term.var (pre.length + (i + 1)) := by
      apply List.map_congr_left; intro i _; simp only [List.length_append, List.length_singleton]
      congr 1; omega
    rw [e1, e2] at ih
    have h := RunsList.cons hx ih
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    have e3 : ((fun i ↦ Term.var (pre.length + i)) ∘ Nat.succ) =
        fun i ↦ Term.var (pre.length + (i + 1)) := rfl
    rw [e3]
    simpa [Nat.add_comm 1] using h

theorem RunsList.append {Q : Program} {env : List Value} :
    ∀ {ts ts' : List Term} {vs vs' : List Value} {c c' : ℕ}, RunsList Q env ts vs c →
      RunsList Q env ts' vs' c' → RunsList Q env (ts ++ ts') (vs ++ vs') (c + c')
  | [], _, vs, _, c, _, h, h' => by
    obtain ⟨n, h⟩ := h
    simp only [evaluateList, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simpa using h'
  | t :: ts, ts', vs, vs', c, c', h, h' => by
    obtain ⟨n, h⟩ := h
    simp only [evaluateList, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
      Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨v, c₁, hv, vs₁, c₂, hl, rfl, rfl⟩ := h
    have := RunsList.cons (P := Q) ⟨n, hv⟩ (RunsList.append ⟨n, hl⟩ h')
    simpa [Nat.add_assoc] using this

theorem RunsList.cons_inv {Q : Program} {env : List Value} {t : Term} {ts : List Term}
    {v : Value} {vs : List Value} {c : ℕ} (h : RunsList Q env (t :: ts) (v :: vs) c) :
    ∃ c₁ c₂, c = c₁ + c₂ ∧ Runs Q env t v c₁ ∧ RunsList Q env ts vs c₂ := by
  obtain ⟨n, h⟩ := h
  simp only [evaluateList, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨v', c₁, hv, vs', c₂, hl, ⟨rfl, rfl⟩, rfl⟩ := h
  exact ⟨c₁, c₂, rfl, ⟨n, hv⟩, ⟨n, hl⟩⟩

/-! ## The operations the translation calls helpers for -/

theorem apply_or_inv {vs : List MachineValue} {w : MachineValue} {d : ℕ}
    (h : PrimitiveOperation.apply .bitwiseOr vs = some (w, d)) :
    ∃ a b, vs = [.nat a, .nat b] ∧ w = .nat (a ||| b) ∧
      d = max (limbCount (a ||| b)) (max (limbCount a) (limbCount b)) := by
  rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩ <;> try (simp [PrimitiveOperation.apply] at h; done)
  cases x <;> cases y <;> simp [PrimitiveOperation.apply, Cost.linearlyPricedResult] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨_, _, rfl, rfl, rfl⟩

theorem apply_eq_inv {vs : List MachineValue} {w : MachineValue} {d : ℕ}
    (h : PrimitiveOperation.apply .equal vs = some (w, d)) :
    ∃ a b, vs = [.nat a, .nat b] ∧ w = MachineValue.ofBool (decide (a = b)) ∧
      d = max (limbCount a) (limbCount b) := by
  rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩ <;> try (simp [PrimitiveOperation.apply] at h; done)
  cases x <;> cases y <;> simp [PrimitiveOperation.apply] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨_, _, rfl, rfl, rfl⟩

theorem apply_mod_inv {vs : List MachineValue} {w : MachineValue} {d : ℕ}
    (h : PrimitiveOperation.apply .modulo vs = some (w, d)) :
    ∃ a b, vs = [.nat a, .nat b] ∧ w = .nat (a % b) ∧
      d = max (limbCount (a % b)) (limbCount a * limbCount b) := by
  rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩ <;> try (simp [PrimitiveOperation.apply] at h; done)
  cases x <;> cases y <;> simp [PrimitiveOperation.apply, Cost.quadraticallyPricedResult] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨_, _, rfl, rfl, rfl⟩

theorem apply_push_inv {vs : List MachineValue} {w : MachineValue} {d : ℕ}
    (h : PrimitiveOperation.apply .arrayPush vs = some (w, d)) :
    ∃ xs u, vs = [.array xs, u] ∧ w = .array (xs.push u) ∧ d = xs.size + 2 := by
  rcases vs with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩ <;> try (simp [PrimitiveOperation.apply] at h; done)
  cases x <;> simp [PrimitiveOperation.apply] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨_, _, rfl, rfl, rfl⟩

/-! ## The simulation -/

section Simulation

variable (P : MachineProgram)

set_option hygiene false in
/-- `P`'s layout. -/
local notation "𝓛" => Layout.ofProgram P

set_option hygiene false in
/-- A value of `P`, translated. -/
local notation "τ" => trValue (Layout.ofProgram P).keys

set_option hygiene false in
/-- `P`'s closure keys. -/
local notation "𝒦" => (Layout.ofProgram P).keys

/-- A run of a term of `P` covered in its layout, in an environment whose closures are keyed, is
a run of its translation of the translated value, at most `8` times the price (one less), and
keeps the closures keyed. -/
def SimulatesTerm (n : ℕ) (env : List MachineValue) (t : Cost.Term) : Prop :=
  ∀ v c, Cost.evaluateTerm P n env t = some (v, c) → Good 𝓛 t → KeyedList 𝒦 env →
    Keyed 𝒦 v ∧ ∃ c', c' + 1 ≤ 8 * c ∧ Runs (translate P) (env.map τ) (trTerm 𝓛 t) (τ v) c'

/-- `SimulatesTerm` for a function's body. -/
def SimulatesBody (n f : ℕ) (vs : List MachineValue) : Prop :=
  ∀ v c, Cost.evaluateFunctionBody P n f vs = some (v, c) → KeyedList 𝒦 vs →
    Keyed 𝒦 v ∧ ∃ c', c' + 1 ≤ 8 * c ∧ RunsBody (translate P) f (vs.map τ) (τ v) c'

/-- `SimulatesTerm` for a list of terms, the price at most `8` times, less one per term. -/
def SimulatesList (n : ℕ) (env : List MachineValue) (ts : List Cost.Term) : Prop :=
  ∀ vs c, Cost.evaluateTerms P n env ts = some (vs, c) → GoodList 𝓛 ts → KeyedList 𝒦 env →
    vs.length = ts.length ∧ KeyedList 𝒦 vs ∧
      ∃ c', c' + ts.length ≤ 8 * c ∧ RunsList (translate P) (env.map τ) (trTerms 𝓛 ts) (vs.map τ) c'

/-- **Each run of `P` is a run of `translate P`**, of the translated value, the price at most `8`
times (one less), and keeps every closure's key in the table. -/
theorem simulate_all (hP : Supported P) :
    (∀ n env t, SimulatesTerm P n env t) ∧ (∀ n f vs, SimulatesBody P n f vs) ∧
      ∀ n env ts, SimulatesList P n env ts := by
  have h := Cost.evaluateTerm.mutual_induct P (SimulatesTerm P) (SimulatesBody P) (SimulatesList P)
    -- position
    (fun n env i v c h _ hk ↦ by
      simp only [Cost.evaluateTerm, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨_, hi, rfl, rfl⟩ := h
      refine ⟨(keyedList_iff _ _).1 hk _ (List.mem_of_getElem? hi), 1, by omega, ?_⟩
      exact Runs.var (by simp [hi]))
    -- literal
    (fun n env w v c h hg _ ↦ by
      simp only [Cost.evaluateTerm, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨keyed_of_closureFree _ _ (by simpa [Good, supported] using hg.1), 1, by omega,
        Runs.lit _⟩)
    -- primitive
    (fun n env o ts ih v c h hg hk ↦ by
      simp only [Cost.evaluateTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨vs, c₁, hl, w, d, ho, rfl, rfl⟩ := h
      have hg' : o ≠ .arrayExtract ∧ GoodList 𝓛 ts := by
        simp only [Good, GoodList, supported, closureKeys, applyArities, Bool.and_eq_true,
          bne_iff_ne, ne_eq] at hg ⊢
        exact ⟨hg.1.1, hg.1.2, hg.2.1, hg.2.2⟩
      obtain ⟨hlen, hkv, c₁', hc₁, hrl⟩ := ih vs c₁ hl hg'.2 hk
      have hd := apply_price_pos ho
      refine ⟨apply_keyed ho hkv, ?_⟩
      simp only [trTerm]
      rw [trTerms_eq] at hrl ⊢
      rcases hdir : directOp o with _ | o'
      · cases o <;> simp [directOp] at hdir
        · -- bitwiseOr
          obtain ⟨a, b, rfl, rfl, rfl⟩ := apply_or_inv ho
          obtain ⟨H, hH, hHle⟩ := orBody_runs (translate P) a b
          refine ⟨_, ?_, Runs.call hrl (RunsBody.intro (translate_or P) (by simpa using hH))⟩
          have h2 : ts.length = 2 := by rw [← hlen]; rfl
          omega
        · -- equal
          obtain ⟨a, b, rfl, rfl, rfl⟩ := apply_eq_inv ho
          obtain ⟨H, hH, hHle⟩ := eqBody_runs (translate P) a b
          have hH' : Runs (translate P) ([MachineValue.nat a, .nat b].map
              τ) eqBody
              (τ (MachineValue.ofBool (decide (a = b)))) H := by
            rw [trValue_ofBool]; simpa using hH
          refine ⟨_, ?_, Runs.call hrl (RunsBody.intro (translate_eq P) hH')⟩
          have h2 : ts.length = 2 := by rw [← hlen]; rfl
          omega
        · -- modulo
          obtain ⟨a, b, rfl, rfl, rfl⟩ := apply_mod_inv ho
          obtain ⟨H, hH, hHle⟩ := modBody_runs (translate P) a b
          refine ⟨_, ?_, Runs.call hrl (RunsBody.intro (translate_mod P) (by simpa using hH))⟩
          have h2 : ts.length = 2 := by rw [← hlen]; rfl
          omega
        · -- arrayPush
          obtain ⟨xs, u, rfl, rfl, rfl⟩ := apply_push_inv ho
          match ts, hlen, hrl with
          | [t₁, t₂], _, hrl =>
            obtain ⟨cₐ, c', rfl, ha, hr⟩ := RunsList.cons_inv hrl
            obtain ⟨cᵦ, c'', rfl, hb, hr'⟩ := RunsList.cons_inv hr
            obtain ⟨n', hr'⟩ := hr'
            simp only [List.map_nil, evaluateList, Option.some.injEq, Prod.mk.injEq] at hr'
            obtain ⟨-, rfl⟩ := hr'
            have hm : Runs (translate P) (env.map τ) (.op (.make 0) [trTerm 𝓛 t₂]) (.block 0 #[τ u])
                (cᵦ + 2) := by
              have := Runs.op (RunsList.cons hb RunsList.nil) (o := .make 0) rfl
              simpa using this
            have happ := runs_op2 ha hm (o := .append)
              (v := .block 0 ((xs.map τ) ++ #[τ u])) (d := xs.size + 1 + 1)
              (by simp [Op.apply])
            refine ⟨cₐ + (cᵦ + 2) + (xs.size + 1 + 1), ?_, ?_⟩
            · simp only [List.length_cons, List.length_nil] at hc₁
              omega
            · simp only [List.map_cons, List.map_nil, trPrim]
              convert happ using 2
              rw [trValue_array, Array.map_push, Array.push_eq_append]
        · exact absurd rfl hg'.1
      · rw [trPrim_direct hdir]
        exact ⟨_, by omega, Runs.op hrl (apply_direct 𝒦 hdir ho)⟩)
    -- constructor
    (fun n env k ts ih v c h hg hk ↦ by
      simp only [Cost.evaluateTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨vs, c₁, hl, rfl, rfl⟩ := h
      have hg' : GoodList 𝓛 ts := by
        simpa [Good, GoodList, supported, closureKeys, applyArities] using hg
      obtain ⟨hlen, hkv, c₁', hc₁, hrl⟩ := ih vs c₁ hl hg' hk
      simp only [trTerm]
      have hrun := Runs.op hrl (o := .make k) (v := .block k (vs.map τ).toArray)
        (d := (vs.map τ).length + 1) rfl
      refine ⟨hkv, c₁' + ((vs.map τ).length + 1), ?_, by simpa using hrun⟩
      simp only [List.length_map]; omega)
    -- field
    (fun n env i t ih v c h hg hk ↦ by
      simp only [Cost.evaluateTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists] at h
      obtain ⟨w, c₁, hw, h⟩ := h
      cases w with
      | constructor k fs =>
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨x, hx, rfl, rfl⟩ := h
        have hg' : Good 𝓛 t := by simpa [Good, supported, closureKeys, applyArities] using hg
        obtain ⟨hkw, c₁', hc₁, hrt⟩ := ih _ _ hw hg' hk
        simp only [Keyed] at hkw
        simp only [trTerm]
        refine ⟨(keyedList_iff _ _).1 hkw _ (List.mem_of_getElem? hx), c₁' + 3, by omega, ?_⟩
        have hrl := RunsList.cons hrt
          (RunsList.cons (Runs.lit (P := (translate P)) (env := env.map τ)
          (.nat i)) (RunsList.cons (Runs.lit (.nat 0)) RunsList.nil))
        have := Runs.op hrl (o := .get) (v := τ x) (d := 1) (by
          simp [Op.apply, Array.getD_eq_getD_getElem?, hx])
        simpa [Nat.add_assoc] using this
      | _ => simp at h)
    -- case
    (fun n env t alts ih iha v c h hg hk ↦ by
      rw [Cost.evaluateTerm_case] at h
      obtain ⟨⟨w, c₁⟩, hw, h⟩ := Option.bind_eq_some_iff.1 h
      cases w with
      | constructor k fs =>
        simp only at h
        obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨⟨x, d⟩, hb, h⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hgt : Good 𝓛 t ∧ GoodList 𝓛 alts := by
          simp only [Good, GoodList, supported, closureKeys, applyArities, Bool.and_eq_true,
            List.append_subset] at hg ⊢
          exact ⟨⟨hg.1.1, hg.2.1.1, hg.2.2.1⟩, hg.1.2, hg.2.1.2, hg.2.2.2⟩
        obtain ⟨hkw, c₁', hc₁, hrt⟩ := ih _ _ hw hgt.1 hk
        simp only [Keyed] at hkw
        have hka : KeyedList 𝒦 (fs ++ env) := keyedList_append.2 ⟨hkw, hk⟩
        obtain ⟨hkx, d', hd, hra⟩ := iha k fs a ha x d hb
          (good_of_mem hgt.2 (List.mem_of_getElem? ha)) hka
        simp only [trTerm]
        refine ⟨hkx, _, ?_, Runs.case (fs := (fs.map τ).toArray) (by simpa using hrt)
          (a := trTerm 𝓛 a) (by rw [trTerms_eq, List.getElem?_map, ha]; rfl) (by simpa using hra)⟩
        simp only [List.size_toArray, List.length_map]
        omega
      | _ => simp at h)
    -- letIn
    (fun n env t b ih ihb v c h hg hk ↦ by
      simp only [Cost.evaluateTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨w, c₁, hw, x, d, hb, rfl, rfl⟩ := h
      have hgt : Good 𝓛 t ∧ Good 𝓛 b := by
        simp only [Good, supported, closureKeys, applyArities, Bool.and_eq_true,
          List.append_subset] at hg ⊢
        exact ⟨⟨hg.1.1, hg.2.1.1, hg.2.2.1⟩, hg.1.2, hg.2.1.2, hg.2.2.2⟩
      obtain ⟨hkw, c₁', hc₁, hrt⟩ := ih _ _ hw hgt.1 hk
      obtain ⟨hkx, d', hd, hrb⟩ := ihb w x d hb hgt.2 ⟨hkw, hk⟩
      simp only [trTerm]
      exact ⟨hkx, c₁' + d' + 1, by omega, Runs.letIn hrt (by simpa using hrb)⟩)
    -- call
    (fun n env f ts ih ihb v c h hg hk ↦ by
      simp only [Cost.evaluateTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨vs, c₁, hl, x, d, hb, rfl, rfl⟩ := h
      have hg' : GoodList 𝓛 ts := by
        simpa [Good, GoodList, supported, closureKeys, applyArities] using hg
      obtain ⟨hlen, hkv, c₁', hc₁, hrl⟩ := ih vs c₁ hl hg' hk
      obtain ⟨hkx, d', hd, hrb⟩ := ihb vs x d hb hkv
      simp only [trTerm]
      exact ⟨hkx, _, by omega, Runs.call hrl hrb⟩)
    -- closure
    (fun n env f ts ih v c h hg hk ↦ by
      simp only [Cost.evaluateTerm, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨vs, c₁, hl, rfl, rfl⟩ := h
      have hg' : (f, ts.length) ∈ 𝒦 ∧ GoodList 𝓛 ts := by
        simp only [Good, GoodList, supported, closureKeys, applyArities, List.cons_subset] at hg ⊢
        exact ⟨hg.2.1.1, hg.1, hg.2.1.2, hg.2.2⟩
      obtain ⟨hlen, hkv, c₁', hc₁, hrl⟩ := ih vs c₁ hl hg'.2 hk
      simp only [trTerm]
      have hrun := Runs.op hrl (o := .make ((𝒦).idxOf (f, ts.length)))
        (v := .block ((𝒦).idxOf (f, ts.length)) (vs.map τ).toArray)
        (d := (vs.map τ).length + 1) rfl
      refine ⟨⟨by rw [hlen]; exact hg'.1, hkv⟩, c₁' + ((vs.map τ).length + 1), ?_,
        by simpa [hlen] using hrun⟩
      simp only [List.length_map]; omega)
    -- applyClosure
    (fun n env t ts ih ihl ihb v c h hg hk ↦ by
      simp only [Cost.evaluateTerm, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Prod.exists] at h
      obtain ⟨g, c₁, hg₁, vs, c₂, hl, h⟩ := h
      cases g with
      | closure f us =>
        simp only [Option.bind_eq_some_iff, Prod.exists, Option.pure_def, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨w, e, hb, rfl, rfl⟩ := h
        have hgt : Good 𝓛 t ∧ GoodList 𝓛 ts ∧ ts.length ∈ (𝓛).arities := by
          simp only [Good, GoodList, supported, closureKeys, applyArities, Bool.and_eq_true,
            List.append_subset, List.cons_subset] at hg ⊢
          exact ⟨⟨hg.1.1, hg.2.1.1, hg.2.2.2.1⟩, ⟨hg.1.2, hg.2.1.2, hg.2.2.2.2⟩, hg.2.2.1⟩
        obtain ⟨hkg, c₁', hc₁, hrt⟩ := ih _ _ hg₁ hgt.1 hk
        obtain ⟨hlen, hkv, c₂', hc₂, hrl⟩ := ihl vs c₂ hl hgt.2.1 hk
        simp only [Keyed] at hkg
        obtain ⟨hkey, hkus⟩ := hkg
        obtain ⟨hkw, e', he, hrb⟩ := ihb vs f us w e hb (keyedList_append.2 ⟨hkus, hkv⟩)
        refine ⟨hkw, c₁' + c₂' + (2 * us.length + ts.length + e' + 3) + 1, by omega, ?_⟩
        -- the dispatcher
        have hidx : (𝒦).idxOf (f, us.length) < (𝒦).length := List.idxOf_lt_length_of_mem hkey
        have hkk : 𝒦[(𝒦).idxOf (f, us.length)] = (f, us.length) := List.getElem_idxOf hidx
        obtain ⟨g', hg'⟩ : ∃ g', g' = τ (.closure f us) := ⟨_, rfl⟩
        have h1 : RunsList (translate P) ((us.map τ) ++ (g' :: vs.map τ))
            ((List.range us.length).map Term.var) (us.map τ) us.length := by
          have := runsList_vars (translate P) (g' :: vs.map τ) (us.map τ) []
          simpa using this
        have h2 : RunsList (translate P) ((us.map τ) ++ (g' :: vs.map τ))
            ((List.range ts.length).map fun i ↦ Term.var (us.length + 1 + i)) (vs.map τ)
            ts.length := by
          have := runsList_vars (translate P) [] (vs.map τ) ((us.map τ) ++ [g'])
          rw [← hlen]
          simpa [List.append_assoc] using this
        have hvars := RunsList.append h1 h2
        have hcall := Runs.call hvars (by simpa using hrb)
        have hcase : ∃ D, Runs (translate P) (g' :: vs.map τ)
            (applyBody 𝒦 ts.length) (τ w) D ∧
            D = 1 + (us.length + ts.length + e' + 1) + us.length + 1 := by
          refine ⟨_, Runs.case (fs := (us.map τ).toArray)
            (k := (𝒦).idxOf (f, us.length))
            (Runs.var (env := g' :: vs.map τ) (i := 0) (by rw [hg']; simp)) ?_
            (by simpa using hcall), by simp⟩
          rw [List.getElem?_map, List.getElem?_eq_getElem hidx, hkk]
          rfl
        obtain ⟨D, hcase, hD⟩ := hcase
        have hbody := RunsBody.intro (translate_apply P hgt.2.2) hcase
        have hargs := RunsList.cons hrt hrl
        rw [trTerms_eq, ← hg'] at hargs
        have := Runs.call hargs hbody
        simp only [trTerm, trTerms_eq]
        convert this using 1
        omega
      | _ => simp at h)
    -- the body, no fuel
    (fun _ _ v c h _ ↦ by simp [Cost.evaluateFunctionBody] at h)
    -- the body
    (fun n f vs b hb ih v c h hk ↦ by
      simp only [Cost.evaluateFunctionBody, hb] at h
      obtain ⟨hkv, c', hc, hr⟩ := ih v c h (good_body hP hb) hk
      exact ⟨hkv, c', hc, RunsBody.intro (translate_body P hb) hr⟩)
    -- no body
    (fun n f vs hb v c h _ ↦ by simp [Cost.evaluateFunctionBody, hb] at h)
    -- no terms
    (fun _ _ vs c h _ _ ↦ by
      simp only [Cost.evaluateTerms, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, trivial, 0, by simp, by simpa [trTerms] using RunsList.nil⟩)
    -- terms
    (fun n env t ts ih ihl vs c h hg hk ↦ by
      simp only [Cost.evaluateTerms, Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨v, c₁, hv, vs', c₂, hl, rfl, rfl⟩ := h
      obtain ⟨hkv, c₁', hc₁, hrt⟩ := ih v c₁ hv (goodList_cons.1 hg).1 hk
      obtain ⟨hlen, hkvs, c₂', hc₂, hrl⟩ := ihl vs' c₂ hl (goodList_cons.1 hg).2 hk
      refine ⟨by simp [hlen], ⟨hkv, hkvs⟩, c₁' + c₂', by simp; omega, ?_⟩
      simpa [trTerms] using RunsList.cons hrt hrl)
  exact ⟨h.1, h.2.1, h.2.2⟩

/-- **The simulation**: a run of a supported program's function on values without closures is a
run of the translated program's, of the translated value, at most `8` times the price. -/
theorem simulate {P : MachineProgram} (hP : Supported P) {f : ℕ} {vs : List MachineValue}
    {v : MachineValue} {c : ℕ} (h : Cost.RunsBody P f vs v c)
    (hvs : ∀ x ∈ vs, closureFree x = true) :
    ∃ c', c' + 1 ≤ 8 * c ∧ RunsBody (translate P) f (vs.map τ)
      (τ v) c' := by
  obtain ⟨n, h⟩ := h
  obtain ⟨-, c', hc, hr⟩ := (simulate_all P hP).2.1 n f vs v c h
    ((keyedList_iff _ _).2 fun x hx ↦ keyed_of_closureFree _ _ (hvs x hx))
  exact ⟨c', hc, hr⟩

end Simulation

/-! ## The translated program's size -/

mutual

theorem size_trValue (keys : List (ℕ × ℕ)) : ∀ v : MachineValue,
    (trValue keys v).size = v.size
  | .nat _ => by simp [Value.size, MachineValue.size]
  | .constructor _ fs => by
    simp only [trValue, Value.size, MachineValue.size]
    rw [sizeList_trValues keys fs]
  | .array xs => by
    simp only [trValue, Value.size, MachineValue.size]
    rw [sizeList_trValues keys xs.toList]
  | .closure _ us => by
    simp only [trValue, Value.size, MachineValue.size]
    rw [sizeList_trValues keys us]

theorem sizeList_trValues (keys : List (ℕ × ℕ)) : ∀ vs : List MachineValue,
    Value.sizeList (trValues keys vs) = MachineValue.sizeList vs
  | [] => rfl
  | v :: vs => by
    simp only [trValues, Value.sizeList, MachineValue.sizeList]
    rw [size_trValue keys v, sizeList_trValues keys vs]

end

/-- What an operation's translation adds to the size: `arrayPush`'s block of one value, the
untranslated `arrayExtract`'s literal. -/
def primExtra : PrimitiveOperation → ℕ → ℕ
  | .arrayPush, 2 => 1
  | .arrayExtract, _ => 2
  | _, _ => 0

theorem size_trPrim (L : Layout) (o : PrimitiveOperation) (ts : List Term) :
    (trPrim L o ts).size = Term.sizeList ts + 1 + primExtra o ts.length := by
  cases o
  case arrayPush =>
    rcases ts with _ | ⟨t, _ | ⟨u, _ | ⟨w, rest⟩⟩⟩ <;>
      simp [trPrim, Term.size, Term.sizeList, primExtra]
    omega
  case arrayExtract => simp [trPrim, Term.size, Value.size, limbCount, primExtra]; omega
  all_goals simp [trPrim, Term.size, primExtra]

mutual

/-- What a term's translation adds to its size: each field's two literals, an operation's
`primExtra`. -/
def extraSize : Cost.Term → ℕ
  | .position _ | .literal _ => 0
  | .primitive o ts => primExtra o ts.length + extraSizeList ts
  | .constructor _ ts | .call _ ts | .closure _ ts => extraSizeList ts
  | .field i t => extraSize t + limbCount i + 3
  | .case t alts => extraSize t + extraSizeList alts
  | .letIn t b => extraSize t + extraSize b
  | .applyClosure t ts => extraSize t + extraSizeList ts

/-- What the terms' translations add. -/
def extraSizeList : List Cost.Term → ℕ
  | [] => 0
  | t :: ts => extraSize t + extraSizeList ts

end

mutual

theorem size_trTerm (L : Layout) : ∀ t : Cost.Term,
    (trTerm L t).size = Cost.Term.size t + extraSize t
  | .position _ => by simp [trTerm, Term.size, Cost.Term.size, extraSize]
  | .literal v => by simp [trTerm, Term.size, Cost.Term.size, extraSize, size_trValue]
  | .primitive o ts => by
    have h := sizeList_trTerms L ts
    have hl : (trTerms L ts).length = ts.length := by rw [trTerms_eq, List.length_map]
    simp only [trTerm, size_trPrim, hl, Cost.Term.size, extraSize]; omega
  | .constructor _ ts | .call _ ts | .closure _ ts => by
    have h := sizeList_trTerms L ts
    simp only [trTerm, Term.size, Cost.Term.size, extraSize]; omega
  | .field i t => by
    have h := size_trTerm L t
    simp only [trTerm, Term.size, Term.sizeList, Value.size, Cost.Term.size, extraSize]
    rw [h]; simp [limbCount]; omega
  | .case t alts => by
    have h := size_trTerm L t
    have h' := sizeList_trTerms L alts
    simp only [trTerm, Term.size, Cost.Term.size, extraSize]; omega
  | .letIn t b => by
    have h := size_trTerm L t
    have h' := size_trTerm L b
    simp only [trTerm, Term.size, Cost.Term.size, extraSize]; omega
  | .applyClosure t ts => by
    have h := size_trTerm L t
    have h' := sizeList_trTerms L ts
    simp only [trTerm, Term.size, Term.sizeList, Cost.Term.size, extraSize]; omega

theorem sizeList_trTerms (L : Layout) : ∀ ts : List Cost.Term,
    Term.sizeList (trTerms L ts) = Cost.Term.sizeList ts + extraSizeList ts
  | [] => rfl
  | t :: ts => by
    have h := size_trTerm L t
    have h' := sizeList_trTerms L ts
    simp only [trTerms, Term.sizeList, Cost.Term.sizeList, extraSizeList]; omega

end

theorem sizeList_eq_sum : ∀ ts : List Term, Term.sizeList ts = (ts.map Term.size).sum
  | [] => rfl
  | t :: ts => by simp [Term.sizeList, sizeList_eq_sum ts]

/-- The dispatcher of arity `n`: per key `(f, m)`, a call on `m + n` variables. -/
theorem size_applyBody (keys : List (ℕ × ℕ)) (n : ℕ) :
    (applyBody keys n).size = (keys.map fun k ↦ k.2 + n + 1).sum + 2 := by
  simp only [applyBody, Term.size, sizeList_eq_sum, List.map_map, Function.comp_def,
    List.map_append, List.sum_append, List.map_const', List.sum_replicate, List.length_range,
    smul_eq_mul, Nat.mul_one]
  omega

/-- **The translated program's size**: the program's, what its bodies' translations add, the
helpers' `20` and the dispatchers'. -/
theorem size_translate (P : MachineProgram) :
    (translate P).size = Cost.MachineProgram.size P + (P.toList.map extraSize).sum + 20 +
      ((Layout.ofProgram P).arities.map fun n ↦
        ((Layout.ofProgram P).keys.map fun k ↦ k.2 + n + 1).sum + 2).sum := by
  simp only [← size_applyBody]
  unfold translate Program.size Cost.MachineProgram.size
  simp only [Array.toList_append, Array.toList_map, List.map_append, List.sum_append,
    List.map_map]
  have h : ∀ l : List Cost.Term, (l.map (Term.size ∘ trTerm (Layout.ofProgram P))).sum =
      (l.map Cost.Term.size).sum + (l.map extraSize).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons t l ih => simp [size_trTerm, ih]; omega
  rw [h]
  simp [orBody, eqBody, modBody, Term.size, Term.sizeList, Value.size, limbCount]
  rfl

end

end LeanVM.Machine
