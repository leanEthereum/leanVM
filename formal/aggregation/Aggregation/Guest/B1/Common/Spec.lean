/-
  Aggregation.Guest.B1.Common.Spec

  A family's specializations by their numbers: the table of their indices (`SpecTab`, `spec%`),
  and the deployed families' tables.
-/

module

public import Aggregation.Guest.Core
public import Aggregation.Guest.CoreRef
public import Aggregation.Guest.Data.NameStrings

/-!
# Specializations by their numbers

A guest function with compile-time parameters becomes one core function per value,
`f__L{n₁}_L{n₂}…`. A template that calls a specialization picked by numbers computed from its
configuration reads its index from the family's table (`SpecTab`, `specId`), which `spec% «f»`
writes from the stable names, so the kernel compares numbers, never names; `specId_inj` reads
the numbers back from an index the table holds, and `find_name_key` turns a lookup by index into
a lookup by numbers.
-/

namespace LeanVM.Guest.B1

open LeanVM.Guest.Core

@[expose] public section

/-- A family's specializations by their numbers: `(ns, f)` for the function `f` of stable name
`base__L{n₁}_L{n₂}…`, `ns = [n₁, n₂, …]` (`spec% «base»`). -/
abbrev SpecTab := List (List ℕ × FnId)

/-- `a = b` on lists of numbers, by the recursors and `Nat.beq` (`natsBeq_iff`). -/
noncomputable def natsBeq (a : List ℕ) : List ℕ → Bool :=
  List.rec (motive := fun _ ↦ List ℕ → Bool)
    (fun b ↦ List.rec (motive := fun _ ↦ Bool) true (fun _ _ _ ↦ false) b)
    (fun x _ r b ↦ List.rec (motive := fun _ ↦ Bool) false
      (fun y ys _ ↦ Bool.rec (motive := fun _ ↦ Bool) false (r ys) (Nat.beq x y)) b) a

theorem natsBeq_iff : ∀ {a b : List ℕ}, natsBeq a b = true ↔ a = b
  | [], [] => by simp [natsBeq]
  | [], _ :: _ => by simp [natsBeq]
  | _ :: _, [] => by simp [natsBeq]
  | x :: a, y :: b => by
    show Bool.rec (motive := fun _ ↦ Bool) false (natsBeq a b) (Nat.beq x y) = true ↔ _
    cases h : Nat.beq x y
    · have hne : x ≠ y := fun hxy ↦ by rw [hxy, Nat.beq_refl] at h; cases h
      show false = true ↔ _
      simp [hne]
    · show natsBeq a b = true ↔ _
      rw [Nat.eq_of_beq_eq_true h, List.cons.injEq]
      simp only [true_and]
      exact natsBeq_iff

/-- The specialization of numbers `ns`: `0`, no function's index, if there is none. Walked by the
recursor, the numbers compared by `natsBeq` (`specId_eq`). -/
noncomputable def specId (S : SpecTab) (ns : List ℕ) : FnId :=
  List.rec (motive := fun _ ↦ FnId) 0
    (fun e _ r ↦ Bool.rec (motive := fun _ ↦ FnId) r e.2 (natsBeq e.1 ns)) S

/-- `specId` as the first entry of numbers `ns`, by `find?`: what compiled code runs (`specId_csimp`). -/
def specIdFind (S : SpecTab) (ns : List ℕ) : FnId := ((S.find? (·.1 == ns)).map (·.2)).getD 0

/-- **`specId` is the first entry of numbers `ns`.** -/
theorem specId_eq (S : SpecTab) (ns : List ℕ) : specId S ns = ((S.find? (·.1 == ns)).map (·.2)).getD 0 := by
  induction S with
  | nil => rfl
  | cons e S ih =>
    show Bool.rec (motive := fun _ ↦ FnId) (specId S ns) e.2 (natsBeq e.1 ns) = _
    rw [List.find?_cons]
    cases h : natsBeq e.1 ns
    · have h' : (e.1 == ns) = false := by
        simpa using fun he ↦ absurd (natsBeq_iff.mpr he) (by simp [h])
      simp only [h', ih]
    · simp [natsBeq_iff.mp h]

@[csimp] theorem specId_csimp : @specId = @specIdFind := by
  funext S ns
  exact specId_eq S ns

/-- The table's indices ascend from above `p`. -/
def idsAbove : ℕ → SpecTab → Bool
  | _, [] => true
  | p, e :: S => Nat.blt p e.2 && idsAbove e.2 S

/-- The indices of a table ascend from above `0` (`spec%` sorts them), so they are distinct and
none is `0`: one linear kernel check per table. -/
def SpecTab.Ok (S : SpecTab) : Prop := idsAbove 0 S = true

instance (S : SpecTab) : Decidable S.Ok := inferInstanceAs (Decidable (_ = _))

theorem idsAbove_lt : ∀ {p : ℕ} {S : SpecTab}, idsAbove p S = true → ∀ e ∈ S, p < e.2
  | _, [], _, _, he => by cases he
  | p, x :: S, h, e, he => by
    simp only [idsAbove, Bool.and_eq_true, Nat.blt_eq] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact h.1
    · exact Nat.lt_trans h.1 (idsAbove_lt h.2 e he)

theorem eq_of_snd_eq : ∀ {p : ℕ} {S : SpecTab}, idsAbove p S = true →
    ∀ {x y : List ℕ × FnId}, x ∈ S → y ∈ S → x.2 = y.2 → x = y
  | _, [], _, _, _, hx, _, _ => by cases hx
  | _, e :: S, h, x, y, hx, hy, hxy => by
    simp only [idsAbove, Bool.and_eq_true, Nat.blt_eq] at h
    rcases List.mem_cons.mp hx with rfl | hx2 <;> rcases List.mem_cons.mp hy with rfl | hy2
    · rfl
    · exact absurd hxy (Nat.ne_of_lt (idsAbove_lt h.2 _ hy2))
    · exact absurd hxy.symm (Nat.ne_of_lt (idsAbove_lt h.2 _ hx2))
    · exact eq_of_snd_eq h.2 hx2 hy2 hxy

/-- **An index determines the numbers** of a specialization the table holds. -/
theorem specId_inj {S : SpecTab} (hS : S.Ok) {a b : List ℕ} (ha : a ∈ S.map (·.1))
    (h : specId S a = specId S b) : a = b := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
  obtain ⟨x, hx⟩ : ∃ x, S.find? (·.1 == e.1) = some x :=
    Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨e, he, by simp⟩)
  have hx1 : x.1 = e.1 := by simpa using List.find?_some hx
  have hxS := List.mem_of_find?_eq_some hx
  rw [specId_eq, specId_eq] at h
  rw [hx] at h
  cases hy : S.find? (·.1 == b) with
  | none => rw [hy] at h; exact absurd (by simpa using h) (Nat.pos_iff_ne_zero.mp (idsAbove_lt hS x hxS))
  | some y =>
    rw [hy] at h
    have hy1 : y.1 = b := by simpa using List.find?_some hy
    have := eq_of_snd_eq hS hxS (List.mem_of_find?_eq_some hy) (by simpa using h)
    rw [← hx1, this, hy1]

/-- **Lookup by index is lookup by numbers**: in a table `T` whose every entry is the
specialization of its numbers `key`, held by `S`. -/
theorem find_name_key {α : Type} {S : SpecTab} (hS : S.Ok) (T : List (FnId × α))
    (key : α → List ℕ) (hT : ∀ e ∈ T, key e.2 ∈ S.map (·.1) ∧ e.1 = specId S (key e.2))
    (ns : List ℕ) : T.find? (fun e ↦ e.1 == specId S ns) = T.find? (fun e ↦ key e.2 == ns) := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    have ⟨hk, he⟩ := hT e List.mem_cons_self
    have : (e.1 == specId S ns) = (key e.2 == ns) := by
      rw [he]
      by_cases h : key e.2 = ns
      · simp [h]
      · simpa [h] using fun e ↦ h (specId_inj hS hk e)
    rw [List.find?_cons, List.find?_cons, this, ih fun x hx ↦ hT x (List.mem_cons_of_mem _ hx)]

/-- `find_name_key`, the indices compared by `decide`. -/
theorem find_name_key_dec {α : Type} {S : SpecTab} (hS : S.Ok) (T : List (FnId × α))
    (key : α → List ℕ) (hT : ∀ e ∈ T, key e.2 ∈ S.map (·.1) ∧ e.1 = specId S (key e.2))
    (ns : List ℕ) : T.find? (fun e ↦ decide (e.1 = specId S ns)) = T.find? (fun e ↦ key e.2 == ns) := by
  rw [← find_name_key hS T key hT ns]
  congr 1

/-- **Membership by numbers**: when every entry's index is its numbers', an entry with the index of
`x`'s numbers is in the table exactly when `x` is among its entries' numbers. -/
theorem mem_name_key {α : Type} (T : List (FnId × α)) (name : List ℕ → FnId) (key : α → List ℕ)
    (hT : ∀ e ∈ T, e.1 = name (key e.2)) (x : α) : (name (key x), x) ∈ T ↔ x ∈ T.map (·.2) := by
  constructor
  · intro h; exact List.mem_map.mpr ⟨_, h, rfl⟩
  · intro h
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    rw [← hT e he]
    exact he

end

public meta section

open Lean Elab Term Meta

/-- The pieces of `{n₁}_L{n₂}…` between the `_L`s. -/
partial def splitUL : List Char → List (List Char)
  | '_' :: 'L' :: r => [] :: splitUL r
  | c :: r => match splitUL r with
    | [] => [[c]]
    | h :: t => (c :: h) :: t
  | [] => [[]]

/-- The numbers `[n₁, n₂, …]` of `{n₁}_L{n₂}…`, if it is one. -/
def specNums? (cs : List Char) : Option (List ℕ) :=
  (splitUL cs).mapM fun d ↦
    if d.isEmpty || !d.all Char.isDigit then none
    else some (d.foldl (fun a c ↦ 10 * a + (c.toNat - 48)) 0)

/-- `spec% «f»`: the `SpecTab` of the functions of stable names `f__L{n₁}_L{n₂}…`, by index. -/
elab:max "spec% " s:ident : term => do
  let pre := (s.getId.toString (escape := false) ++ "__L").toList
  let ns := `LeanVM.Guest.Data.I
  let env ← getEnv
  let some mi := env.header.moduleNames.findIdx? (· == `Aggregation.Guest.Data.NameStrings)
    | throwErrorAt s "spec%: Aggregation.Guest.Data.NameStrings is not imported"
  let mut es : Array (ℕ × List ℕ) := #[]
  for ci in env.header.moduleData[mi]!.constants do
    let .str p str := ci.name | continue
    unless p == ns && pre.isPrefixOf str.toList do continue
    let some nums := specNums? (str.toList.drop pre.length) | continue
    let some v := ci.value? | continue
    let k? := if v.isAppOfArity ``OfNat.ofNat 3 then v.appFn!.appArg!.rawNatLit? else v.rawNatLit?
    let some k := k? | throwError "not a numeral: {v}"
    es := es.push (k + 1, nums)
  if es.isEmpty then throwErrorAt s "no specialization of {s.getId}"
  let nat := Lean.mkConst ``Nat
  let listNat := mkApp (Lean.mkConst ``List [.zero]) nat
  let items ← (es.qsort (·.1 < ·.1)).toList.mapM fun (k, nums) ↦ do
    return mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listNat nat (← mkListLit nat (nums.map mkNatLit))
      (mkNatLit k)
  mkListLit (mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) listNat nat) items

end

@[expose] public section

/-! ## The deployed families -/

/-- `open_stacked__L{m}`, by stack log `m = μ - 20`. -/
def openStackedS : SpecTab := spec% «open_stacked»

/-- `verify_merkle_cap__L{D}`, by cap depth. -/
def merkleCapS : SpecTab := spec% «verify_merkle_cap»

/-- `fold_final_msg__L{n}`. -/
def foldFinalMsgS : SpecTab := spec% «fold_final_msg»

/-- `opening_message__L{n}_L{nonce}`. -/
def openingMessageS : SpecTab := spec% «opening_message»

/-- `squeeze_point_from__L{n}`. -/
def squeezePointFromS : SpecTab := spec% «squeeze_point_from»

/-- `decode_query_windows__L{d}_L{cd}`. -/
def decodeQueryWindowsS : SpecTab := spec% «decode_query_windows»

/-- `opening_queries__L…`. -/
def openingQueriesS : SpecTab := spec% «opening_queries»

/-- `level_positions__L{depth}_L{capDepth}`. -/
def levelPositionsS : SpecTab := spec% «level_positions»

/-- `level_queries__L…`. -/
def levelQueriesS : SpecTab := spec% «level_queries»

/-- `level_residual__L{cols}_L{folds}_L{highBits}`. -/
def levelResidualS : SpecTab := spec% «level_residual»

/-- `level_residual_slow__L…`. -/
def levelResidualSlowS : SpecTab := spec% «level_residual_slow»

/-- `index_mle__L{j}`. -/
def indexMleS : SpecTab := spec% «index_mle»

/-- `sel_partial_nibble__L{j}`. -/
def selPartialNibbleS : SpecTab := spec% «sel_partial_nibble»

/-- `block_selector__L{j}`. -/
def blockSelectorS : SpecTab := spec% «block_selector»

/-- `block_selector_tab__L{j}`. -/
def blockSelectorTabS : SpecTab := spec% «block_selector_tab»

/-- `column_selector__L{j}`. -/
def columnSelectorS : SpecTab := spec% «column_selector»

/-- `padding_weight__L{j}`. -/
def paddingWeightS : SpecTab := spec% «padding_weight»

theorem openStackedS_ok : openStackedS.Ok := by decide +kernel
theorem merkleCapS_ok : merkleCapS.Ok := by decide +kernel
theorem foldFinalMsgS_ok : foldFinalMsgS.Ok := by decide +kernel
theorem openingMessageS_ok : openingMessageS.Ok := by decide +kernel
theorem squeezePointFromS_ok : squeezePointFromS.Ok := by decide +kernel
theorem decodeQueryWindowsS_ok : decodeQueryWindowsS.Ok := by decide +kernel
theorem openingQueriesS_ok : openingQueriesS.Ok := by decide +kernel
theorem levelPositionsS_ok : levelPositionsS.Ok := by decide +kernel
theorem levelQueriesS_ok : levelQueriesS.Ok := by decide +kernel
theorem levelResidualS_ok : levelResidualS.Ok := by decide +kernel
theorem levelResidualSlowS_ok : levelResidualSlowS.Ok := by decide +kernel
theorem indexMleS_ok : indexMleS.Ok := by decide +kernel
theorem selPartialNibbleS_ok : selPartialNibbleS.Ok := by decide +kernel
theorem blockSelectorS_ok : blockSelectorS.Ok := by decide +kernel
theorem blockSelectorTabS_ok : blockSelectorTabS.Ok := by decide +kernel
theorem columnSelectorS_ok : columnSelectorS.Ok := by decide +kernel
theorem paddingWeightS_ok : paddingWeightS.Ok := by decide +kernel

/-- `open_stacked__L{m}`. -/
def openStackedName (m : ℕ) : FnId := specId openStackedS [m]

/-- `verify_merkle_cap__L{D}`. -/
def merkleCapName (D : ℕ) : FnId := specId merkleCapS [D]

/-- `fold_final_msg__L{n}`. -/
def foldFinalMsgName (n : ℕ) : FnId := specId foldFinalMsgS [n]

/-- `opening_message__L{n}_L{nonce}`. -/
def omName (p : ℕ × ℕ) : FnId := specId openingMessageS [p.1, p.2]

/-- `squeeze_point_from__L{n}`. -/
def spfName (n : ℕ) : FnId := specId squeezePointFromS [n]

end

namespace Whir

@[expose] public section

/-- `decode_query_windows__L{d}_L{cd}`. -/
def dqwName (d cd : ℕ) : FnId := specId decodeQueryWindowsS [d, cd]

/-- `opening_queries`' specialization. -/
def oqName (base folds leaf pd mu nhs hbits fin : ℕ) : FnId :=
  specId openingQueriesS [base, folds, leaf, pd, mu, mu * (mu + 1) / 2, nhs, hbits, fin]

end
end Whir

end LeanVM.Guest.B1
