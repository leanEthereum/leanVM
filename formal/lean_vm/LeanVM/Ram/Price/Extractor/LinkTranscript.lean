module

public import LeanVM.Ram.Extractor.CompiledTranscript
public import LeanVM.Ram.Price.Extractor.LinkKit
public import LeanVM.Ram.Price.Extractor.Transcript

/-!
# Compiled prices within the models: the transcript

The compiled transcript's prices (`fwdIndexDC`, `transcriptIndexNC`, `preimageInNC` and their
callees) within their models (`Price/Extractor/Transcript.lean`), following the code
(`Price/Extractor/LinkKit.lean`).

The prices read the dictionary's values (a test of a mark, a packed state unpacked, a path's
parent and length), so the links assume them below `2^1601` (`Vals d m`: at most `2^1600 + m`,
`m` the paths' lengths so far), and every key and value then has at most `27` limbs: an operation
on them costs at most `big` (`op_le_big`), and `bound_big` adds that bound, or `word`'s, for every
primitive of the goal.

* **`fwdIndexD_price_le`**: `fwdIndexDC.price qs d ≤ fwdIndexDM qs.length`;
* **`transcriptIndexN_price_le`**: `transcriptIndexNC.price T L d ≤ transcriptIndexNM T.length`,
  `T.length ≤ 2^128`, `L < 2^64`, the values at most `2^1600 + m` with
  `m + rate·(T.length + 1) < 2^1600` (a count of paths then has at most `3` limbs, priced `big`);
* **`preimageInN_price_le`**: `preimageInNC.price d dg len ≤ preimageInNM (len / rate + 1) len`
  where the paths extend their parents by a block (`PathsOK`) and the preimage table names, at a
  length `len`, a path of at most `len + rate` bytes (`PreOK`), as after `transcriptIndexN` from
  fresh tables (`pathsOK_transcriptIndexN`, `preOK_transcriptIndexN`); a lookup the table does
  not name costs its key alone, `11` a limb of `len` more (`preimageInN_price_le_absent`);
* the values' bound is kept by every phase (`vals_fwdIndexD`, `vals_transcriptIndexN`), so
  **`transcript_price_le`**: `fwdIndexD` then `transcriptIndexN` on `N` queries cost at most
  `1183836·N + 1094926`, and `preimageInN_transcriptIndexN_price_le` bounds a lookup after them.

A list function of the byte strings (`take`, `drop`, `++`, `reverse`, `replicate`, `beq`, `modify`)
costs at most `listM n` on `n` elements; a block's bytes and their unpadding are priced through
them (`blockBytes_price_le`, `unpad_price_le`).
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Auto
open LeanVM.Cost (PrimitiveOperation)
open LeanVM.Machine (Op limbs)

public section

/-! ## Primitives on keys and values -/

set_option exponentiation.threshold 2048 in
theorem limbs_le_27 {x : ℕ} (h : x < 2 ^ 1728) : limbs x ≤ 27 :=
  (LeanVM.Cost.limbs_le_iff (by omega)).2 h

set_option exponentiation.threshold 2048 in
theorem opBody_le_big {o : PrimitiveOperation} {a b : ℕ} (ha : a < 2 ^ 1728) (hb : b < 2 ^ 1728)
    (ho : o = .bitwiseAnd ∨ o = .bitwiseXor ∨ o = .bitwiseOr ∨ o = .equal ∨ o = .lessThan ∨
      o = .truncatedSubtract ∨ o = .shiftRight) : opBody o a b ≤ 81 := by
  have hx : a ^^^ b < 2 ^ 1728 := Nat.xor_lt_two_pow ha hb
  have hn : a &&& b < 2 ^ 1728 := lt_of_le_of_lt Nat.and_le_left ha
  have h1 := limbs_le_27 ha
  have h2 := limbs_le_27 hb
  have h3 := limbs_le_27 hx
  have h4 := limbs_le_27 hn
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [opBody, Op.price, Op.eval]; omega
  · simp only [opBody, Op.price, Op.eval]; omega
  · have := limbs_le_27 (Nat.xor_lt_two_pow hx hn)
    simp only [opBody, Op.price, Op.eval]; omega
  · simp only [opBody, Op.price, Op.eval]; omega
  · simp only [opBody, Op.price]; omega
  · have := limbs_le_27 (lt_of_le_of_lt (Nat.sub_le a b) ha)
    simp only [opBody, Op.price, Op.eval]; omega
  · have := limbs_le_27 (lt_of_le_of_lt (Nat.shiftRight_le a b) ha)
    simp only [opBody, Op.price, Op.eval]; omega

theorem op_le_big {o : PrimitiveOperation} {a b : ℕ} (ha : a < 2 ^ 1728) (hb : b < 2 ^ 1728)
    (ho : o = .bitwiseAnd ∨ o = .bitwiseXor ∨ o = .bitwiseOr ∨ o = .equal ∨ o = .lessThan ∨
      o = .truncatedSubtract ∨ o = .shiftRight) : op o a b ≤ big := by
  have := opBody_le_big ha hb ho
  unfold op big
  omega

theorem op_add_le_big {a b : ℕ} (h : a + b < 2 ^ 1728) : op .add a b ≤ big := by
  have := limbs_le_27 h
  have := limbs_le_27 (x := a) (by omega)
  have := limbs_le_27 (x := b) (by omega)
  simp only [op, opBody, Op.price, Op.eval, big]
  omega

theorem op_shl_le_big {a b : ℕ} (ha : a < 2 ^ 1728) (hb : b < 2 ^ 1728)
    (h : a <<< b < 2 ^ 1728) : op .shiftLeft a b ≤ big := by
  have := limbs_le_27 h
  have := limbs_le_27 ha
  have := limbs_le_27 hb
  simp only [op, opBody, Op.price, Op.eval, big]
  omega

theorem op_mul_le_big {a b : ℕ} (hl : limbs a * limbs b ≤ 81) (h : a * b < 2 ^ 1728) :
    op .multiply a b ≤ big := by
  have := limbs_le_27 h
  simp only [op, opBody, Op.price, Op.eval, big]
  omega

theorem op_shl_le_word128 {a b : ℕ} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128)
    (hr : a <<< b < 2 ^ 128) : op .shiftLeft a b ≤ word :=
  Price.op_le_word (Price.opPrice_le_four (o := .shiftLeft) ha hb (by simpa only [Op.eval]))

theorem word_le_big : word ≤ big := by unfold word big; omega

end

end LeanVM.Ram.Price.Ext

open Lean Meta Elab Tactic in
/-- The applications of `c` to `n` arguments in `e` with no bound variable. -/
meta partial def LeanVM.Ram.Price.Ext.trAppsOf (c : Name) (n : ℕ) (e : Expr) (acc : Array Expr) :
    Array Expr :=
  let acc := if e.isAppOfArity c n && !e.hasLooseBVars && !acc.contains e then acc.push e else acc
  match e with
  | .app f a => trAppsOf c n a (trAppsOf c n f acc)
  | .lam _ t b _ | .forallE _ t b _ => trAppsOf c n b (trAppsOf c n t acc)
  | .letE _ t v b _ => trAppsOf c n b (trAppsOf c n v (trAppsOf c n t acc))
  | .mdata _ b | .proj _ _ b => trAppsOf c n b acc
  | _ => acc

/-- A number below `2^1728` (or `2^64`): `omega`, through a shift. -/
macro "small" : tactic => `(tactic| first
  | omega
  | (rw [Nat.shiftLeft_eq]; omega)
  | with_reducible exact lt_of_le_of_lt (Nat.shiftRight_le _ _) (by omega)
  | with_reducible exact
      lt_of_le_of_lt Nat.and_le_left (lt_of_le_of_lt (Nat.shiftRight_le _ _) (by omega)))

open Lean Meta Elab Tactic in
/-- Runs `tac`, keeping its effect only if it succeeds with no error logged. -/
meta def LeanVM.Ram.Price.Ext.tryClean (tac : TacticM Unit) : TacticM Bool := do
  let s ← saveState
  let old := (← getThe Core.State).messages
  modifyThe Core.State fun st ↦ { st with messages := {} }
  let ok ← tryCatchRuntimeEx
    (do Term.withoutErrToSorry tac; pure !(← getThe Core.State).messages.hasErrors)
    fun _ ↦ pure false
  if ok then
    modifyThe Core.State fun st ↦ { st with messages := old ++ st.messages }
  else
    s.restore
    modifyThe Core.State fun st ↦ { st with messages := old }
  return ok

open Lean Meta Elab Tactic in
/-- `bound_big`: for every scalar primitive `op o a b` of the goal, `op o a b ≤ word` where its
operands are words, else `op o a b ≤ big`, the bounds by `small` from the context. -/
elab "bound_big" : tactic => withMainContext do
  let ops := LeanVM.Ram.Price.Ext.trAppsOf ``LeanVM.Ram.Price.op 3
    (← instantiateMVars (← getMainTarget)) #[]
  for e in ops do
    let known ← (← getLCtx).anyM fun d ↦ do
      let t ← instantiateMVars d.type
      return t.isAppOfArity ``LE.le 4 && t.getAppArgs[2]! == e
    if known then continue
    let stx ← Term.exprToSyntax e
    let o := e.getAppArgs[0]!.constName?
    let shl := o == some ``LeanVM.Cost.PrimitiveOperation.shiftLeft
    let word ← if shl then
        `(tactic| have : $stx ≤ LeanVM.Ram.Price.word :=
          LeanVM.Ram.Price.Ext.op_shl_le_word' (by omega) (by omega) (by small))
      else
        `(tactic| have : $stx ≤ LeanVM.Ram.Price.word :=
          LeanVM.Ram.Price.Ext.op_le_word' (by omega) (by omega) (by decide))
    if ← LeanVM.Ram.Price.Ext.tryClean (evalTactic word) then continue
    let big ← if shl then
        `(tactic| have : $stx ≤ LeanVM.Ram.Price.Ext.big :=
          LeanVM.Ram.Price.Ext.op_shl_le_big (by small) (by small) (by small))
      else if o == some ``LeanVM.Cost.PrimitiveOperation.add then
        `(tactic| have : $stx ≤ LeanVM.Ram.Price.Ext.big :=
          LeanVM.Ram.Price.Ext.op_add_le_big (by small))
      else
        `(tactic| have : $stx ≤ LeanVM.Ram.Price.Ext.big :=
          LeanVM.Ram.Price.Ext.op_le_big (by small) (by small) (by simp))
    unless ← LeanVM.Ram.Price.Ext.tryClean (evalTactic big) do
      throwError "bound_big: no bound for{indentExpr e}"

open Lean Meta Elab Tactic in
/-- `inst_gets h`: `h k` for every dictionary read `d.get k` of the goal. -/
elab "inst_gets " h:term : tactic => withMainContext do
  let gets := LeanVM.Ram.Price.Ext.trAppsOf ``LeanVM.Ram.Dict.get 2
    (← instantiateMVars (← getMainTarget)) #[]
  for e in gets do
    let k ← Term.exprToSyntax e.appArg!
    discard <| LeanVM.Ram.Price.Ext.tryClean (evalTactic (← `(tactic| have := $h $k)))

open Lean Meta Elab Tactic in
/-- `bound_with t`, `t : f xs ≤ c` with its arguments implicit: `t` at every application of `f`
of the goal, its side conditions by its own tactics. -/
elab "bound_with " t:term : tactic => withMainContext do
  let s ← saveState
  let ty ← instantiateMVars (← inferType (← Term.elabTerm t none))
  s.restore
  let some (_, lhs, _) := ty.le? | throwError "bound_with: not a bound{indentExpr ty}"
  let some f := lhs.getAppFn.constName? | throwError "bound_with: no head{indentExpr lhs}"
  let apps := LeanVM.Ram.Price.Ext.trAppsOf f lhs.getAppNumArgs
    (← instantiateMVars (← getMainTarget)) #[]
  for e in apps do
    let stx ← Term.exprToSyntax e
    unless ← LeanVM.Ram.Price.Ext.tryClean (evalTactic (← `(tactic| have := ($t : $stx ≤ _)))) do
      throwError "bound_with: no bound for{indentExpr e}"

/-- The constructs' prices and the list models as numerals. -/
macro "list_norm" : tactic => `(tactic| simp only [LeanVM.Ram.Price.Ext.listM,
  LeanVM.Ram.Price.Ext.cell, LeanVM.Ram.Price.Ext.dropWhileM, LeanVM.Ram.Price.Ext.modHeadM,
  LeanVM.Ram.Price.Ext.modifyM, LeanVM.Ram.Price.word, LeanVM.Ram.Price.fetch,
  LeanVM.Ram.Price.put, LeanVM.Ram.Price.leaf, LeanVM.Ram.Price.ctor, LeanVM.Ram.Price.closure,
  LeanVM.Ram.Price.field, LeanVM.Ram.Price.letIn, LeanVM.Ram.Price.fields, LeanVM.Ram.Price.case,
  LeanVM.Ram.Price.call, LeanVM.Ram.Price.body, LeanVM.Ram.Price.capture,
  LeanVM.Ram.Price.apply, LeanVM.Ram.A] at *)

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Auto
open LeanVM.Cost (PrimitiveOperation)
open LeanVM.Machine (Op limbs)
open LeanVM.Semantics LeanVM.Protocol LeanVM.Extraction.AS.Direct
open LeanVM.Protocol.KeccakHash (rate)

@[expose] public section

/-! ## Keys -/

set_option exponentiation.threshold 2048 in
theorem packState_lt' (s : KeccakState) : packState s < 2 ^ 1600 := by
  have := packLanes_lt s.toList
  simpa [packState] using this

theorem packLanes_digest_lt (dg : Digest256) : packLanes dg.toList < 2 ^ 256 := by
  have := packLanes_lt dg.toList
  simpa using this

theorem tagKey_lt' {t k : ℕ} (ht : t < 256) (hk : k < 2 ^ 1700) : tagKey t k < 2 ^ 1710 := by
  rw [tagKey_eq ht]
  omega

theorem dget_le {t k : ℕ} (ht : t < 256) (hk : k < 2 ^ 1700) : dictGet (tagKey t k) ≤ dgetT :=
  dictGetT_le (limbs_le_27 (by have := tagKey_lt' ht hk; omega))

theorem dset_le {t k : ℕ} (ht : t < 256) (hk : k < 2 ^ 1700) : dictSet (tagKey t k) ≤ dsetT :=
  dictSetT_le (limbs_le_27 (by have := tagKey_lt' ht hk; omega))

set_option exponentiation.threshold 2048 in
theorem packLanes_price_le' : ∀ l : List UInt64, l.length ≤ 25 →
    packLanes.c0.price l ≤ packLanesM l.length
  | [], _ => by rw [packLanes.c0.price_eq]; simp [packLanesM]
  | x :: l, h => by
    have ih := packLanes_price_le' l (by simp at h; omega)
    have hp := packLanes_lt l
    have hl : l.length ≤ 24 := by simp at h; omega
    have hp' : packLanes l < 2 ^ 1536 :=
      lt_of_lt_of_le hp (Nat.pow_le_pow_right (by omega) (by omega))
    have hm : op .multiply (2 ^ 64) (packLanes l) ≤ big := by
      refine op_mul_le_big ?_ (by omega)
      have h1 : limbs (2 ^ 64) ≤ 2 := (LeanVM.Cost.limbs_le_iff (by omega)).2 (by norm_num)
      have h2 : limbs (packLanes l) ≤ 24 := (LeanVM.Cost.limbs_le_iff (by omega)).2 hp'
      nlinarith
    have hs : op .shiftLeft 1 64 ≤ word := op_shl_le_word128 (by norm_num) (by norm_num)
      (by norm_num)
    have ha : op .add x.toNat (2 ^ 64 * packLanes l) ≤ big :=
      op_add_le_big (by have := x.toNat_lt; omega)
    rewrite [packLanes.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, packLanesM]
    omega

theorem packLanes_state_le (s : KeccakState) : packLanes.c0.price s.toList ≤ packLanesM 25 := by
  simpa using packLanes_price_le' s.toList (by simp)

theorem packLanes_digest_le (dg : Digest256) : packLanes.c0.price dg.toList ≤ packLanesM 4 := by
  simpa using packLanes_price_le' dg.toList (by simp)

theorem tagKey_price_le {t k : ℕ} (ht : t < 256) (hk : k < 2 ^ 1700) :
    tagKey.c0.price t k ≤ tagKeyM := by
  rewrite [tagKey.c0.price_eq]
  bound_big
  unfold tagKeyM
  omega

theorem capKey_lt (s : KeccakState) : capKey s < 2 ^ 1600 :=
  lt_of_le_of_lt (Nat.shiftRight_le _ _) (packState_lt' s)

theorem capKey_price_le (s : KeccakState) : capKey.c0.price s ≤ capKeyM := by
  have := packLanes_state_le s
  have := packState_lt' s
  rewrite [capKey.c0.price_eq]
  bound_big
  unfold capKeyM packStateM
  omega

set_option exponentiation.threshold 2048 in
theorem digestKey_lt (dg : Digest256) {len : ℕ} (hl : len < 2 ^ 64) : digestKey dg len < 2 ^ 1700 := by
  unfold digestKey
  have := packLanes_digest_lt dg
  have h : len <<< (64 * 4) < 2 ^ 1700 := by rw [Nat.shiftLeft_eq]; omega
  exact Nat.or_lt_two_pow h (by omega)

theorem digestKey_price_le (dg : Digest256) {len : ℕ} (hl : len < 2 ^ 64) :
    digestKey.c0.price dg len ≤ digestKeyM := by
  have := packLanes_digest_le dg
  have := packLanes_digest_lt dg
  have : len <<< (64 * 4) < 2 ^ 1700 := by rw [Nat.shiftLeft_eq]; omega
  rewrite [digestKey.c0.price_eq]
  bound_big
  unfold digestKeyM
  generalize packLanesM 4 = P at *
  omega

theorem nodeKey_lt {j f : ℕ} (hj : j < 2 ^ 1650) (hf : f < 4) : nodeKey j f < 2 ^ 1710 := by
  unfold nodeKey
  have := tagKey_lt' (t := tagNode) (by decide) (k := 4 * j + f) (by omega)
  omega

theorem nodeKey_price_le {j f : ℕ} (hj : j < 2 ^ 1650) (hf : f < 4) :
    nodeKey.c0.price j f ≤ nodeKeyTM := by
  have := tagKey_price_le (t := tagNode) (by decide) (k := 4 * j + f) (by omega)
  have hm : op .multiply 4 j ≤ big := by
    refine op_mul_le_big ?_ (by omega)
    have h1 : limbs 4 = 1 := LeanVM.Cost.limbs_of_lt (by norm_num)
    have h2 := limbs_le_27 (x := j) (by omega)
    rw [h1]
    omega
  rewrite [nodeKey.c0.price_eq]
  bound_big
  unfold nodeKeyTM
  omega

theorem dget_node {j f : ℕ} (hj : j < 2 ^ 1650) (hf : f < 4) : dictGet (nodeKey j f) ≤ dgetT :=
  dictGetT_le (limbs_le_27 (by have := nodeKey_lt hj hf; omega))

theorem dset_node {j f : ℕ} (hj : j < 2 ^ 1650) (hf : f < 4) : dictSet (nodeKey j f) ≤ dsetT :=
  dictSetT_le (limbs_le_27 (by have := nodeKey_lt hj hf; omega))

/-! ## Values -/

theorem laneOf_price_le {n i : ℕ} (hn : n < 2 ^ 1728) (hi : i < 25) :
    laneOf.c0.price n i ≤ laneOfM := by
  rewrite [laneOf.c0.price_eq]
  bound_big
  unfold laneOfM
  omega

theorem unpackState_price_le' {n : ℕ} (hn : n < 2 ^ 1728) :
    unpackState.c0.price n ≤ unpackStateM := by
  have h := ofFnFrom_le_const (n := 25) (by norm_num) (fun i ↦ laneOf n ↑i)
    (fun i ↦ unpackState.c0.lam0.price n i + capture 1) (c := laneOfM + call 2 + body)
    fun i ↦ by
      rewrite [unpackState.c0.lam0.price_eq]
      have := laneOf_price_le hn i.isLt
      unfold room
      simp only [Price.capture, Price.fields, cap]
      omega
  rewrite [unpackState.c0.price_eq, length_ofFnFrom']
  unfold unpackStateM ofFn loop stop last at *
  simp only [Price.closure, cap] at *
  omega

/-! ## The dictionary's values -/

/-- Every value of the dictionary at most `2^1600 + m`: a packed state, a mark, a path's index or
its length (at most `m`). -/
def Vals (d : Dict) (m : ℕ) : Prop := ∀ k, d.get k ≤ 2 ^ 1600 + m

theorem Vals.set {d : Dict} {m : ℕ} (h : Vals d m) {v : ℕ} (hv : v ≤ 2 ^ 1600 + m) (k : ℕ) :
    Vals (d.set k v) m := fun j ↦ by
  rw [Dict.get_set]
  split
  · exact hv
  · exact h j

theorem vals_empty : Vals Dict.empty 0 := fun k ↦ (Dict.get_empty k).trans_le (Nat.zero_le _)

theorem Vals.mono {d : Dict} {m m' : ℕ} (h : Vals d m) (hm : m ≤ m') : Vals d m' :=
  fun k ↦ (h k).trans (by omega)

theorem Vals.lt {d : Dict} {m : ℕ} (h : Vals d m) (hm : m < 2 ^ 1600) (k : ℕ) :
    d.get k < 2 ^ 1601 := by
  have := h k
  omega

/-! ## Paths -/

theorem nodeD_price_le {d : Dict} {j : ℕ} (hd : ∀ k, d.get k < 2 ^ 1601) (hj : j < 2 ^ 1650) :
    nodeD.c0.price d j ≤ nodeDTM := by
  have k0 := nodeKey_price_le hj (f := 0) (by omega)
  have k1 := nodeKey_price_le hj (f := 1) (by omega)
  have k2 := nodeKey_price_le hj (f := 2) (by omega)
  have k3 := nodeKey_price_le hj (f := 3) (by omega)
  have g0 := dget_node hj (f := 0) (by omega)
  have g1 := dget_node hj (f := 1) (by omega)
  have g2 := dget_node hj (f := 2) (by omega)
  have g3 := dget_node hj (f := 3) (by omega)
  have u0 := unpackState_price_le' (n := d.get (nodeKey j 0)) (by have := hd (nodeKey j 0); omega)
  have u1 := unpackState_price_le' (n := d.get (nodeKey j 1)) (by have := hd (nodeKey j 1); omega)
  rewrite [nodeD.c0.price_eq]
  unfold nodeDTM
  omega

theorem writeNode_price_le {d : Dict} {j : ℕ} (hj : j < 2 ^ 1650) {out inp parent len : ℕ} :
    writeNode.c0.price d j out inp parent len ≤ writeNodeTM := by
  have k0 := nodeKey_price_le hj (f := 0) (by omega)
  have k1 := nodeKey_price_le hj (f := 1) (by omega)
  have k2 := nodeKey_price_le hj (f := 2) (by omega)
  have k3 := nodeKey_price_le hj (f := 3) (by omega)
  have s0 := dset_node hj (f := 0) (by omega)
  have s1 := dset_node hj (f := 1) (by omega)
  have s2 := dset_node hj (f := 2) (by omega)
  have s3 := dset_node hj (f := 3) (by omega)
  rewrite [writeNode.c0.price_eq]
  unfold writeNodeTM
  omega

theorem root_price_le : Node.root.c0.price ≤ rootTM := by
  rewrite [Node.root.c0.price_eq]
  unfold rootTM
  omega

/-! ## The first forward answers -/

theorem fwdStepD_price_le {d : Dict} (hd : ∀ k, d.get k < 2 ^ 1601)
    (q : Common.PermutationQuery KeccakState × KeccakState) :
    fwdStepD.c0.price d q ≤ fwdStepDM := by
  obtain ⟨q, y⟩ := q
  rewrite [fwdStepD.c0.price_mk]
  cases q with
  | inverse x =>
    dsimp only
    unfold fwdStepDM
    omega
  | forward x =>
    dsimp only
    have := packLanes_state_le x
    have := packLanes_state_le y
    have := packState_lt' x
    have := packState_lt' y
    have := tagKey_price_le (t := tagFwd) (by decide) (k := packState x) (by omega)
    have := dget_le (t := tagFwd) (by decide) (k := packState x) (by omega)
    have := dset_le (t := tagFwd) (by decide) (k := packState x) (by omega)
    inst_gets hd
    bound_big
    unfold fwdStepDM keyM packStateM
    generalize packLanesM 25 = P at *
    split_ifs <;> omega

theorem vals_fwdStepD {d : Dict} {m : ℕ} (h : Vals d m)
    (q : Common.PermutationQuery KeccakState × KeccakState) : Vals (fwdStepD d q) m := by
  obtain ⟨q, y⟩ := q
  cases q with
  | inverse x => exact h
  | forward x =>
    simp only [fwdStepD]
    split
    · exact h.set (by have := packState_lt' y; omega) _
    · exact h

theorem vals_fwdIndexD {m : ℕ} : ∀ (qs : List (Common.PermutationQuery KeccakState ×
    KeccakState)) {d : Dict}, Vals d m → Vals (fwdIndexD qs d) m
  | [], _, h => h
  | q :: qs, _, h => vals_fwdIndexD qs (vals_fwdStepD h q)

/-- **The first forward answers' price.** -/
theorem fwdIndexD_price_le {m : ℕ} (hm : m < 2 ^ 1600) :
    ∀ (qs : List (Common.PermutationQuery KeccakState × KeccakState)) {d : Dict}, Vals d m →
      LeanVM.Ram.Extractor.fwdIndexDC.price qs d ≤ fwdIndexDM qs.length
  | [], d, _ => by
    rewrite [LeanVM.Ram.Extractor.fwdIndexDC.price_eq]
    simp only [fwdIndexDM, List.length_nil]
    omega
  | q :: qs, d, h => by
    have ih := fwdIndexD_price_le hm qs (vals_fwdStepD h q)
    have := fwdStepD_price_le (h.lt hm) q
    rewrite [LeanVM.Ram.Extractor.fwdIndexDC.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, fwdIndexDM]
    omega

/-! ## The replay -/

theorem get_set_lt {d : Dict} {B : ℕ} (hd : ∀ k, d.get k < B) {v : ℕ} (hv : v < B) (k j : ℕ) :
    (d.set k v).get j < B := by
  rw [Dict.get_set]
  split
  · exact hv
  · exact hd j

theorem replayStepN_price_le {d : Dict} {n : ℕ} (hd : ∀ k, d.get k < 2 ^ 1601) (hn : n < 2 ^ 1600)
    (q : Common.PermutationQuery KeccakState × KeccakState) :
    replayStepN.c0.price d n q ≤ replayStepNM := by
  obtain ⟨q, y⟩ := q
  have := packLanes_state_le y
  have := packState_lt' y
  have := word_le_big
  rewrite [replayStepN.c0.price_mk]
  cases q with
  | inverse x =>
    dsimp only
    have := packLanes_state_le x
    have := packState_lt' x
    have := tagKey_price_le (t := tagOut) (by decide) (k := packState x) (by omega)
    have := tagKey_price_le (t := tagIn) (by decide) (k := packState y) (by omega)
    have := dget_le (t := tagOut) (by decide) (k := packState x) (by omega)
    have := dset_le (t := tagIn) (by decide) (k := packState y) (by omega)
    have := dset_le (t := tagOut) (by decide) (k := packState x) (by omega)
    inst_gets hd
    bound_big
    unfold replayStepNM keyM packStateM
    generalize packLanesM 25 = P at *
    split_ifs <;> omega
  | forward x =>
    dsimp only
    have := packLanes_state_le x
    have := packState_lt' x
    have := capKey_lt x
    have := capKey_lt y
    have := capKey_price_le x
    have := capKey_price_le y
    have := tagKey_price_le (t := tagIn) (by decide) (k := packState x) (by omega)
    have := tagKey_price_le (t := tagOut) (by decide) (k := packState y) (by omega)
    have := tagKey_price_le (t := tagCap) (by decide) (k := capKey x) (by omega)
    have := tagKey_price_le (t := tagCap) (by decide) (k := capKey y) (by omega)
    have := dget_le (t := tagIn) (by decide) (k := packState x) (by omega)
    have := dget_le (t := tagCap) (by decide) (k := capKey x) (by omega)
    have := dset_le (t := tagIn) (by decide) (k := packState x) (by omega)
    have := dset_le (t := tagOut) (by decide) (k := packState y) (by omega)
    have := dset_le (t := tagCap) (by decide) (k := capKey y) (by omega)
    have hc := hd (tagKey tagCap (capKey x))
    have := nodeKey_price_le (j := d.get (tagKey tagCap (capKey x)) - 1) (f := 3) (by omega)
      (by omega)
    have := dget_node (j := d.get (tagKey tagCap (capKey x)) - 1) (f := 3) (by omega) (by omega)
    have hd2 := get_set_lt (get_set_lt hd (v := 1) (by omega) (tagKey tagIn (packState x)))
      (v := 1) (by omega) (tagKey tagOut (packState y))
    have hr : rate = 136 := rfl
    inst_gets hd
    inst_gets hd2
    bound_with writeNode_price_le (by omega)
    bound_big
    unfold replayStepNM keyM packStateM capTagM
    generalize packLanesM 25 = P at *
    split_ifs <;> omega

theorem vals_writeNode {d : Dict} {m : ℕ} (h : Vals d m) {j out inp parent len : ℕ}
    (ho : out ≤ 2 ^ 1600 + m) (hi : inp ≤ 2 ^ 1600 + m) (hp : parent ≤ 2 ^ 1600 + m)
    (hl : len ≤ 2 ^ 1600 + m) : Vals (writeNode d j out inp parent len) m :=
  (((h.set ho _).set hi _).set hp _).set hl _

theorem vals_replayStepN {d : Dict} {m n : ℕ} (h : Vals d m) (hn : n < 2 ^ 1600)
    (q : Common.PermutationQuery KeccakState × KeccakState) :
    Vals (replayStepN d n q).1 (m + rate) ∧ (replayStepN d n q).2 ≤ n + 1 := by
  have h' := h.mono (m' := m + rate) (by omega)
  have one : (1 : ℕ) ≤ 2 ^ 1600 + (m + rate) := by omega
  obtain ⟨q, y⟩ := q
  cases q with
  | inverse x =>
    simp only [replayStepN]
    split
    · exact ⟨(h'.set one _).set one _, by omega⟩
    · exact ⟨h', by omega⟩
  | forward x =>
    simp only [replayStepN]
    split
    · split
      · exact ⟨(h'.set one _).set one _, by omega⟩
      · refine ⟨vals_writeNode ((((h'.set one _).set one _)).set (by omega) _)
          (by have := packState_lt' y; omega) (by have := packState_lt' x; omega)
          (by have := h (tagKey tagCap (capKey x)); omega) ?_, by omega⟩
        have := ((h.set (v := 1) (by omega) (tagKey tagIn (packState x))).set (v := 1)
          (by omega) (tagKey tagOut (packState y)))
          (nodeKey (d.get (tagKey tagCap (capKey x)) - 1) 3)
        omega
    · exact ⟨h', by omega⟩

/-- The replay's price, from a dictionary of values at most `2^1600 + m`. -/
theorem replayN_price_le : ∀ (T : List (Common.PermutationQuery KeccakState × KeccakState))
    {d : Dict} {m n : ℕ}, Vals d m → m + rate * T.length < 2 ^ 1600 →
      n + T.length < 2 ^ 1600 → replayN.c0.price T d n ≤ replayNM T.length
  | [], d, m, n, _, _, _ => by
    rewrite [replayN.c0.price_eq]
    simp only [replayNM, List.length_nil]
    omega
  | q :: T, d, m, n, h, hm, hn => by
    simp only [List.length_cons, Nat.mul_succ] at hm hn
    obtain ⟨h1, h2⟩ := vals_replayStepN h (n := n) (by omega) q
    have := replayStepN_price_le (n := n) (h.lt (by omega)) (by omega) q
    rewrite [replayN.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, replayNM]
    revert h1 h2
    rcases replayStepN d n q with ⟨d', n'⟩
    intro h1 h2
    have ih := replayN_price_le T (n := n') h1 (by omega) (by simp only at h2; omega)
    dsimp only at ih ⊢
    omega

theorem vals_replayN : ∀ (T : List (Common.PermutationQuery KeccakState × KeccakState))
    {d : Dict} {m n : ℕ}, Vals d m → n + T.length < 2 ^ 1600 →
      Vals (replayN T d n).1 (m + rate * T.length) ∧ (replayN T d n).2 ≤ n + T.length
  | [], _, _, _, h, _ => ⟨by simpa [replayN] using h, by simp [replayN]⟩
  | q :: T, d, m, n, h, hn => by
    simp only [List.length_cons] at hn
    obtain ⟨h1, h2⟩ := vals_replayStepN h (n := n) (by omega) q
    obtain ⟨h3, h4⟩ := vals_replayN T h1 (n := (replayStepN d n q).2) (by omega)
    refine ⟨h3.mono (by simp only [List.length_cons, Nat.mul_succ]; omega), ?_⟩
    simp only [List.length_cons]
    exact h4.trans (by omega)

theorem replayInitN_price_le (d : Dict) : replayInitN.c0.price d ≤ replayInitNM := by
  have := root_price_le
  have := capKey_price_le Node.root.out
  have := capKey_lt Node.root.out
  have := tagKey_price_le (t := tagCap) (by decide) (k := capKey Node.root.out) (by omega)
  have := dset_le (t := tagCap) (by decide) (k := capKey Node.root.out) (by omega)
  rewrite [replayInitN.c0.price_eq]
  unfold replayInitNM
  omega

theorem vals_replayInitN {d : Dict} {m : ℕ} (h : Vals d m) :
    Vals (replayInitN d).1 m ∧ (replayInitN d).2 = 1 :=
  ⟨h.set (by omega) _, rfl⟩

/-! ## Lists -/

theorem listM_mono {a b : ℕ} (h : a ≤ b) : listM a ≤ listM b := by
  unfold listM
  have := Nat.mul_le_mul_right cell h
  omega

theorem length_price_le {α : Type} : ∀ l : List α, l.length < 2 ^ 64 →
    List.length.c0.price l ≤ listM l.length
  | [], _ => by rw [List.length.c0.price_nil]; list_norm; omega
  | x :: l, h => by
    have ih := length_price_le l (by simp at h; omega)
    rewrite [List.length.c0.price_cons]
    simp only [List.length_cons] at h ⊢
    bound_big
    list_norm
    omega

theorem append_price_le {α : Type} : ∀ xs ys : List α,
    List.append.c0.price xs ys ≤ listM xs.length
  | [], _ => by rw [List.append.c0.price_nil]; list_norm; omega
  | x :: xs, ys => by
    have ih := append_price_le xs ys
    rewrite [List.append.c0.price_cons]
    simp only [List.length_cons]
    list_norm
    omega

theorem reverseAux_price_le {α : Type} : ∀ a b : List α,
    List.reverseAux.c0.price a b ≤ listM a.length
  | [], _ => by rw [List.reverseAux.c0.price_nil]; list_norm; omega
  | x :: a, b => by
    have ih := reverseAux_price_le a (x :: b)
    rewrite [List.reverseAux.c0.price_cons]
    simp only [List.length_cons]
    list_norm
    omega

theorem take_price_le {α : Type} : ∀ (n : ℕ) (xs : List α), n < 2 ^ 64 →
    List.take.c0.price n xs ≤ listM n
  | 0, _, _ => by rw [List.take.c0.price_zero]; bound_big; list_norm; omega
  | n + 1, xs, h => by
    rewrite [List.take.c0.price_succ]
    bound_big
    cases xs with
    | nil => dsimp only; list_norm; omega
    | cons x xs =>
      have := take_price_le n xs (by omega)
      dsimp only
      list_norm
      omega

theorem drop_price_le {α : Type} : ∀ (n : ℕ) (xs : List α), n < 2 ^ 64 →
    List.drop.c0.price n xs ≤ listM n
  | 0, _, _ => by rw [List.drop.c0.price_zero]; bound_big; list_norm; omega
  | n + 1, xs, h => by
    rewrite [List.drop.c0.price_succ]
    bound_big
    cases xs with
    | nil => dsimp only; list_norm; omega
    | cons x xs =>
      have := drop_price_le n xs (by omega)
      dsimp only
      list_norm
      omega

theorem replicate_price_le {α : Type} (a : α) : ∀ n : ℕ, n < 2 ^ 64 →
    List.replicate.c0.price n a ≤ listM n
  | 0, _ => by rw [List.replicate.c0.price_zero]; bound_big; list_norm; omega
  | n + 1, h => by
    have := replicate_price_le a n (by omega)
    rewrite [List.replicate.c0.price_succ]
    bound_big
    list_norm
    omega

theorem beq_price_le : ∀ a b : List UInt8, List.beq.c0.price a b ≤ listM b.length
  | [], b => by
    rw [List.beq.c0.price_nil]
    cases b <;> (dsimp only; list_norm; omega)
  | x :: a, b => by
    rewrite [List.beq.c0.price_cons]
    cases b with
    | nil => dsimp only; list_norm; omega
    | cons y b =>
      have := beq_price_le a b
      dsimp only
      simp only [List.length_cons]
      split <;> (list_norm; omega)

theorem dropWhile_price_le {α : Type} (p : α → Bool) (pp : α → ℕ)
    (hp : ∀ x, pp x ≤ word + body) : ∀ a : List α,
    List.dropWhile.c0.price p pp a ≤ dropWhileM a.length
  | [] => by rw [List.dropWhile.c0.price_nil]; list_norm; omega
  | x :: a => by
    have := dropWhile_price_le p pp hp a
    have := hp x
    rewrite [List.dropWhile.c0.price_cons]
    simp only [List.length_cons]
    cases p x <;> (dsimp only; list_norm; omega)

theorem flatten_price_le {α : Type} {w : ℕ} : ∀ a : List (List α), (∀ l ∈ a, l.length ≤ w) →
    List.flatten.c0.price a ≤
      a.length * (call 1 + listM w + call 2 + fields 2 + case + body) + case + body
  | [], _ => by rw [List.flatten.c0.price_nil]; omega
  | l :: a, h => by
    have := flatten_price_le a fun l' hl ↦ h l' (List.mem_cons_of_mem _ hl)
    have := (append_price_le l a.flatten).trans (listM_mono (h l List.mem_cons_self))
    rewrite [List.flatten.c0.price_cons]
    simp only [List.length_cons, Nat.succ_mul]
    omega

theorem modifyHead_price_le {α : Type} (f : α → α) (pf : α → ℕ) (hp : ∀ x, pf x ≤ word + body)
    (a : List α) : List.modifyHead.c0.price f pf a ≤ modHeadM := by
  cases a with
  | nil => rw [List.modifyHead.c0.price_nil]; list_norm; omega
  | cons x a =>
    have := hp x
    rw [List.modifyHead.c0.price_cons]
    list_norm
    omega

theorem modifyTailIdx_price_le {α : Type} (f : List α → List α) (pf : List α → ℕ) {c : ℕ}
    (hp : ∀ l, pf l ≤ c) : ∀ (n : ℕ) (a : List α), n < 2 ^ 64 →
    List.modifyTailIdx.go.c0.price f pf n a ≤ listM n + c + apply 1
  | 0, a, _ => by
    have := hp a
    rw [List.modifyTailIdx.go.c0.price_zero]
    bound_big
    list_norm
    omega
  | n + 1, a, h => by
    rewrite [List.modifyTailIdx.go.c0.price_succ]
    bound_big
    cases a with
    | nil => dsimp only; list_norm; omega
    | cons x a =>
      have := modifyTailIdx_price_le f pf hp n a (by omega)
      dsimp only
      list_norm
      omega

/-- `List.map`, the element `x ∈ l` costing at most `c`. -/
theorem map_mem_le {α β : Type} (f : α → β) (pf : α → ℕ) {c : ℕ} : ∀ l : List α,
    (∀ x ∈ l, pf x ≤ c + room) → List.map.c0.price f pf l ≤ l.length * (c + step) + (case + body)
  | [], _ => by rw [List.map.c0.price_nil]; simp
  | x :: l, h => by
    have := map_mem_le f pf l fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    rw [List.map.c0.price_cons, List.length_cons, Nat.succ_mul]
    generalize hcs : c + step = cs at *
    unfold step lam at hcs
    unfold room at hx
    simp only [Price.apply, Price.capture, Price.fields, Price.call, Price.word, Price.fetch,
      Price.put, cap, A] at hcs hx ⊢
    omega

/-! ## A block's bytes and their unpadding -/

theorem wordBytes_price_le' (w : UInt64) :
    LeanVM.Protocol.KeccakHash.wordBytes.c0.price w ≤ wordBytesTM := by
  have h1 := rangeLoop_le' (n := 8) (by norm_num) []
  have h2 := map_mem_le (fun k ↦ (w >>> (8 * k).toUInt64).toUInt8)
    (fun k ↦ LeanVM.Protocol.KeccakHash.wordBytes.c0.lam0.price w k + capture 1)
    (c := 5 * word + body) (List.range 8) fun k hk ↦ by
      have := List.mem_range.mp hk
      rw [LeanVM.Protocol.KeccakHash.wordBytes.c0.lam0.price_eq]
      bound_big
      unfold room
      list_norm
      omega
  rewrite [LeanVM.Protocol.KeccakHash.wordBytes.c0.price_eq]
  simp only [List.length_range] at h2
  unfold wordBytesTM last at *
  simp only [Price.closure, cap] at *
  omega

theorem length_wordBytes (w : UInt64) : (LeanVM.Protocol.KeccakHash.wordBytes w).length = 8 := by
  simp [LeanVM.Protocol.KeccakHash.wordBytes]

theorem blockBytes_price_le (s x : KeccakState) :
    LeanVM.Extraction.Fast.blockBytes.c0.price s x ≤ blockBytesTM := by
  have h1 := rangeLoop_le' (n := 17) (by norm_num) []
  have h2 := map_mem_le (fun i ↦ LeanVM.Protocol.KeccakHash.wordBytes
      (LeanVM.Semantics.Keccak.lane s i ^^^ LeanVM.Semantics.Keccak.lane x i))
    (fun i ↦ LeanVM.Extraction.Fast.blockBytes.c0.lam0.price s x i + capture 2)
    (c := 2 * arrGet + word + wordBytesTM + call 1 + body) (List.range 17) fun i _ ↦ by
      rw [LeanVM.Extraction.Fast.blockBytes.c0.lam0.price_eq]
      have := wordBytes_price_le' (LeanVM.Semantics.Keccak.lane s i ^^^
        LeanVM.Semantics.Keccak.lane x i)
      unfold room
      list_norm
      omega
  have h3 := flatten_price_le (w := 8) ((List.range 17).map fun i ↦
      LeanVM.Protocol.KeccakHash.wordBytes
        (LeanVM.Semantics.Keccak.lane s i ^^^ LeanVM.Semantics.Keccak.lane x i))
    fun l hl ↦ by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hl
      rw [length_wordBytes]
  rewrite [LeanVM.Extraction.Fast.blockBytes.c0.price_eq]
  simp only [List.length_range, List.length_map] at h2 h3
  unfold blockBytesTM last at *
  simp only [Price.closure, cap] at *
  omega

theorem length_dropWhile_le {α : Type} (p : α → Bool) : ∀ l : List α,
    (l.dropWhile p).length ≤ l.length
  | [] => le_rfl
  | x :: l => by
    rw [List.dropWhile_cons]
    split
    · exact (length_dropWhile_le p l).trans (Nat.le_succ _)
    · exact le_rfl

theorem length_stripPad_le (bs : List UInt8) : (Common.stripPad bs).length ≤ bs.length := by
  unfold Common.stripPad
  have hl : bs.reverse.length = bs.length := List.length_reverse
  split <;> rename_i h <;> rw [h] at hl <;> simp at hl ⊢
  · omega
  · have := length_dropWhile_le (· = (0 : UInt8)) ‹List UInt8›
    omega

theorem stripPad_price_le {bs : List UInt8} (h : bs.length ≤ rate) :
    Common.stripPad.c0.price bs ≤ stripM := by
  have hr : rate = 136 := rfl
  have h1 := (reverseAux_price_le bs []).trans (listM_mono h)
  rewrite [Common.stripPad.c0.price_eq]
  have hl : bs.reverse.length = bs.length := List.length_reverse
  generalize bs.reverse = r at hl
  cases r with
  | nil => dsimp only; unfold stripM; list_norm; omega
  | cons b t =>
    dsimp only
    simp only [List.length_cons] at hl
    have h2 := (reverseAux_price_le t []).trans (listM_mono (b := rate) (by omega))
    have h3 := (dropWhile_price_le (fun x ↦ decide (x = 0))
      (fun x ↦ Common.stripPad.c0.lam0.price x + capture 0)
      (fun x ↦ by rw [Common.stripPad.c0.lam0.price_eq]; list_norm; omega) t)
    have h4 : dropWhileM t.length ≤ dropWhileM rate := by
      unfold dropWhileM
      have := Nat.mul_le_mul_right (word + body + apply 1 + cell) (show t.length ≤ rate by omega)
      omega
    have h5 := drop_price_le 1 (List.dropWhile (fun x ↦ decide (x = 0)) t) (by norm_num)
    have h6 := (reverseAux_price_le (List.drop 1 (List.dropWhile (fun x ↦ decide (x = 0)) t))
      []).trans (listM_mono (b := rate) (by
        have := length_dropWhile_le (fun x ↦ decide (x = (0 : UInt8))) t
        simp only [List.length_drop]
        omega))
    unfold stripM
    split <;> (list_norm; omega)

theorem padBlock_price_le' {r : List UInt8} (h : r.length ≤ rate) :
    LeanVM.Protocol.KeccakHash.padBlock.c0.price r ≤ padBlockTM := by
  have hr : rate = 136 := rfl
  have h1 := (length_price_le r (by omega)).trans (listM_mono h)
  have h2 := (replicate_price_le (0 : UInt8) (rate - r.length) (by omega)).trans
    (listM_mono (b := rate) (by omega))
  have h3 := (append_price_le r (List.replicate (rate - r.length) 0)).trans (listM_mono h)
  have hm : ∀ (g : UInt8 → UInt8) (pg : List UInt8 → ℕ), (∀ l, pg l ≤ closure 0 + modHeadM +
      call 2 + body) → ∀ n (a : List UInt8), n ≤ rate →
      List.modifyTailIdx.go.c0.price (List.modifyHead g) pg n a ≤ modifyM rate := by
    intro g pg hg n a hn
    have := modifyTailIdx_price_le (List.modifyHead g) pg hg n a (by omega)
    have := listM_mono (a := n) (b := rate) hn
    unfold modifyM
    omega
  have h4 := hm (fun x ↦ x ^^^ LeanVM.Protocol.KeccakHash.padFirst)
    (fun a ↦ LeanVM.Protocol.KeccakHash.padBlock.c0.lam1.price a + capture 0)
    (fun l ↦ by
      rw [LeanVM.Protocol.KeccakHash.padBlock.c0.lam1.price_eq]
      have := modifyHead_price_le (fun x ↦ x ^^^ LeanVM.Protocol.KeccakHash.padFirst)
        (fun x ↦ LeanVM.Protocol.KeccakHash.padBlock.c0.lam1.lam0.price x + capture 0) (fun x ↦ by
          rw [LeanVM.Protocol.KeccakHash.padBlock.c0.lam1.lam0.price_eq]; list_norm; omega) l
      list_norm
      omega) r.length (r ++ List.replicate (rate - r.length) 0) h
  have h5 := hm (fun x ↦ x ^^^ LeanVM.Protocol.KeccakHash.padLast)
    (fun a ↦ LeanVM.Protocol.KeccakHash.padBlock.c0.lam0.price a + capture 0)
    (fun l ↦ by
      rw [LeanVM.Protocol.KeccakHash.padBlock.c0.lam0.price_eq]
      have := modifyHead_price_le (fun x ↦ x ^^^ LeanVM.Protocol.KeccakHash.padLast)
        (fun x ↦ LeanVM.Protocol.KeccakHash.padBlock.c0.lam0.lam0.price x + capture 0) (fun x ↦ by
          rw [LeanVM.Protocol.KeccakHash.padBlock.c0.lam0.lam0.price_eq]; list_norm; omega) l
      list_norm
      omega) (rate - 1) ((r ++ List.replicate (rate - r.length) 0).modify r.length
        fun x ↦ x ^^^ LeanVM.Protocol.KeccakHash.padFirst) (by omega)
  rewrite [LeanVM.Protocol.KeccakHash.padBlock.c0.price_eq]
  bound_big
  unfold padBlockTM
  generalize modifyM rate = M at *
  list_norm
  omega

theorem keccakPadded_price_le {m : List UInt8} (h : m.length ≤ rate) :
    LeanVM.keccakPadded.c0.price m ≤ paddedM := by
  have hr : rate = 136 := rfl
  have hq : rate * (m.length / rate) ≤ m.length := Nat.mul_div_le _ _
  have hq1 : m.length / rate < 2 := by rw [hr]; omega
  have h1 := (length_price_le m (by omega)).trans (listM_mono h)
  have h2 := (take_price_le (rate * (m.length / rate)) m (by omega)).trans
    (listM_mono (b := rate) (by omega))
  have h3 := (drop_price_le (rate * (m.length / rate)) m (by omega)).trans
    (listM_mono (b := rate) (by omega))
  have h4 := padBlock_price_le' (r := m.drop (rate * (m.length / rate))) (by simp; omega)
  have h5 := (append_price_le (m.take (rate * (m.length / rate)))
    (LeanVM.Protocol.KeccakHash.padBlock (m.drop (rate * (m.length / rate))))).trans
    (listM_mono (b := rate) (by simp; omega))
  rewrite [LeanVM.keccakPadded.c0.price_eq]
  bound_big
  unfold paddedM
  generalize padBlockTM = B at *
  list_norm
  omega

theorem unpad_price_le {bs : List UInt8} (h : bs.length ≤ rate) :
    LeanVM.Extraction.Fast.keccakUnpaddedFast.c0.price bs ≤ unpadM := by
  have h1 := stripPad_price_le h
  have h2 := keccakPadded_price_le ((length_stripPad_le bs).trans h)
  have h3 := (beq_price_le (LeanVM.keccakPadded (Common.stripPad bs)) bs).trans (listM_mono h)
  rewrite [LeanVM.Extraction.Fast.keccakUnpaddedFast.c0.price_eq]
  unfold unpadM
  generalize stripM = S at *
  generalize paddedM = Q at *
  split <;> (list_norm; omega)

theorem length_keccakUnpaddedFast {bs m : List UInt8}
    (h : LeanVM.Extraction.Fast.keccakUnpaddedFast bs = some m) : m.length ≤ bs.length := by
  unfold LeanVM.Extraction.Fast.keccakUnpaddedFast at h
  dsimp only at h
  split at h
  · cases h
    exact length_stripPad_le bs
  · cases h

/-! ## The preimage index -/

theorem evalAtN_len {d : Dict} {L i len : ℕ} {dg : Digest256} (h : evalAtN d L i = some (len, dg)) :
    len ≤ L := by
  unfold evalAtN at h
  dsimp only at h
  split at h
  · split at h
    · split at h
      · cases h
        assumption
      · cases h
    · cases h
  · cases h

theorem evalAtN_price_le {d : Dict} {L i : ℕ} (hd : ∀ k, d.get k < 2 ^ 1601) (hi : i < 2 ^ 1650)
    (hL : L < 2 ^ 64) : evalAtN.c0.price d L i ≤ evalAtNM := by
  have hr : rate = 136 := rfl
  have hp : (nodeD d i).parent < 2 ^ 1601 := hd (nodeKey i 2)
  have hn : (nodeD d i).len < 2 ^ 1601 := hd (nodeKey i 3)
  have := nodeD_price_le hd hi
  have := nodeD_price_le hd (j := (nodeD d i).parent) (by omega)
  have := blockBytes_price_le (nodeD d (nodeD d i).parent).out (nodeD d i).inp
  have := unpad_price_le (bs := LeanVM.Extraction.Fast.blockBytes
    (nodeD d (nodeD d i).parent).out (nodeD d i).inp) (by rw [length_blockBytes])
  rewrite [evalAtN.c0.price_eq]
  unfold evalAtNM
  cases hv : LeanVM.Extraction.Fast.keccakUnpaddedFast (LeanVM.Extraction.Fast.blockBytes
    (nodeD d (nodeD d i).parent).out (nodeD d i).inp) with
  | none =>
    dsimp only
    bound_big
    split_ifs <;> omega
  | some v =>
    dsimp only
    have hv := (length_keccakUnpaddedFast hv).trans_eq (length_blockBytes _ _)
    have := (length_price_le v (by omega)).trans (listM_mono hv)
    bound_big
    split_ifs <;> omega

theorem preStepN_price_le {d : Dict} {L i : ℕ} (hd : ∀ k, d.get k < 2 ^ 1601)
    (hi : i < 2 ^ 1600) (hL : L < 2 ^ 64) : preStepN.c0.price L i d ≤ preStepNM := by
  have := evalAtN_price_le hd (i := i) (by omega) hL
  have := word_le_big
  rewrite [preStepN.c0.price_eq]
  unfold preStepNM
  cases he : evalAtN d L i with
  | none => dsimp only; omega
  | some p =>
    obtain ⟨len, dg⟩ := p
    have hl := evalAtN_len he
    have := digestKey_price_le dg (len := len) (by omega)
    have := digestKey_lt dg (len := len) (by omega)
    have := tagKey_price_le (t := tagPre) (by decide) (k := digestKey dg len) (by omega)
    have := dget_le (t := tagPre) (by decide) (k := digestKey dg len) (by omega)
    have := dset_le (t := tagPre) (by decide) (k := digestKey dg len) (by omega)
    dsimp only
    inst_gets hd
    bound_big
    split_ifs <;> omega

theorem vals_preStepN {d : Dict} {m L i : ℕ} (h : Vals d m) (hi : i + 2 ≤ 2 ^ 1600) :
    Vals (preStepN L i d) m := by
  unfold preStepN
  split
  · dsimp only
    exact h.set (by split <;> omega) _
  · exact h

theorem vals_preIndexN {m L : ℕ} : ∀ n {d : Dict}, Vals d m → n + 2 ≤ 2 ^ 1600 →
    Vals (preIndexN L n d) m
  | 0, _, h, _ => h
  | n + 1, _, h, hn => vals_preIndexN n (vals_preStepN h (by omega)) (by omega)

theorem preIndexN_price_le {m L : ℕ} (hm : m < 2 ^ 1600) (hL : L < 2 ^ 64) : ∀ n {d : Dict},
    Vals d m → n < 2 ^ 1600 → preIndexN.c0.price L n d ≤ preIndexNM n
  | 0, _, _, _ => by
    rw [preIndexN.c0.price_zero]
    bound_big
    simp only [preIndexNM]
    omega
  | n + 1, d, h, hn => by
    have := preIndexN_price_le hm hL n (vals_preStepN (L := L) (i := n) h (by omega)) (by omega)
    have := preStepN_price_le (h.lt hm) (i := n) (by omega) hL
    have := word_le_big
    rewrite [preIndexN.c0.price_succ]
    bound_big
    simp only [preIndexNM]
    omega

/-- **The transcript's index's price**: the replay from the root and the preimage index, from a
dictionary of values at most `2^1600 + m`. -/
theorem transcriptIndexN_price_le {T : List (Common.PermutationQuery KeccakState × KeccakState)}
    {L : ℕ} {d : Dict} {m : ℕ} (h : Vals d m) (hm : m + rate * (T.length + 1) < 2 ^ 1600)
    (hT : T.length ≤ 2 ^ 128) (hL : L < 2 ^ 64) :
    LeanVM.Ram.Extractor.transcriptIndexNC.price T L d ≤ transcriptIndexNM T.length := by
  have := replayInitN_price_le d
  obtain ⟨h1, h1n⟩ := vals_replayInitN h
  rewrite [LeanVM.Ram.Extractor.transcriptIndexNC.price_eq]
  revert h1 h1n
  rcases replayInitN d with ⟨d1, n1⟩
  intro h1 h1n
  dsimp only at h1 h1n ⊢
  subst h1n
  have := replayN_price_le T h1 (n := 1) (by rw [Nat.mul_succ] at hm; omega) (by omega)
  obtain ⟨h2, h2n⟩ := vals_replayN T h1 (n := 1) (by omega)
  revert h2 h2n
  rcases replayN T d1 1 with ⟨d2, n2⟩
  intro h2 h2n
  dsimp only at h2 h2n ⊢
  have := preIndexN_price_le (L := L) (by rw [Nat.mul_succ] at hm; omega) hL n2 h2 (by omega)
  have e := preIndexNM_eq n2
  have e' := preIndexNM_eq (T.length + 1)
  unfold transcriptIndexNM
  nlinarith

theorem vals_transcriptIndexN {T : List (Common.PermutationQuery KeccakState × KeccakState)}
    {L : ℕ} {d : Dict} {m : ℕ} (h : Vals d m) (hT : T.length + 3 ≤ 2 ^ 1600) :
    Vals (transcriptIndexN T L d) (m + rate * T.length) := by
  obtain ⟨h1, h1n⟩ := vals_replayInitN h
  rw [transcriptIndexN_eq]
  obtain ⟨h2, h2n⟩ := vals_replayN T h1 (n := (replayInitN d).2) (by omega)
  exact vals_preIndexN _ h2 (by omega)

/-! ## The preimage lookup -/

/-- The paths below `n` extend their parents by a block. -/
def PathsOK (d : Dict) (n : ℕ) : Prop :=
  ∀ j < n, (nodeD d j).parent < j → (nodeD d j).len = (nodeD d (nodeD d j).parent).len + rate

/-- The preimage table names, at a digest and a length `len ≤ L`, a path below `n` of at most
`len + rate` bytes. -/
def PreOK (d : Dict) (n L : ℕ) : Prop :=
  ∀ (dg : Digest256) (len : ℕ), 2 ≤ d.get (tagKey tagPre (digestKey dg len)) → len ≤ L ∧
    d.get (tagKey tagPre (digestKey dg len)) - 2 < n ∧
      (nodeD d (d.get (tagKey tagPre (digestKey dg len)) - 2)).len ≤ len + rate

theorem count_replayStepN (d : Dict) (n : ℕ)
    (q : Common.PermutationQuery KeccakState × KeccakState) : (replayStepN d n q).2 ≤ n + 1 := by
  obtain ⟨q, y⟩ := q
  cases q <;> simp only [replayStepN] <;> split_ifs <;> simp

theorem count_replayN : ∀ (T : List (Common.PermutationQuery KeccakState × KeccakState))
    (d : Dict) (n : ℕ), (replayN T d n).2 ≤ n + T.length
  | [], _, _ => by simp [replayN]
  | q :: T, d, n => by
    have := count_replayN T (replayStepN d n q).1 (replayStepN d n q).2
    have := count_replayStepN d n q
    simp only [replayN, List.length_cons]
    omega

theorem pre_replayStepN (d : Dict) (n : ℕ) (q : Common.PermutationQuery KeccakState × KeccakState)
    (k : ℕ) : (replayStepN d n q).1.get (tagKey tagPre k) = d.get (tagKey tagPre k) := by
  obtain ⟨q, y⟩ := q
  have ne : ∀ t, t < 256 → t ≠ tagPre → ∀ (e : Dict) (k k' v : ℕ),
      (e.set (tagKey t k) v).get (tagKey tagPre k') = e.get (tagKey tagPre k') :=
    fun t ht h e ↦ get_set_ne_tag e ht (by decide) (Ne.symm h)
  have hi := ne tagIn (by decide) (by decide)
  have ho := ne tagOut (by decide) (by decide)
  have hc := ne tagCap (by decide) (by decide)
  have hn := ne tagNode (by decide) (by decide)
  cases q <;> simp only [replayStepN] <;> split_ifs <;>
    simp only [writeNode, nodeKey, hi, ho, hc, hn]

theorem pre_replayN : ∀ (T : List (Common.PermutationQuery KeccakState × KeccakState))
    (d : Dict) (n k : ℕ), (replayN T d n).1.get (tagKey tagPre k) = d.get (tagKey tagPre k)
  | [], _, _, _ => rfl
  | q :: T, d, n, k => by
    simp only [replayN]
    rw [pre_replayN T, pre_replayStepN]

theorem nodeD_preStepN (L i : ℕ) (d : Dict) : nodeD (preStepN L i d) = nodeD d := by
  unfold preStepN
  split
  · exact nodeD_set (by decide) (by decide) _ _ _
  · rfl

theorem nodeD_preIndexN (L : ℕ) : ∀ (m : ℕ) (d : Dict), nodeD (preIndexN L m d) = nodeD d
  | 0, _ => rfl
  | m + 1, d => by rw [preIndexN, nodeD_preIndexN L m, nodeD_preStepN]

theorem evalAtN_node {d : Dict} {L i len : ℕ} {dg : Digest256} (h : evalAtN d L i = some (len, dg)) :
    (nodeD d i).len ≤ len + rate := by
  unfold evalAtN at h
  dsimp only at h
  split at h
  · split at h
    · split at h
      · cases h
        omega
      · cases h
    · cases h
  · cases h

theorem preOK_preStepN {d : Dict} {n L i : ℕ} (h : PreOK d n L) (hi : i < n) :
    PreOK (preStepN L i d) n L := by
  unfold preStepN
  split
  · rename_i len dg he
    dsimp only
    intro dg' len' hk
    rw [nodeD_set (by decide) (by decide)]
    rw [get_set_tagKey d (by decide) (by decide)] at hk ⊢
    by_cases hkk : digestKey dg' len' = digestKey dg len
    · obtain ⟨rfl, rfl⟩ := digestKey_inj.mp hkk
      simp only [and_self, ↓reduceIte] at hk ⊢
      by_cases hz : d.get (tagKey tagPre (digestKey dg' len')) = 0 <;>
        simp only [hz, ↓reduceIte] at hk ⊢
      · exact ⟨evalAtN_len he, by omega, by simpa using evalAtN_node he⟩
      · omega
    · simp only [hkk, and_false, ↓reduceIte] at hk ⊢
      exact h dg' len' hk
  · exact h

theorem preOK_preIndexN {n L : ℕ} : ∀ m ≤ n, ∀ {d : Dict}, PreOK d n L →
    PreOK (preIndexN L m d) n L
  | 0, _, _, h => h
  | m + 1, hm, _, h => preOK_preIndexN m (by omega) (preOK_preStepN h (by omega))

theorem wf_replayD : ∀ (T : List (Common.PermutationQuery KeccakState × KeccakState)) {d : Dict}
    {ns : Array Node}, WF d ns → WF (replayD T d ns).1 (replayD T d ns).2
  | [], _, _, h => h
  | q :: T, _, _, h => by
    rw [replayD_cons]
    exact wf_replayD T (h.step q)

/-- The paths' count after the replay of `T`. -/
abbrev pathCount (T : List (Common.PermutationQuery KeccakState × KeccakState)) (d : Dict) : ℕ :=
  (replayN T (replayInitN d).1 (replayInitN d).2).2

theorem pathCount_le (T : List (Common.PermutationQuery KeccakState × KeccakState)) (d : Dict) :
    pathCount T d ≤ T.length + 1 := by
  have := count_replayN T (replayInitN d).1 (replayInitN d).2
  have h1 : (replayInitN d).2 = 1 := rfl
  unfold pathCount
  omega

/-- **The paths after `transcriptIndexN` extend their parents by a block.** -/
theorem pathsOK_transcriptIndexN (T : List (Common.PermutationQuery KeccakState × KeccakState))
    (L : ℕ) {d : Dict} (hn : Fresh d tagNode) (hc : Fresh d tagCap) :
    PathsOK (transcriptIndexN T L d) (pathCount T d) := by
  have R := Rel.transcriptIndex T L hn
  have hs := (Rel.replay T (Rel.init hn)).size
  have W := wf_replayD T (WF.init hc)
  rw [transcriptIndexD_eq] at R
  dsimp only at R
  intro j hj hp
  unfold pathCount at hj
  rw [R.node] at hp ⊢
  rw [R.node, W.len j (by omega), W.len _ (by omega), pathBytes_of_lt hp, List.length_append,
    length_blockBytes]

/-- **The preimage table after `transcriptIndexN` names, at a length `len ≤ L`, paths of at most
`len + rate` bytes.** -/
theorem preOK_transcriptIndexN (T : List (Common.PermutationQuery KeccakState × KeccakState))
    (L : ℕ) {d : Dict} (hp : Fresh d tagPre) :
    PreOK (transcriptIndexN T L d) (pathCount T d) L := by
  rw [transcriptIndexN_eq]
  refine preOK_preIndexN _ le_rfl fun dg len hk ↦ ?_
  rw [pre_replayN, replayInitN, get_set_ne_tag _ (by decide) (by decide) (by decide), hp] at hk
  omega

theorem pathBytesN_price_le {d : Dict} {n : ℕ} (hd : ∀ k, d.get k < 2 ^ 1601)
    (hn : n < 2 ^ 1600) (hP : PathsOK d n) : ∀ i < n, ∀ acc,
    pathBytesN.c0.price d i acc ≤ (nodeD d i).len / rate * pathStepM + pathBaseM := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi acc
    have hr : rate = 136 := rfl
    have hp : (nodeD d i).parent < 2 ^ 1601 := hd (nodeKey i 2)
    have := nodeD_price_le hd (j := i) (by omega)
    have := word_le_big
    have hb : pathBaseM = nodeDTM + call 2 + field + big + letIn + case + body := rfl
    rewrite [pathBytesN.c0.price_eq]
    by_cases hpi : (nodeD d i).parent < i
    · have hl := hP i hi hpi
      have ih' := ih _ hpi (by omega) (LeanVM.Extraction.Fast.blockBytes
        (nodeD d (nodeD d i).parent).out (nodeD d i).inp ++ acc)
      have := nodeD_price_le hd (j := (nodeD d i).parent) (by omega)
      have := blockBytes_price_le (nodeD d (nodeD d i).parent).out (nodeD d i).inp
      have := append_price_le (LeanVM.Extraction.Fast.blockBytes
        (nodeD d (nodeD d i).parent).out (nodeD d i).inp) acc
      rw [length_blockBytes] at this
      have e : (nodeD d i).len / rate = (nodeD d (nodeD d i).parent).len / rate + 1 := by
        rw [hl, Nat.add_div_right _ (by rw [hr]; omega)]
      have e' : (nodeD d i).len / rate * pathStepM =
          (nodeD d (nodeD d i).parent).len / rate * pathStepM + pathStepM := by
        rw [e]; ring
      have hs : pathStepM = 5 * (nodeDTM + call 2) + 5 * field + big + 5 * letIn + blockBytesTM +
        listM rate + 2 * call 2 + call 3 + case + body := rfl
      simp only [hpi, ↓reduceIte]
      bound_big
      omega
    · simp only [hpi, ↓reduceIte]
      bound_big
      omega

/-- **A preimage lookup's price** where the table names paths of at most `len + rate` bytes at a
length `len`: the walk up the path, at most `len / rate + 1` blocks, and the message's `len`
bytes. -/
theorem preimageInN_price_le {d : Dict} {n L : ℕ} (hd : ∀ k, d.get k < 2 ^ 1601)
    (hn : n < 2 ^ 1600) (hP : PathsOK d n) (hQ : PreOK d n L) (dg : Digest256) {len : ℕ}
    (hlen : len < 2 ^ 64) :
    LeanVM.Ram.Extractor.preimageInNC.price d dg len ≤ preimageInNM (len / rate + 1) len := by
  have := digestKey_price_le dg hlen
  have := digestKey_lt dg hlen
  have := tagKey_price_le (t := tagPre) (by decide) (k := digestKey dg len) (by omega)
  have := dget_le (t := tagPre) (by decide) (k := digestKey dg len) (by omega)
  have := take_price_le len (pathBytesN d (d.get (tagKey tagPre (digestKey dg len)) - 2) []) hlen
  rewrite [LeanVM.Ram.Extractor.preimageInNC.price_eq]
  inst_gets hd
  bound_big
  unfold preimageInNM
  split
  · omega
  · obtain ⟨-, h1, h2⟩ := hQ dg len (by omega)
    have h3 := pathBytesN_price_le hd hn hP _ h1 []
    have h5 : (len + rate) / rate = len / rate + 1 := Nat.add_div_right _ (by decide)
    have h4 := Nat.mul_le_mul_right pathStepM ((Nat.div_le_div_right (c := rate) h2).trans_eq h5)
    omega

/-! ## A lookup at a length past the index -/

theorem lt_pow_limbs (x : ℕ) : x < 2 ^ (64 * limbs x) :=
  (LeanVM.Cost.limbs_le_iff (by unfold limbs; omega)).1 le_rfl

theorem limbs_le_of_lt' {x k : ℕ} (hk : 1 ≤ k) (h : x < 2 ^ (64 * k)) : limbs x ≤ k :=
  (LeanVM.Cost.limbs_le_iff hk).2 h

theorem limbs_le_self {x : ℕ} (h : 1 ≤ x) : limbs x ≤ x :=
  limbs_le_of_lt' h (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))

theorem opBody_le_limbs {o : PrimitiveOperation} {a b k : ℕ} (hk : 1 ≤ k) (ha : a < 2 ^ (64 * k))
    (hb : b < 2 ^ (64 * k)) (ho : o = .bitwiseOr ∨ o = .lessThan) : opBody o a b ≤ 3 * k := by
  have hx : a ^^^ b < 2 ^ (64 * k) := Nat.xor_lt_two_pow ha hb
  have hn : a &&& b < 2 ^ (64 * k) := lt_of_le_of_lt Nat.and_le_left ha
  have := limbs_le_of_lt' hk ha
  have := limbs_le_of_lt' hk hb
  have := limbs_le_of_lt' hk hx
  have := limbs_le_of_lt' hk hn
  have := limbs_le_of_lt' hk (Nat.xor_lt_two_pow hx hn)
  rcases ho with rfl | rfl
  · simp only [opBody, Op.price, Op.eval]; omega
  · simp only [opBody, Op.price]; omega

theorem opBody_shl_le_limbs {a b k : ℕ} (hk : 1 ≤ k) (ha : a < 2 ^ (64 * k))
    (hb : b < 2 ^ (64 * k)) (hr : a <<< b < 2 ^ (64 * k)) : opBody .shiftLeft a b ≤ k := by
  have := limbs_le_of_lt' hk ha
  have := limbs_le_of_lt' hk hb
  have := limbs_le_of_lt' hk hr
  simp only [opBody, Op.price, Op.eval]
  omega

/-- A number shifted by `64·j` bits, a smaller one in its low bits, has at most `j` more limbs. -/
theorem shift_lt_limbs (x j y : ℕ) (hy : y < 2 ^ (64 * j)) :
    x * 2 ^ (64 * j) + y < 2 ^ (64 * (limbs x + j)) := by
  have h := lt_pow_limbs x
  rw [Nat.mul_add, Nat.pow_add]
  have := Nat.mul_le_mul_right (2 ^ (64 * j)) (show x + 1 ≤ 2 ^ (64 * limbs x) by omega)
  rw [Nat.add_mul] at this
  omega

theorem digestKey_lt_limbs (dg : Digest256) (len : ℕ) :
    digestKey dg len < 2 ^ (64 * (limbs len + 4)) := by
  rw [digestKey_eq]
  exact shift_lt_limbs len 4 _ (by simpa using packLanes_digest_lt dg)

theorem digestKey_price_le_limbs (dg : Digest256) (len : ℕ) :
    digestKey.c0.price dg len ≤ digestKeyM + 4 * limbs len := by
  have := packLanes_digest_le dg
  have hk : 1 ≤ limbs len + 4 := by omega
  have h4 : (2 : ℕ) ^ 256 ≤ 2 ^ (64 * (limbs len + 4)) := Nat.pow_le_pow_right (by omega)
    (by omega)
  have hl : len < 2 ^ (64 * (limbs len + 4)) := (lt_pow_limbs len).trans_le
    (Nat.pow_le_pow_right (by omega) (by omega))
  have hs : len <<< (64 * 4) < 2 ^ (64 * (limbs len + 4)) := by
    rw [Nat.shiftLeft_eq]
    simpa using shift_lt_limbs len 4 0 (by positivity)
  have e1 : op .shiftLeft len (64 * 4) ≤ 2 * fetch + (limbs len + 4) + put := by
    have := opBody_shl_le_limbs hk hl (lt_of_lt_of_le (by norm_num) h4) hs
    unfold op; omega
  have e2 : op .bitwiseOr (len <<< (64 * 4)) (packLanes dg.toList) ≤
      2 * fetch + 3 * (limbs len + 4) + put := by
    have := opBody_le_limbs hk hs ((packLanes_digest_lt dg).trans_le h4) (o := .bitwiseOr)
      (by simp)
    unfold op; omega
  have e3 : op .multiply 64 4 ≤ word := op_le_word' (by norm_num) (by norm_num) (by decide)
  clear h4 hl hs
  rewrite [digestKey.c0.price_eq]
  unfold digestKeyM big
  generalize packLanesM 4 = P at *
  simp only [Price.fetch, Price.put, A] at *
  omega

theorem tagKey_price_le_limbs {t k : ℕ} (ht : t < 256) (j : ℕ) (hk : k < 2 ^ (64 * j)) :
    tagKey.c0.price t k ≤ tagKeyM + 4 * j := by
  have hj : 1 ≤ j + 1 := by omega
  have hP : 2 ^ (64 * j) ≤ 2 ^ (64 * (j + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
  have h8 : (256 : ℕ) ≤ 2 ^ (64 * (j + 1)) :=
    calc (256 : ℕ) = 2 ^ 8 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hs : k <<< 8 < 2 ^ (64 * (j + 1)) := by
    rw [Nat.shiftLeft_eq]
    calc k * 2 ^ 8 < 2 ^ (64 * j) * 2 ^ 8 := Nat.mul_lt_mul_of_pos_right hk (by positivity)
      _ ≤ 2 ^ (64 * j) * 2 ^ 64 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega)
          (by omega))
      _ = 2 ^ (64 * (j + 1)) := by rw [← Nat.pow_add]; congr 1
  have e1 : op .shiftLeft k 8 ≤ 2 * fetch + (j + 1) + put := by
    have := opBody_shl_le_limbs hj (hk.trans_le hP) (lt_of_lt_of_le (by norm_num) h8) hs
    unfold op; omega
  have e2 : op .bitwiseOr (k <<< 8) t ≤ 2 * fetch + 3 * (j + 1) + put := by
    have := opBody_le_limbs hj hs (lt_of_lt_of_le ht h8) (o := .bitwiseOr) (by simp)
    unfold op; omega
  clear hP h8 hs hk
  rewrite [tagKey.c0.price_eq]
  unfold tagKeyM big
  simp only [Price.fetch, Price.put, A] at *
  omega

theorem dictGet_le_limbs {k j : ℕ} (hj : 1 ≤ j) (hk : k + 1 < 2 ^ (64 * j)) :
    Price.dictGet k ≤ dgetT + 3 * j := by
  have := limbs_le_of_lt' hj hk
  unfold Price.dictGet Price.dictCell dgetT
  omega

/-- **A lookup the table does not name**: the key alone, `11` more per limb of the length. -/
theorem preimageInN_price_le_absent {d : Dict} (dg : Digest256) {len : ℕ}
    (hv : d.get (tagKey tagPre (digestKey dg len)) < 2) :
    LeanVM.Ram.Extractor.preimageInNC.price d dg len ≤ preimageInNM 0 0 + 11 * limbs len := by
  have h1 := digestKey_price_le_limbs dg len
  have hK := digestKey_lt_limbs dg len
  have h2 := tagKey_price_le_limbs (t := tagPre) (by decide) _ hK
  have hK' : tagKey tagPre (digestKey dg len) + 1 < 2 ^ (64 * (limbs len + 5)) := by
    rw [tagKey_eq (by decide)]
    have e : (2 : ℕ) ^ (64 * (limbs len + 5)) = 2 ^ (64 * (limbs len + 4)) * 2 ^ 64 := by
      rw [← Nat.pow_add]; congr 1
    rw [e]
    have : tagPre = 4 := rfl
    generalize 2 ^ (64 * (limbs len + 4)) = Q at *
    omega
  have h3 := dictGet_le_limbs (by omega) hK'
  have h4 : op .lessThan (d.get (tagKey tagPre (digestKey dg len))) 2 ≤ word :=
    op_le_word' (by omega) (by norm_num) (by decide)
  have := word_le_big
  have := pathBaseM_eq
  clear hK hK'
  rewrite [LeanVM.Ram.Extractor.preimageInNC.price_eq]
  simp only [hv, ↓reduceIte]
  unfold preimageInNM
  omega

/-! ## The transcript's part -/

/-- **The transcript's tables**: the first forward answers, then the replay and the preimage
index, from a dictionary of values at most `2^1600 + m`: `1183836·N + 1094926`. -/
theorem transcript_price_le {T : List (Common.PermutationQuery KeccakState × KeccakState)}
    {L : ℕ} {d : Dict} {m : ℕ} (h : Vals d m) (hm : m + rate * (T.length + 1) < 2 ^ 1600)
    (hT : T.length ≤ 2 ^ 128) (hL : L < 2 ^ 64) :
    LeanVM.Ram.Extractor.fwdIndexDC.price T d +
        LeanVM.Ram.Extractor.transcriptIndexNC.price T L (fwdIndexD T d) ≤
      1183836 * T.length + 1094926 := by
  have h1 := fwdIndexD_price_le (m := m) (by omega) T h
  have h2 := transcriptIndexN_price_le (L := L) (vals_fwdIndexD T h) hm hT hL
  rw [fwdIndexDM_eq] at h1
  rw [transcriptIndexNM_eq] at h2
  omega

/-- **A preimage lookup after `transcriptIndexN`** from fresh tables. -/
theorem preimageInN_transcriptIndexN_price_le
    {T : List (Common.PermutationQuery KeccakState × KeccakState)} {L : ℕ} {d : Dict} {m : ℕ}
    (h : Vals d m) (hm : m + rate * (T.length + 1) < 2 ^ 1600) (hT : T.length ≤ 2 ^ 128)
    (hn : Fresh d tagNode) (hc : Fresh d tagCap) (hp : Fresh d tagPre) (dg : Digest256) {len : ℕ}
    (hlen : len < 2 ^ 64) :
    LeanVM.Ram.Extractor.preimageInNC.price (transcriptIndexN T L d) dg len ≤
      preimageInNM (len / rate + 1) len := by
  have hv := vals_transcriptIndexN (L := L) h (T := T) (by omega)
  exact preimageInN_price_le (hv.lt (by rw [Nat.mul_succ] at hm; omega))
    (by have := pathCount_le T d; omega) (pathsOK_transcriptIndexN T L hn hc)
    (preOK_transcriptIndexN T L hp) dg hlen

end

end LeanVM.Ram.Price.Ext
