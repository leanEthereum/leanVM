/-
  LeanVM.Guest.CoreMode.Fn.pcs_shape.CursorBody

  What a level's body does with the stream cursor, read off its atoms and its dispatches: the cursor
  it loads, the one its fold rounds return, the one the final polynomial's message returns, and the
  one it stores for the next level.
-/

module

public import LeanVM.Guest.CoreMode.Fn.pcs_shape.Site
public import LeanVM.Guest.B1.Pcs.Records
public import LeanVM.Guest.B1.Common.Spec
public import LeanVM.Guest.Data.NameStrings
public meta import LeanVM.Guest.CoreRef
import LeanVM.Guest.CoreMode.Fn.pcs_shape.CursorRet
import LeanVM.Guest.EndExecW
import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.Value.Bits
import Mathlib.Tactic.Ring

/-!
# The cursor in a level's body

`pcs_level` and `pcs_final` load the cursor from their record `lv`, pass it to the fold rounds'
dispatch and go on from the cursor it returns. Each fact is a `Bool` check on the body, which the
kernel decides, with its soundness on a returning path whose events hold and whose callees are
valid:

* `foldDispB fn lv ls cur0 cur1 sel F`: the value `cur0` is loaded from `lv` at `LV_CURSOR`, the
  selector `sel` from `ls` at `LS_GRIND`, and a top-level dispatch on `sel` over the fold rounds'
  specializations takes `cur0` and the constant `g^F` and returns `cur1` (`foldDisp_sound`:
  `cur1 = cur0 · g^(s F)`, `s` the words a round reads at the grind `ls` holds);
* `msgDispB fn ysel cur1 cur2`: a top-level dispatch on `ysel` over the final polynomial's messages
  takes `cur1` and returns `cur2` (`msgDisp_sound`: `cur2 = cur1 · g^(2^(y + 1) + 1)` at
  `ysel = g^y`);
* `nextCurB fn lv cur1 k`: the body stores `cur1 · g^k` in the next record, at `lv · g^PCS_LV`
  (`nextCur_sound`);
* `level_adv`: a valid tree of a level with these moves the record's cursor on by its reads.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B1.Pcs
open LeanVM.Guest.B1 (loadHolds_unique loadHolds_mul_gen_pow omName omDeployed)
open LeanVM.Guest.Value (gen_pow_inj gen_pow_eq_ofK)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- The fold rounds' specializations a level dispatches on, `pcs_fold_rounds__L{bits}` by grind
width. -/
def foldFns : List FnId :=
  [fn_idx% «pcs_fold_rounds__L0», fn_idx% «pcs_fold_rounds__L1», fn_idx% «pcs_fold_rounds__L2»,
    fn_idx% «pcs_fold_rounds__L3», fn_idx% «pcs_fold_rounds__L4», fn_idx% «pcs_fold_rounds__L5»,
    fn_idx% «pcs_fold_rounds__L6», fn_idx% «pcs_fold_rounds__L7», fn_idx% «pcs_fold_rounds__L8»,
    fn_idx% «pcs_fold_rounds__L9», fn_idx% «pcs_fold_rounds__L10», fn_idx% «pcs_fold_rounds__L11»,
    fn_idx% «pcs_fold_rounds__L12», fn_idx% «pcs_fold_rounds__L13», fn_idx% «pcs_fold_rounds__L14»,
    fn_idx% «pcs_fold_rounds__L15», fn_idx% «pcs_fold_rounds__L16»]

/-- The final polynomial's messages the final level dispatches on:
`opening_message__L{2^(y + 1)}_L1`, by `y`. -/
def msgFns : List FnId := (List.range pcsYrCap).map fun y ↦ omName (2 ^ (y + 1), 1)

/-- **A level's fold rounds on its record's cursor**: `cur0` loaded from `lv` at `LV_CURSOR`, `sel`
from `ls` at `LS_GRIND`, and a top-level dispatch on `sel` over the fold rounds, on `cur0` and the
constant `g^F`, returning `cur1`. -/
noncomputable def foldDispB (fn : Fn) (lv ls cur0 cur1 sel F : ℕ) : Bool :=
  loadIs (Res.topAtoms fn.body) (.n cur0) (.n lv) lvCursor && loadIs (Res.topAtoms fn.body) (.n sel)
      (.n ls) lsGrind &&
    scanDisp (fun x fs args rets ↦ Memory.vBeq x (.n sel) && decide (fs = foldFns) &&
      match args, rets with
      | [_, a1, _, _, _, a5], [_, r1, _] =>
        Memory.vBeq a1 (.n cur0) && Memory.vBeq r1 (.n cur1) && constIs (Res.topAtoms fn.body) a5 F
      | _, _ => false) fn.body

/-- **The final polynomial's message on the cursor**: a top-level dispatch on `ysel` over the
messages, on `cur1`, returning `cur2`. -/
noncomputable def msgDispB (fn : Fn) (ysel cur1 cur2 : ℕ) : Bool :=
  scanDisp (fun x fs args rets ↦ Memory.vBeq x (.n ysel) && decide (fs = msgFns) &&
    match args, rets with
    | [_, a1, _], [_, _, _, r3] => Memory.vBeq a1 (.n cur1) && Memory.vBeq r3 (.n cur2)
    | _, _ => false) fn.body

/-- **The next record's cursor**: the body stores `cur1 · g^k` at `lv · g^PCS_LV`, cell `LV_CURSOR`.
-/
noncomputable def nextCurB (fn : Fn) (lv cur1 k : ℕ) : Bool :=
  (Res.topAtoms fn.body).any fun
    | .load d p off => Memory.vBeq p (.n lv) && Nat.beq off (Nat.add pcsLv lvCursor) &&
        prodIs (Res.topAtoms fn.body) d (.n cur1) (.n cur1) 0 k
    | _ => false

/-- The words a fold round reads at the grind width `b`. -/
def roundS (b : ℕ) : ℕ := if b = 0 then 2 else 3

/-- **The body hints the run `[0, len)` at `stream` before it enters a function of `linked`**: a
top-level witness hint of that run, every statement before it free of `ret` and of calls of
`linked`. -/
noncomputable def hintFirstB (linked : FnId → Bool) (stream : V) (len : ℕ) : List Stmt → Bool
  | [] => false
  | s :: ss => (match s with
      | .atom (.hint (.witness _ (.heap p off n))) =>
          Memory.vBeq p stream && Nat.beq off 0 && Nat.beq n len
      | _ => false) ||
      (Memory.Stmt.noRet s && Res.sitesS (fun f _ _ ↦ !linked f)
          s && hintFirstB linked stream len ss)

/-- **A top-level `callIf` satisfying `p`** (guard, callee, arguments), every statement before it
free of `ret`. -/
def scanCallIf (p : V → FnId → List V → Bool) : List Stmt → Bool
  | [] => false
  | s :: ss => (match s with | .callIf c f args => p c f args | _ => false) ||
      (Memory.Stmt.noRet s && scanCallIf p ss)

end

public section

variable {rd : Reader} {σ : Val}

theorem length_foldFns : foldFns.length = 17 := rfl

/-- The specializations are the fold rounds' table's, in order. -/
private theorem foldFns_eq : foldFns = foldRoundsTable.map (·.2.1) := by decide

theorem length_msgFns : msgFns.length = 5 := rfl

/-- A callee of a path's valid callees: its tree, valid on the call's words. -/
theorem kids_valid {P : Core.Program} : ∀ (σ : Val) (ks : List Tree) (cs : List Call),
    Tree.KidsValid P rd σ cs ks → ∀ c ∈ cs, c.taken = true →
      ∃ k ∈ ks, k.name = c.f ∧ k.Valid P rd (c.args.map σ) (c.rets.map σ)
  | _, [], [], _, _, hc, _ => (List.not_mem_nil hc).elim
  | σ, k :: ks, c :: cs, ⟨hn, hk, hks⟩, c', hc', ht => by
      rcases List.mem_cons.mp hc' with rfl | hc'
      · rw [ite_eq_left ht] at hk
        exact ⟨k, List.mem_cons_self, hn, hk⟩
      · obtain ⟨k', hk', h1, h2⟩ := kids_valid σ ks cs hks c' hc' ht
        exact ⟨k', List.mem_cons_of_mem _ hk', h1, h2⟩
  | _, [], _ :: _, h, _, _, _ => h.elim
  | _, _ :: _, [], h, _, _, _ => h.elim

/-- An element after which two splits of a list agree lies before the other's, when it is not in the
other's front. -/
theorem mem_front_of_split {α : Type} {l1 l2 m1 m2 : List α} {a b : α}
    (h : l1 ++ a :: l2 = m1 ++ b :: m2) (ha : a ∉ m1) (hab : a ≠ b) : b ∈ l1 := by
  rcases List.append_eq_append_iff.mp h with ⟨c', rfl, hc⟩ | ⟨c', rfl, hc⟩
  · cases c' with
    | nil =>
      rw [List.nil_append] at hc
      exact absurd (List.cons.inj hc).1 hab
    | cons x c'' =>
      rw [List.cons_append] at hc
      obtain ⟨rfl, -⟩ := List.cons.inj hc
      exact absurd (List.mem_append_right _ List.mem_cons_self) ha
  · cases c' with
    | nil =>
      rw [List.nil_append] at hc
      exact absurd (List.cons.inj hc).1.symm hab
    | cons x c'' =>
      rw [List.cons_append] at hc
      obtain ⟨rfl, -⟩ := List.cons.inj hc
      exact List.mem_append_right _ List.mem_cons_self

/-- **A returning path hints the stream's run before it enters a linked function.** -/
theorem hintFirst_sound {linked : FnId → Bool} {stream : V} {len : ℕ} :
    ∀ {ss : List Stmt} {es : List Ev} {vs : List V}, hintFirstB linked stream len ss = true →
      walk σ ss = .ret es vs → ∃ S es1 es2, es = es1 ++
          Ev.atom (.hint (.witness S (.heap stream 0 len))) :: es2 ∧
        ∀ c ∈ calls es1, linked c.f = false
  | [], _, _, h, _ => by simp [hintFirstB] at h
  | s :: ss, es, vs, h, hw => by
    simp only [hintFirstB, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨hn, hs⟩, h⟩
    · split at h
      · rename_i S p off n
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hp, ho⟩, hl⟩ := h
        obtain rfl := Memory.vBeq_iff.mp hp
        obtain rfl := Nat.eq_of_beq_eq_true ho
        obtain rfl := Nat.eq_of_beq_eq_true hl
        obtain ⟨es1, es2, h1, -, rfl⟩ :=
            Res.walk_cons_noRet (s := .atom (.hint (.witness S (.heap p 0 n)))) rfl hw
        rw [walk1] at h1
        obtain rfl := Out.fall.inj h1
        exact ⟨S, [], es2, rfl, fun c hc ↦ by simp [calls] at hc⟩
      · cases h
    · obtain ⟨e1, e2, h1, h2, rfl⟩ := Res.walk_cons_noRet hn hw
      obtain ⟨S, es1, es2, rfl, hc⟩ := hintFirst_sound h h2
      refine ⟨S, e1 ++ es1, es2, by rw [List.append_assoc], fun c hcc ↦ ?_⟩
      rw [calls, List.filterMap_append] at hcc
      rcases List.mem_append.mp hcc with hcc | hcc
      · have := Res.walk1_sites s hs c (by rw [h1]; exact hcc)
        simpa using this
      · exact hc c hcc

/-- **A returning path passes a scanned `callIf`**: its guard is zero, or its callee is entered. -/
theorem scanCallIf_sound {p : V → FnId → List V → Bool} :
    ∀ {ss : List Stmt} {es : List Ev} {vs : List V}, scanCallIf p ss = true →
        walk σ ss = .ret es vs →
      ∃ c f args, p c f args = true ∧ (σ c = 0 ∨ Ev.call f args [] ∈ es)
  | [], _, _, h, _ => by simp [scanCallIf] at h
  | s :: ss, es, vs, h, hw => by
    simp only [scanCallIf, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨hn, h⟩
    · cases s with
      | callIf c f args =>
        obtain ⟨es1, es2, h1, -, rfl⟩ := Res.walk_cons_noRet (s := .callIf c f args) rfl hw
        rw [walk1] at h1
        obtain rfl := Out.fall.inj h1
        refine ⟨c, f, args, h, ?_⟩
        by_cases hc : σ c = 0
        · exact .inl hc
        · exact .inr (List.mem_append_left _ (by simp [hc]))
      | _ => simp at h
    · obtain ⟨es1, es2, -, h2, rfl⟩ := Res.walk_cons_noRet hn hw
      obtain ⟨c, f, args, hp, he⟩ := scanCallIf_sound h h2
      exact ⟨c, f, args, hp, he.imp id (List.mem_append_right _)⟩

/-- **A level's fold rounds move its cursor on by their words**: `cur1 = cur0 · g^(s F)`, `cur0` the
record's cursor, `s` the words a round reads at the grind `g^b` its shape holds. -/
theorem foldDisp_sound {fn : Fn} {lv ls cur0 cur1 sel F : ℕ}
    (hb : foldDispB fn lv ls cur0 cur1 sel F = true) {es : List Ev} {vs : List V}
    (hw : walk σ fn.body = .ret es vs) (hh : ∀ e ∈ es, e.Holds rd σ) {kids : List Tree}
    (hk : Tree.KidsValid coreProgram rd σ (calls es) kids) :
    LoadHolds rd (σ (.n lv)) lvCursor (σ (.n cur0)) ∧ ∃ b < 17,
        LoadHolds rd (σ (.n ls)) lsGrind (gen ^ b) ∧
      σ (.n cur1) = σ (.n cur0) * gen ^ (roundS b * F) := by
  have hat := atoms_hold hw hh
  simp only [foldDispB, Bool.and_eq_true] at hb
  obtain ⟨⟨h0, hs⟩, hd⟩ := hb
  obtain ⟨x, fs, args, rets, hp, j, hj, hx, hev⟩ := scanDisp_sound hd hw
  generalize hg : fs[j] = g at hev
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨hxs, rfl⟩, hm⟩ := hp
  obtain rfl := Memory.vBeq_iff.mp hxs
  have hrel : coreProgram.Rel rd g (args.map σ) (rets.map σ) :=
    Tree.KidsValid.rel σ kids (calls es) hk _ (mem_calls_of_call hev) rfl
  have hj17 : j < 17 := by rwa [length_foldFns] at hj
  have hjt : j < foldRoundsTable.length := hj17
  have hgf : g = foldRoundsTable[j].2.1 := by
    have h : ∀ (l : List FnId), l = foldRoundsTable.map (·.2.1) → ∀ hj' : j < l.length,
        l[j] = foldRoundsTable[j].2.1 := by
      rintro _ rfl hj'
      exact List.getElem_map _
    rw [← hg]
    exact h _ foldFns_eq hj
  rw [hgf] at hrel
  refine ⟨loadIs_sound h0 hat, j, hj17, ?_, ?_⟩
  · have := loadIs_sound hs hat
    rwa [hx, ← gen_pow_eq_ofK] at this
  · split at hm
    · rename_i a0 a1 a2 a3 a4 a5 r0 r1 r2
      simp only [Bool.and_eq_true] at hm
      obtain ⟨⟨ha, hr⟩, hc⟩ := hm
      obtain rfl := Memory.vBeq_iff.mp ha
      obtain rfl := Memory.vBeq_iff.mp hr
      simp only [List.map_cons, List.map_nil] at hrel
      obtain ⟨q0, q2, hq⟩ := fold_cursor (List.getElem_mem hjt) hrel
      simp only [List.cons.injEq, and_true] at hq
      rw [hq.2.1, foldTable_idx j hjt, constIs_sound hc hat, ← pow_mul, Nat.mul_comm F]
      rfl
    · cases hm

/-- **The final polynomial's message moves the cursor on by its words and the nonce**:
`cur2 = cur1 · g^(2^(y + 1) + 1)` at `ysel = g^y`. -/
theorem msgDisp_sound {fn : Fn} {ysel cur1 cur2 : ℕ} (hb : msgDispB fn ysel cur1 cur2 = true)
    {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs)
    {kids : List Tree} (hk : Tree.KidsValid coreProgram rd σ (calls es) kids) :
    ∃ y < 5, σ (.n ysel) = gen ^ y ∧ σ (.n cur2) = σ (.n cur1) * gen ^ (2 ^ (y + 1) + 1) := by
  obtain ⟨x, fs, args, rets, hp, j, hj, hx, hev⟩ := scanDisp_sound hb hw
  generalize hg : fs[j] = g at hev
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨hxs, rfl⟩, hm⟩ := hp
  obtain rfl := Memory.vBeq_iff.mp hxs
  have hrel : coreProgram.Rel rd g (args.map σ) (rets.map σ) :=
    Tree.KidsValid.rel σ kids (calls es) hk _ (mem_calls_of_call hev) rfl
  have hj5 : j < 5 := by rwa [length_msgFns] at hj
  have hgf : g = omName (2 ^ (j + 1), 1) := by rw [← hg]; simp [msgFns]
  rw [hgf] at hrel
  refine ⟨j, hj5, by rw [hx, gen_pow_eq_ofK], ?_⟩
  split at hm
  · rename_i a0 a1 a2 r0 r1 r2 r3
    simp only [Bool.and_eq_true] at hm
    obtain ⟨ha, hr⟩ := hm
    obtain rfl := Memory.vBeq_iff.mp ha
    obtain rfl := Memory.vBeq_iff.mp hr
    simp only [List.map_cons, List.map_nil] at hrel
    have hdep : (2 ^ (j + 1), 1) ∈ omDeployed := by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [omDeployed]
    obtain ⟨q0, q1, q2, hq⟩ := message_cursor hdep hrel
    simp only [List.cons.injEq, and_true] at hq
    exact hq.2.2.2
  · cases hm

/-- **The next record holds the cursor the body stores.** -/
theorem nextCur_sound {fn : Fn} {lv cur1 k : ℕ} (hb : nextCurB fn lv cur1 k = true)
    (hat : ∀ a ∈ Res.topAtoms fn.body, a.Holds rd σ) :
    LoadHolds rd (σ (.n lv) * gen ^ pcsLv) lvCursor (σ (.n cur1) * gen ^ k) := by
  obtain ⟨a, ha, hp⟩ := List.any_eq_true.mp hb
  cases a with
  | load d p off =>
    simp only [Bool.and_eq_true] at hp
    obtain ⟨⟨h1, ho⟩, h2⟩ := hp
    obtain rfl := Memory.vBeq_iff.mp h1
    obtain rfl := Nat.eq_of_beq_eq_true ho
    have hl : LoadHolds rd (σ (.n lv)) (pcsLv + lvCursor) (σ d) := hat _ ha
    rw [loadHolds_mul_gen_pow]
    rwa [prodIs_sound h2 hat, pow_zero, mul_one] at hl
  | _ => cases hp

/-- **A level moves its record's cursor on by its reads**: a valid tree of a level function, at a
record holding the cursor `c` and a shape holding the grind `g^b`, leaves `c · g^(s F + k)` in the
next record. -/
theorem level_adv {fn : Fn} {lv ls cur0 cur1 sel F k : ℕ}
    (hd : foldDispB fn lv ls cur0 cur1 sel F = true) (hn : nextCurB fn lv cur1 k = true)
    (hplv : fn.params[lv]? = some (.n lv)) (hpls : fn.params[ls]? = some (.n ls)) {t : Tree}
    {args rets : List E} (hv : t.Valid coreProgram rd args rets)
    (hfn : coreProgram.find? t.name = some fn) {lvw lsw : E} (halv : args[lv]? = some lvw)
    (hals : args[ls]? = some lsw) {c : E} {b : ℕ} (hb : b < 2 ^ 32)
    (hc : LoadHolds rd lvw lvCursor c) (hg : LoadHolds rd lsw lsGrind (gen ^ b)) :
    LoadHolds rd (lvw * gen ^ pcsLv) lvCursor (c * gen ^ (roundS b * F + k)) := by
  cases t with
  | phantom f σ' => exact hv.elim
  | node f σ bufs kids =>
    obtain ⟨fn', hf', hp, es, vs, hw, -, hh, hk⟩ := hv
    obtain rfl : fn = fn' := Option.some.inj (hfn.symm.trans hf')
    have elv : σ (.n lv) = lvw := Option.some.inj ((param_word hp hplv).symm.trans halv)
    have els : σ (.n ls) = lsw := Option.some.inj ((param_word hp hpls).symm.trans hals)
    obtain ⟨h0, b', hb', hg', h1⟩ := foldDisp_sound hd hw hh hk
    rw [elv] at h0
    rw [els] at hg'
    obtain rfl : b' = b := gen_pow_inj (by omega) (by omega) (loadHolds_unique hg' hg)
    have hnx := nextCur_sound hn (atoms_hold hw hh)
    rw [elv, h1, loadHolds_unique h0 hc] at hnx
    rw [pow_add, ← mul_assoc]
    exact hnx

end

end LeanVM.Guest.EndExec
