module

public import LeanVM.Ram.Price.Extractor.LinkAsmKeccak
public import LeanVM.Ram.Price.Extractor.AsmRunner
public import LeanVM.Cost.Bounds.Layout
public import LeanVM.Facts.LayoutBound
public import LeanVM.Protocol.EndToEnd.Front.LayoutInstance
public meta import Lean.Elab.Tactic

/-!
# Compiled prices within the models: the candidate run

The compiled run (`candidateDC`, `Ram/Extractor/CompiledRunner.lean`) within the model's closed
form (`candidateM_le`, `AsmRunner.lean`): `runStepM` per step, `memPerM` per memory word,
`codePerM` per instruction, `candBaseM` (**`candidateD_price_le`**), hence `2^23.2·2^μ` with the
layout's bounds (`RunShape`, from the sizes' check: **`runShape_of_decSizesL`**).

A table read's price depends on the value it reads (`gLogD` decrements it), so the address
tables hold small values (`TableBelow`): from an empty table, `powTableD` writes indices.
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price LeanVM.Ram.Auto LeanVM.Ram.Extractor LeanVM.Ram
open LeanVM.Extraction.AS.Direct LeanVM.Extraction.Fast LeanVM.Semantics LeanVM.Parameters
open LeanVM.Machine (Op limbs)

@[expose] public section

/-! ## Generic -/

private theorem le_shiftLeft (a b : ℕ) : a ≤ a <<< b := by
  rw [Nat.shiftLeft_eq]
  exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos b)

/-- The constants the run's prices read. -/
theorem run_atoms : call 4 = 69 ∧ call 5 = 81 ∧ call 6 = 93 ∧ call 7 = 105 ∧
    call 9 = 129 ∧ call 0 = 21 ∧ closure 0 = 20 ∧ closure 1 = 32 ∧ closure 2 = 44 ∧
    closure 3 = 56 ∧ closure 4 = 68 ∧ closure 5 = 80 ∧ ctor 3 = 49 ∧ ctor 4 = 61 ∧
    field = 18 ∧ arrGet = 41 ∧ kMul = 144 ∧ fields 3 = 36 ∧ fields 4 = 48 ∧ fields 8 = 96 ∧
    capture 1 = 17 ∧ capture 2 = 34 ∧ capture 3 = 51 ∧ capture 4 = 68 ∧ capture 5 = 85 ∧
    capture 0 = 0 ∧
    dget = 103 ∧ dset = 109 ∧ num = 24 ∧ opt = 53 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `omega` with the kit's and the run's atoms. -/
macro "run_omega" : tactic => `(tactic| (have := kit_atoms; have := run_atoms; omega))

/-- A shift whose result is below `2^64`. -/
theorem op_shiftLeft_le_word {a b : ℕ} (h : a <<< b < 2 ^ 64) (hb : b < 2 ^ 64) :
    op .shiftLeft a b ≤ word := by
  have ha : a < 2 ^ 64 := lt_of_le_of_lt (le_shiftLeft a b) h
  simp only [op, opBody, Op.price, Op.eval, word, limbs_eq_one h, limbs_eq_one ha,
    limbs_eq_one hb]
  omega

/-- A shift whose result is below `2^128`. -/
theorem op_shiftLeft_le_num {a b : ℕ} (h : a <<< b < 2 ^ 128) (hb : b < 2 ^ 128) :
    op .shiftLeft a b ≤ num := by
  have ha : a < 2 ^ 128 := lt_of_le_of_lt (le_shiftLeft a b) h
  have := limbs_le_two h
  have := limbs_le_two ha
  have := limbs_le_two hb
  simp only [op, opBody, Op.price, Op.eval, num]
  omega

/-- An `or` of numbers below `2^128`. -/
theorem op_or_le_num {a b : ℕ} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128) :
    op .bitwiseOr a b ≤ num := by
  have hx : a ^^^ b < 2 ^ 128 := Nat.xor_lt_two_pow ha hb
  have hn : a &&& b < 2 ^ 128 := lt_of_le_of_lt Nat.and_le_left ha
  have := limbs_le_two ha
  have := limbs_le_two hb
  have := limbs_le_two hx
  have := limbs_le_two hn
  have := limbs_le_two (Nat.xor_lt_two_pow hx hn)
  simp only [op, opBody, Op.price, Op.eval, num]
  omega

/-- `2^κ` below `2^64`. -/
theorem op_twoPow_le_word {κ : ℕ} (h : κ < 64) : op .shiftLeft 1 κ ≤ word :=
  op_shiftLeft_le_word (by rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by omega) h)
    (by omega)

/-- `x ↦ x &&& (2^64 - 1)` on `2`, the constant `g`'s lane. -/
theorem op_g_le : op .bitwiseAnd 2 18446744073709551615 ≤ word :=
  op_le_word (by decide) (by decide)

/-! ## Keys and tables -/

theorem tagKey_lt {t k : ℕ} (ht : t < 256) (hk : k < 2 ^ 64) : tagKey t k < 2 ^ 72 := by
  rw [tagKey_eq ht]
  omega

/-- A key of table `t` at a word. -/
theorem tagKey_price_le_word {t k : ℕ} (ht : t < 256) (hk : k < 2 ^ 64) :
    tagKey.c0.price t k ≤ 2 * num + body := by
  have h8 : k <<< 8 < 2 ^ 72 := by rw [Nat.shiftLeft_eq]; omega
  have := op_shiftLeft_le_num (a := k) (b := 8) (by omega) (by omega)
  have := op_or_le_num (a := k <<< 8) (b := t) (by omega) (by omega)
  rw [tagKey.c0.price_eq]
  omega

theorem dictGet_tagKey_le {t k : ℕ} (ht : t < 256) (hk : k < 2 ^ 64) :
    dictGet (tagKey t k) ≤ dget :=
  dictGet_le (by have := tagKey_lt ht hk; unfold keyLimbs; omega)

theorem dictSet_tagKey_le {t k : ℕ} (ht : t < 256) (hk : k < 2 ^ 64) :
    dictSet (tagKey t k) ≤ dset :=
  dictSet_le (by have := tagKey_lt ht hk; unfold keyLimbs; omega)

/-- Table `t` of `d` holds values at most `B`. -/
def TableBelow (d : Dict) (t B : ℕ) : Prop := ∀ k, d.get (tagKey t k) ≤ B

theorem TableBelow.of_fresh {d : Dict} {t : ℕ} (h : Fresh d t) : TableBelow d t 0 :=
  fun k ↦ (h k).le

theorem TableBelow.mono {d : Dict} {t B B' : ℕ} (h : TableBelow d t B) (hB : B ≤ B') :
    TableBelow d t B' := fun k ↦ (h k).trans hB

theorem TableBelow.of_keeps {ts : List ℕ} {d d' : Dict}
    (h : LeanVM.Extraction.AS.Direct.Keeps ts d d') {t B : ℕ}
    (ht : t < 256) (hn : t ∉ ts) (hb : TableBelow d t B) : TableBelow d' t B := fun k ↦
  (h t ht hn k).symm ▸ hb k

/-- `powTableD` writes indices up to `i + n`. -/
theorem TableBelow.powTable {t : ℕ} (ht : t < 256) :
    ∀ (n : ℕ) (d : Dict) (i : ℕ) (x : K) (B : ℕ), TableBelow d t B →
      TableBelow (LeanVM.Ram.powTableD t d n i x) t (max B (i + n))
  | 0, d, i, x, B, h => h.mono (le_max_left _ _)
  | n + 1, d, i, x, B, h => by
    rw [LeanVM.Ram.powTableD]
    refine (TableBelow.powTable ht n _ (i + 1) _ (max B (i + 1)) fun k ↦ ?_).mono (by omega)
    rw [get_set_tagKey d ht ht]
    split
    · omega
    · exact (h k).trans (le_max_left _ _)

/-! ## Table reads -/

/-- `addressIndex?` from a table of values below `2^64`. -/
theorem gLogD_price_le {d : Dict} {t κ B : ℕ} (ht : t < 256) (hB : B < 2 ^ 64)
    (hd : TableBelow d t B) (hκ : κ < 64) (a : K) : gLogD.c0.price d t κ a ≤ 451 := by
  have hk := a.lane.toNat_lt
  have hv := hd a.lane.toNat
  have := tagKey_price_le_word ht hk
  have := dictGet_tagKey_le ht hk
  have := op_le_word (o := .lessThan) (a := 0) (b := d.get (tagKey t a.lane.toNat)) (by omega)
    (by omega)
  have := op_le_word (o := .truncatedSubtract) (a := d.get (tagKey t a.lane.toNat)) (b := 1)
    (by omega) (by omega)
  have := op_twoPow_le_word hκ
  have := op_le_word (o := .lessThan) (a := d.get (tagKey t a.lane.toNat) - 1) (b := 2 ^ κ)
    (by omega) (Nat.pow_lt_pow_right (by omega) hκ)
  rw [gLogD.c0.price_eq]
  split <;> split <;> run_omega

/-- A memory read. -/
theorem readD_price_le {d : Dict} {κ B : ℕ} (hB : B < 2 ^ 64) (hd : TableBelow d tagMem B)
    (hκ : κ < 64) (mem : Vector E (2 ^ κ)) (a : K) : readD.c0.price d κ mem a ≤ 756 := by
  have := gLogD_price_le (by decide) hB hd hκ a
  have := op_twoPow_le_word hκ
  rw [readD.c0.price_eq]
  cases gLogD d tagMem κ a with
  | none => simp only []; run_omega
  | some i =>
    simp only [Vector.get.c0.price_eq]
    run_omega

/-- An address table's entry. -/
def tableEntryC : ℕ := 698

/-- `n` entries of an address table, from index `i`. -/
theorem powTableD_price_le {t : ℕ} (ht : t < 256) :
    ∀ (n : ℕ) (d : Dict) (i : ℕ) (x : K), i + n < 2 ^ 64 →
      powTableDC.price t d n i x ≤ n * tableEntryC + 76
  | 0, d, i, x, _ => by
    rw [powTableDC.price_eq]
    have := op_eq0_le_word (a := 0) (by decide)
    simp only [Nat.rec_zero]
    run_omega
  | n + 1, d, i, x, hn => by
    have ih := powTableD_price_le ht n (d.set (tagKey t x.lane.toNat) (i + 1)) (i + 1) (x * g)
      (by omega)
    have hk := x.lane.toNat_lt
    have := op_eq0_le_word (a := n + 1) (by omega)
    have := op_le_word (o := .truncatedSubtract) (a := n + 1) (b := 1) (by omega) (by decide)
    have := op_le_word (o := .add) (a := i) (b := 1) (by omega) (by decide)
    have := tagKey_price_le_word ht hk
    have := dictSet_tagKey_le ht hk
    have := op_g_le
    rw [powTableDC.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte, tableEntryC] at *
    rw [Nat.succ_mul]
    run_omega

/-! ## Powers of `g` -/

/-- `a ^ n` by squaring, `n < 2^k`: at most `k` rounds. -/
theorem powSq_price_le (a : K) : ∀ (k n : ℕ), n < 2 ^ k → k ≤ 64 →
    LeanVM.Cost.Rewrite.powSq.c0.price a n ≤ k * 656 + 76
  | 0, n, hn, _ => by
    obtain rfl : n = 0 := by omega
    rw [LeanVM.Cost.Rewrite.powSq.c0.price_eq]
    have := op_eq0_le_word (a := 0) (by decide)
    simp only [↓reduceIte]
    run_omega
  | k + 1, n, hn, hk => by
    have hn64 : n < 2 ^ 64 := lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hk)
    rw [LeanVM.Cost.Rewrite.powSq.c0.price_eq]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have := op_eq0_le_word (a := 0) (by decide)
      simp only [↓reduceIte]
      run_omega
    · have ih := powSq_price_le (a * a) k (n / 2) (by rw [pow_succ] at hn; omega) (by omega)
      have := op_eq0_le_word hn64
      have := op_le_word (o := .divide) hn64 (b := 2) (by decide)
      have := op_le_word (o := .modulo) hn64 (b := 2) (by decide)
      have := op_le_word (o := .equal) (a := n % 2) (b := 1) (by omega) (by decide)
      simp only [show n ≠ 0 by omega, ↓reduceIte, show n / 2 < n by omega]
      split <;> run_omega

/-! ## Bounding the primitives -/

open Lean Elab Tactic Meta in
/-- Adds `op o a b ≤ word` for every primitive `op o a b` of the goal whose operands `omega`
bounds below `2^64` (a shift: its result). -/
elab "bound_ops" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let r ← IO.mkRef (#[] : Array Expr)
  forEachExpr tgt fun e ↦ do
    if e.isAppOfArity ``LeanVM.Ram.Price.op 3 then r.modify (·.push e)
  let ops ← r.get
  let mut seen : Array Expr := #[]
  for e in ops do
    if seen.contains e then continue
    seen := seen.push e
    let o ← Term.exprToSyntax (e.getArg! 0)
    let a ← Term.exprToSyntax (e.getArg! 1)
    let b ← Term.exprToSyntax (e.getArg! 2)
    evalTactic (← `(tactic| first
      | have := op_le_word (o := $o) (a := $a) (b := $b) (by omega) (by omega) (by decide)
      | have := op_shiftLeft_le_word (a := $a) (b := $b) (by rw [Nat.one_shiftLeft]; omega)
          (by omega)
      | have := op_lt_le_word (a := $a) (b := $b) (by omega)
      | skip))

/-- Splits every `Option` match of the goal on a term that is not a constructor, reducing the
branches. -/
syntax "cases_opts" : tactic

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| cases_opts) => withMainContext do
    let tgt ← instantiateMVars (← getMainTarget)
    let found ← IO.mkRef (none : Option Expr)
    forEachExpr tgt fun e ↦ do
      if (← found.get).isNone then
        let t? := if e.isAppOfArity ``Option.casesOn 5 then some (e.getArg! 2)
          else if e.isAppOfArity ``Option.rec 5 then some (e.getArg! 4) else none
        if let some t := t? then
          if !(t.isAppOf ``Option.none || t.isAppOf ``Option.some) && !t.hasLooseBVars then
            found.set (some t)
    if let some t ← found.get then
      let ts ← Term.exprToSyntax t
      evalTactic (← `(tactic| (generalize $ts = x; cases x <;> try simp only [])))
      evalTactic (← `(tactic| all_goals cases_opts))

/-- `bound_by f, h`: adds `h`'s bound for every application of `f` in the goal. -/
syntax "bound_by " ident ", " term : tactic

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| bound_by $f, $h) => withMainContext do
    let n ← realizeGlobalConstNoOverloadWithInfo f
    let tgt ← instantiateMVars (← getMainTarget)
    let r ← IO.mkRef (#[] : Array Expr)
    forEachExpr tgt fun e ↦ do
      if e.getAppFn.isConstOf n && !e.hasLooseBVars then r.modify (·.push e)
    let mut seen : Array Expr := #[]
    for e in ← r.get do
      if seen.contains e then continue
      seen := seen.push e
      let es ← Term.exprToSyntax e
      let mut app ← `($h _)
      for _ in [0:5] do
        evalTactic (← `(tactic| try (have : $es ≤ _ := $app)))
        app ← `($app _)

/-! ## Cells -/

theorem cellOfLane_lt (odd : Bool) {l : ℕ} (hl : l < 25) :
    (cellOfLane odd l).1 < 64 ∧ (cellOfLane odd l).2 < 2 := by
  unfold cellOfLane
  split_ifs <;> simp only [] <;> omega

/-- `cellOfLane odd l`, `l < 25`. -/
theorem cellOfLane_price_le (odd : Bool) {l : ℕ} (hl : l < 25) :
    cellOfLane.c0.price odd l ≤ 320 := by
  rw [cellOfLane.c0.price_eq]
  bound_ops
  split_ifs <;> run_omega

/-- A lane of `stateOfCellsD`, a cell's read within `83`. -/
theorem stateOfCellsLam0_price_le (cells : Fin 13 → E) {pcells : Fin 13 → ℕ}
    (hp : ∀ c, pcells c ≤ 83) (odd : Bool) (l : Fin 25) :
    stateOfCellsD.c0.lam0.price cells pcells odd l ≤ 707 := by
  have hl := l.isLt
  have := cellOfLane_lt odd hl
  have := cellOfLane_price_le odd hl
  have := hp ⟨(cellOfLane odd l).1 % 13, Nat.mod_lt _ (by decide)⟩
  rw [stateOfCellsD.c0.lam0.price_eq]
  bound_ops
  split_ifs <;> run_omega

/-- `stateOfCellsD cells odd`. -/
theorem stateOfCells_price_le (cells : Fin 13 → E) {pcells : Fin 13 → ℕ}
    (hp : ∀ c, pcells c ≤ 83) (odd : Bool) :
    stateOfCellsD.c0.price cells pcells odd ≤ 29684 := by
  rw [stateOfCellsD.c0.price_eq, length_ofFnFrom]
  grw [ofFnFrom_zero_le _ _ (by decide) fun l ↦
    add_capture_le (stateOfCellsLam0_price_le cells hp odd l)]
  simp only [loop, arrOfList, A]
  run_omega

/-- `cellLanes odd c`, `c < 13`. -/
theorem cellLanes_price_le (odd : Bool) {c : ℕ} (hc : c < 13) :
    cellLanes.c0.price odd c ≤ 400 := by
  rw [cellLanes.c0.price_eq]
  bound_ops
  split_ifs <;> run_omega

/-- `cellsOfState s odd c`. -/
theorem cellsOfState_price_le (s : KeccakState) (odd : Bool) (c : Fin 13) :
    cellsOfState.c0.price s odd c ≤ 1152 := by
  have := cellLanes_price_le odd c.isLt
  rw [cellsOfState.c0.price_eq]
  cases (cellLanes odd c).1 <;> cases (cellLanes odd c).2 <;> simp only [] <;> run_omega

/-- `cellsAgree` over the cells `cs`, an output cell's read within `83`. -/
theorem cellsAgree_price_le (s : KeccakState) (outOdd : Bool) (output : Fin 13 → E)
    {poutput : Fin 13 → ℕ} (hp : ∀ c, poutput c ≤ 83) {count : ℕ} (hc : count < 2 ^ 64) :
    ∀ cs : List (Fin 13), cellsAgreeC.price s outOdd output poutput count cs ≤
      cs.length * 4985 + 54
  | [] => by rw [cellsAgreeC.price_eq]; simp only [List.length_nil]; run_omega
  | c :: cs => by
    have ih := cellsAgree_price_le s outOdd output hp hc cs
    have := cellsOfState_price_le s outOdd c
    have := hp c
    have := op_lt_le_word (a := c.val) hc
    rw [cellsAgreeC.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, Nat.succ_mul]
    split_ifs <;> run_omega

theorem cellCount_le (c : KeccakOutputCells) : c.cellCount ≤ 13 := by
  cases c <;> decide

/-- `Keccak-f`'s check on the cells: the state, Keccak-f, the cells compared. -/
theorem keccakCellsOK_price_le (input : Fin 13 → E) {pinput : Fin 13 → ℕ}
    (hi : ∀ c, pinput c ≤ 83) (inOdd : Bool) (output : Fin 13 → E) {poutput : Fin 13 → ℕ}
    (ho : ∀ c, poutput c ≤ 83) (outOdd : Bool) (outCells : KeccakOutputCells) :
    keccakCellsOKC.price KConsts.std input pinput inOdd output poutput outOdd outCells ≤
      8890214 := by
  have := stateOfCells_price_le input hi inOdd
  have := keccakFD_price_le_rounds (rho := keccakRho) (by decide) keccakRC
    (stateOfCellsD input inOdd)
  have := cellsAgree_price_le (keccakFD keccakRho keccakRC (stateOfCellsD input inOdd)) outOdd
    output ho (count := outCells.cellCount) (by have := cellCount_le outCells; omega)
    (List.finRange 13)
  rw [keccakCellsOKC.price_eq]
  simp only [show KConsts.std.rho = keccakRho from rfl, show KConsts.std.rc = keccakRC from rfl,
    show KConsts.std.cells = List.finRange 13 from rfl, KeccakOutputCells.cellCount.c0.price_eq,
    List.length_finRange, show keccakRC.length = 24 from rfl] at *
  cases outCells <;> dsimp only at * <;> run_omega

/-- An input cell's offset (`keccakInputCellOffset`, the operand `om`'s entries read). -/
theorem inOffset_price_le (om : Fin 4 → K) (otail ob8 ocap : K) (c : Fin 13) :
    execDC.lam0.price om otail ob8 ocap c ≤ 3338 := by
  have hc := c.isLt
  have h1 := powSq_price_le g 4 (c.val - 4) (by omega) (by omega)
  have h2 := powSq_price_le g 4 (c.val - 9) (by omega) (by omega)
  have := op_g_le
  rw [execDC.lam0.price_eq, keccakInputCellOffset.c0.price_eq]
  simp only [execDC.lam0.lam0.price_eq]
  bound_ops
  split_ifs <;> run_omega

/-- An output cell's offset, `g ^ c * oout`. -/
theorem outOffset_price_le (oout : K) (c : Fin 13) : execDC.lam1.price oout c ≤ 3006 := by
  have := powSq_price_le g 4 c.val (by omega) (by omega)
  have := op_g_le
  rw [execDC.lam1.price_eq]
  run_omega

/-- `readCellsD` over the cells `cs`, an offset within `P`. -/
theorem readCellsD_price_le {d : Dict} {κ B : ℕ} (hB : B < 2 ^ 64) (hd : TableBelow d tagMem B)
    (hκ : κ < 64) (mem : Vector E (2 ^ κ)) (fp : K) (offset : Fin 13 → K)
    {poffset : Fin 13 → ℕ} {P : ℕ} (hp : ∀ c, poffset c ≤ P) {count : ℕ}
    (hc : count < 2 ^ 64) :
    ∀ cs : List (Fin 13), readCellsDC.price d κ mem fp offset poffset count cs ≤
      cs.length * (P + 9392) + 7277
  | [] => by
    rw [readCellsDC.price_eq, length_ofFnFrom]
    simp only [readCellsDC.lam0.price_eq]
    grw [ofFnFrom_zero_le (c := 62) _ _ (by decide) fun _ ↦ by run_omega]
    simp only [List.length_nil, loop, arrOfList, A]
    run_omega
  | c :: cs => by
    have ih := readCellsD_price_le hB hd hκ mem fp offset hp hc cs
    have := hp c
    have := op_lt_le_word (a := c.val) hc
    have := readD_price_le hB hd hκ mem (fp * offset c)
    rw [readCellsDC.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, length_ofFnFrom]
    rw [Nat.succ_mul]
    split_ifs
    · cases_opts
      all_goals try grw [ofFnFrom_zero_le (c := 117) _ _ (by decide) fun c' ↦ add_capture_le (by
        rw [readCellsDC.lam1.price_eq]; bound_ops; split_ifs <;> run_omega)]
      all_goals try simp only [loop, arrOfList, A]
      all_goals run_omega
    · run_omega

/-- `Keccak-f`'s check on two cell arrays. -/
theorem keccakCellsOK_lam2_le (vi vo : Fin 13 → E) (inOdd outOdd : Bool)
    (outCells : KeccakOutputCells) :
    keccakCellsOKC.price KConsts.std vi (fun a ↦ execDC.lam2.price vi a + capture 1) inOdd vo
      (fun a ↦ execDC.lam2.price vo a + capture 1) outOdd outCells ≤ 8890214 := by
  refine keccakCellsOK_price_le vi (fun c ↦ ?_) inOdd vo (fun c ↦ ?_) outOdd outCells <;>
    rw [execDC.lam2.price_eq] <;> run_omega

/-! ## The step -/

/-- `derefSource mode r v`. -/
theorem derefSource_price_le (mode : DerefMode) (r : Registers K) (v : E) :
    derefSource.c0.price mode r v ≤ 1800 := by
  have := powSq_price_le g 2 2 (by decide) (by decide)
  have := op_g_le
  rw [derefSource.c0.price_eq]
  cases mode <;> dsimp only <;> run_omega

/-- An instruction's execution, `KECCAK` the dearest: both cell lists read, Keccak-f. -/
theorem execD_price_le {d : Dict} {κ B : ℕ} (hB : B < 2 ^ 64) (hd : TableBelow d tagMem B)
    (hκ : κ < 64) (mem : Vector E (2 ^ κ)) (r : Registers K) (i : LeanIsaInstruction) :
    execDC.price d KConsts.std κ mem r i ≤ 9236200 := by
  have hR := readD_price_le hB hd hκ mem
  rw [execDC.price_eq]
  cases i with
  | xor oA oB oC =>
    have := hR (r.fp * oA); have := hR (r.fp * oB); have := hR (r.fp * oC); have := op_g_le
    dsimp only
    cases_opts <;> (try split_ifs) <;> run_omega
  | mulNative oA oB oC =>
    have := hR (r.fp * oA); have := hR (r.fp * oB); have := hR (r.fp * oC); have := op_g_le
    dsimp only
    cases_opts <;> (try split_ifs) <;> run_omega
  | setConstant o k =>
    have := hR (r.fp * o); have := op_g_le
    dsimp only
    cases_opts <;> (try split_ifs) <;> run_omega
  | deref o1 o2 o3 mode =>
    have := op_g_le
    dsimp only
    cases_opts <;> (try split_ifs) <;> (try simp only [derefAddr.c0.price_eq]) <;>
      bound_by readD.c0.price, hR <;> bound_by derefSource.c0.price, derefSource_price_le <;>
      run_omega
  | jump oc od of =>
    have := hR (r.fp * oc); have := hR (r.fp * od); have := hR (r.fp * of); have := op_g_le
    dsimp only
    cases_opts <;> (try split_ifs) <;> run_omega
  | keccak om otail ob8 ocap oout inOdd outOdd outCells =>
    have hc := cellCount_le outCells
    have := readCellsD_price_le hB hd hκ mem r.fp (keccakInputCellOffset om otail ob8 ocap)
      (fun c ↦ add_capture_le (inOffset_price_le om otail ob8 ocap c) (k := 4)) (count := 13)
      (by decide)
      (List.finRange 13)
    have := readCellsD_price_le hB hd hκ mem r.fp (fun c ↦ g ^ c.val * oout)
      (fun c ↦ add_capture_le (outOffset_price_le oout c) (k := 1)) (count := outCells.cellCount)
      (by omega) (List.finRange 13)
    have := op_g_le
    dsimp only
    simp only [show KConsts.std.cells = List.finRange 13 from rfl, List.length_finRange,
      KeccakOutputCells.cellCount.c0.price_eq] at *
    cases_opts <;> (try split_ifs) <;> bound_by keccakCellsOKC.price, keccakCellsOK_lam2_le <;>
      cases outCells <;> (try dsimp only) <;> run_omega

/-- A step: the instruction's index from table `tagCode`, its execution. -/
theorem stepD_price_le {d : Dict} {κ B : ℕ} (hB : B < 2 ^ 64) (hd : TableBelow d tagMem B)
    (hκ : κ < 64) {C : ℕ} (hC : C < 2 ^ 64) (hc : TableBelow d tagCode C)
    (prog : LeanIsaProgram) (mem : Vector E (2 ^ κ)) (r : Registers K) :
    stepD.c0.price d KConsts.std prog κ mem r ≤ 9236974 := by
  have hℓ : prog.logSize < 64 := by have := prog.logSize_le; unfold maxLogBytecode at this; omega
  have := gLogD_price_le (by decide) hC hc hℓ r.pc
  rw [stepD.c0.price_eq]
  cases_opts
  · run_omega
  · rename_i i
    have := execD_price_le hB hd hκ mem r (prog.instructions i)
    run_omega

/-- A round of the halting loop. -/
def loopRoundC : ℕ := 9237600

/-- The halting loop, `fuel` steps from step `n`. -/
theorem haltLoopD_price_le {d : Dict} {κ B : ℕ} (hB : B < 2 ^ 64) (hd : TableBelow d tagMem B)
    (hκ : κ < 64) {C : ℕ} (hC : C < 2 ^ 64) (hc : TableBelow d tagCode C)
    (prog : LeanIsaProgram) (mem : Vector E (2 ^ κ)) (fin : Registers K) :
    ∀ (fuel n : ℕ) (r : Registers K), n + fuel < 2 ^ 64 →
      haltLoopDC.price d KConsts.std prog κ mem fin fuel n r ≤ fuel * loopRoundC + 275
  | 0, n, r, _ => by
    have := op_eq0_le_word (a := 0) (by decide)
    rw [haltLoopDC.price_eq]
    simp only [Nat.rec_zero]
    split_ifs <;> run_omega
  | fuel + 1, n, r, hn => by
    have := op_eq0_le_word (a := fuel + 1) (by omega)
    have := op_le_word (o := .truncatedSubtract) (a := fuel + 1) (b := 1) (by omega) (by decide)
    have := op_le_word (o := .add) (a := n) (b := 1) (by omega) (by decide)
    have := stepD_price_le hB hd hκ hC hc prog mem r
    rw [haltLoopDC.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte, Nat.succ_mul, loopRoundC]
    split_ifs
    all_goals first
      | run_omega
      | (cases_opts
         · run_omega
         · rename_i r'
           have := haltLoopD_price_le hB hd hκ hC hc prog mem fin fuel (n + 1) r' (by omega)
           simp only [loopRoundC] at this
           run_omega)

/-! ## A stack's execution -/

/-- What the run's price needs of the layout: `buildLayoutLite`'s facts (sizes at most `2^30`,
six tables, every offset below `2^48`), the step cap at most `2^30`. -/
structure RunShape (lay : LayoutLite) : Prop where
  facts : LeanVM.Cost.Bounds.LayoutFacts lay
  steps : stepCapLite lay ≤ 2 ^ 30

theorem RunShape.memory {lay : LayoutLite} (hs : RunShape lay) : lay.logMemory ≤ 30 :=
  hs.facts.logMemory_le

theorem RunShape.bytecode {lay : LayoutLite} (hs : RunShape lay) : lay.logBytecode ≤ 30 :=
  hs.facts.logBytecode_le

theorem RunShape.heights {lay : LayoutLite} (hs : RunShape lay) :
    ∀ x ∈ lay.tableLogHeights, x ≤ 30 :=
  hs.facts.heights_le

theorem RunShape.tables {lay : LayoutLite} (hs : RunShape lay) :
    lay.tableLogHeights.length ≤ 6 :=
  hs.facts.heights_length

theorem RunShape.index {lay : LayoutLite} (hs : RunShape lay) (c : ℕ) :
    (lay.placement c).index < 2 ^ 48 :=
  hs.facts.index_lt c

/-- A memory word read from the stack. -/
theorem memoryImage_price_le {lay : LayoutLite} (hs : RunShape lay) {μ : ℕ}
    (q : Vector K (2 ^ μ)) (a : Fin (2 ^ lay.logMemory)) :
    memoryImageLite.c0.price lay q a ≤ 2400 := by
  have ha : a.val < 2 ^ 30 := lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by omega) hs.memory)
  have := hs.index LeanVM.Protocol.Verifier.memory0
  have := hs.index LeanVM.Protocol.Verifier.memory1
  have h0 := getD_le lay.placements (i := LeanVM.Protocol.Verifier.memory0) (by decide) none
  have h1 := getD_le lay.placements (i := LeanVM.Protocol.Verifier.memory1) (by decide) none
  rw [memoryImageLite.c0.price_eq]
  bound_ops
  simp only [nth_eq, LeanVM.Protocol.Verifier.memory0, LeanVM.Protocol.Verifier.memory1] at *
  cases_opts <;> run_omega

/-- The public input's words. -/
theorem word01_price_le (p : PublicInput) :
    PublicInput.word0.c0.price p ≤ 400 ∧ PublicInput.word1.c0.price p ≤ 400 := by
  rw [PublicInput.word0.c0.price_eq, PublicInput.word1.c0.price_eq]
  simp only [Fin.ofNat.c0.price_eq]
  bound_ops
  constructor <;> run_omega

/-- The boundary's check: the memory's size, its first two words. -/
theorem boundary_price_le {lay : LayoutLite} (hs : RunShape lay) (input : PublicInput) {μ : ℕ}
    (q : Vector K (2 ^ μ)) : boundaryOfStack.c0.price input lay q ≤ 12500 := by
  have := hs.memory
  have := word01_price_le input
  have h1 : op .lessThan lay.logMemory minLogMem ≤ word := op_lt_le_word (by decide)
  have h2 : op .lessThan maxLogMem lay.logMemory ≤ word := op_lt_le_word (by omega)
  rw [boundaryOfStack.c0.price_eq]
  by_cases hm : minLogMem ≤ lay.logMemory ∧ lay.logMemory ≤ maxLogMem
  · rw [dite_eq_left_of_eq_true (eq_true hm)]
    bound_by memoryImageLite.c0.price, memoryImage_price_le hs
    split_ifs <;> run_omega
  · rw [dite_eq_right_of_eq_false (eq_false hm)]
    split_ifs <;> run_omega

/-- The memory vector: two entries a word. -/
theorem memoryVec_price_le {lay : LayoutLite} (hs : RunShape lay) {μ : ℕ}
    (q : Vector K (2 ^ μ)) :
    memoryVec.c0.price lay q ≤ 2 ^ lay.logMemory * 652 + 2700 := by
  have hm := hs.memory
  have h2 : 2 ^ lay.logMemory ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hm
  have := hs.index LeanVM.Protocol.Verifier.memory0
  have := hs.index LeanVM.Protocol.Verifier.memory1
  have h0 := getD_le lay.placements (i := LeanVM.Protocol.Verifier.memory0) (by decide) none
  have h1 := getD_le lay.placements (i := LeanVM.Protocol.Verifier.memory1) (by decide) none
  have := op_twoPow_le_word (κ := lay.logMemory) (by omega)
  rw [memoryVec.c0.price_eq, length_ofFnFrom]
  grw [ofFnFrom_zero_le (c := 188) _ _ (by omega) fun i ↦ add_capture_le (by
    have := i.isLt
    rw [memoryVec.c0.lam0.price_eq]
    bound_ops
    run_omega)]
  have e0 : LeanVM.Protocol.Verifier.memory0 = 0 := rfl
  have e1 : LeanVM.Protocol.Verifier.memory1 = 1 := rfl
  simp only [nth_eq, loop_eq, arrOfList, A, e0, e1] at *
  cases_opts <;> run_omega

/-- The final registers: `g^(2^ℓ - 1)` by squaring. -/
theorem pcFinal_price_le (prog : LeanIsaProgram) :
    LeanIsaProgram.pcFinal.c0.price prog ≤ 20000 := by
  have hℓ := prog.logSize_le
  unfold maxLogBytecode at hℓ
  have h2 : 2 ^ prog.logSize ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hℓ
  have := powSq_price_le g 30 (2 ^ prog.logSize - 1) (by omega) (by omega)
  have := op_g_le
  rw [LeanIsaProgram.pcFinal.c0.price_eq]
  bound_ops
  run_omega

private theorem foldr_add_eq (l : List ℕ) : List.foldr (fun x1 x2 ↦ x1 + x2) 0 l = l.sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.foldr_cons, ih, List.sum_cons]

/-- A sum of numbers whose total is below `2^64`. -/
theorem sumNat_price_le : ∀ l : List ℕ, l.sum < 2 ^ 64 →
    List.sum.c1.price l ≤ loop l.length 47 + 102
  | [], _ => by
    rw [List.sum.c1.price_eq, List.foldr.c0.price_eq]
    simp only [List.length_nil, loop]
    run_omega
  | x :: l, h => by
    have ih := sumNat_price_le l (by simp at h; omega)
    have := op_le_word (o := .add) (a := x) (b := l.sum) (by simp at h; omega)
      (by simp at h; omega)
    rw [List.sum.c1.price_eq] at ih ⊢
    rw [List.foldr.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, loop_succ, foldr_add_eq]
    rw [List.sum.c1.lam0.price_eq]
    run_omega

theorem sum_map_pow_le : ∀ l : List ℕ, (∀ x ∈ l, x ≤ 30) →
    (l.map fun x ↦ 2 ^ x).sum ≤ l.length * 2 ^ 30
  | [], _ => by simp
  | x :: l, h => by
    have := sum_map_pow_le l fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have := Nat.pow_le_pow_right (show 0 < 2 by omega) (h x List.mem_cons_self)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- The step cap: the tables' sizes summed, the memory's and the bytecode's. -/
theorem stepCap_price_le {lay : LayoutLite} (hs : RunShape lay) :
    stepCapLite.c0.price lay ≤ 7000 := by
  have hm := hs.memory
  have hb := hs.bytecode
  have ht := hs.tables
  have hsum := sum_map_pow_le _ hs.heights
  have h2m : 2 ^ lay.logMemory ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hm
  have h2b : 2 ^ lay.logBytecode ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hb
  have hS := sumNat_price_le (lay.tableLogHeights.map fun x ↦ 2 ^ x) (by
    have := Nat.mul_le_mul_right (2 ^ 30) ht; omega)
  have hl := loop_mono (c := 47) (c' := 47)
    (show (lay.tableLogHeights.map fun x ↦ 2 ^ x).length ≤ 6 by simpa using ht) le_rfl
  have hM := map_le (fun x ↦ 2 ^ x) (fun x ↦ stepCapLite.c0.lam0.price x + capture 0)
    (c := 47)
    lay.tableLogHeights fun x hx ↦ add_capture_le (by
      have := hs.heights x hx
      rw [stepCapLite.c0.lam0.price_eq]
      have := op_twoPow_le_word (κ := x) (by omega)
      run_omega)
  have hl' := loop_mono (c := 47) (c' := 47) ht le_rfl
  rw [stepCapLite.c0.price_eq]
  bound_ops
  simp only [loop] at *
  run_omega

/-- **The run within the model's closed form** (`candidateM_le`): `runStepM` per step of the cap,
`memPerM` per memory word, `codePerM` per instruction, `candBaseM`, from empty address tables. -/
theorem candidateD_price_le {lay : LayoutLite} (hs : RunShape lay) {d : Dict}
    (hm : Fresh d tagMem) (hc : Fresh d tagCode) (prog : LeanIsaProgram) (input : PublicInput)
    (q : Vector K (2 ^ lay.stackLog)) :
    candidateDC.price d KConsts.std prog input lay q ≤ stepCapLite lay * runStepM +
      2 ^ lay.logMemory * memPerM + 2 ^ prog.logSize * codePerM + candBaseM := by
  obtain ⟨-, e₁, e₂, e₃, e₄⟩ := runner_eq
  have hκ := hs.memory
  have hℓ := prog.logSize_le
  unfold maxLogBytecode at hℓ
  have hS := hs.steps
  have h2m : 2 ^ lay.logMemory ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hκ
  have h2ℓ : 2 ^ prog.logSize ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hℓ
  have hd₁ := TableBelow.powTable (t := tagMem) (by decide) (2 ^ lay.logMemory) d 0 1 0
    (TableBelow.of_fresh hm)
  have hc₁ := TableBelow.of_keeps (keeps_powTableD (t := tagMem) (by decide) d (2 ^ lay.logMemory)
    0 1) (t := tagCode) (by decide) (by decide) (TableBelow.of_fresh hc)
  have hd₂ := TableBelow.of_keeps (keeps_powTableD (t := tagCode) (by decide)
    (powTableD tagMem d (2 ^ lay.logMemory) 0 1) (2 ^ prog.logSize) 0 1) (t := tagMem) (by decide)
    (by decide) hd₁
  have hc₂ := TableBelow.powTable (t := tagCode) (by decide) (2 ^ prog.logSize)
    (powTableD tagMem d (2 ^ lay.logMemory) 0 1) 0 1 0 hc₁
  have := powTableD_price_le (t := tagMem) (by decide) (2 ^ lay.logMemory) d 0 1 (by omega)
  have := powTableD_price_le (t := tagCode) (by decide) (2 ^ prog.logSize)
    (powTableD tagMem d (2 ^ lay.logMemory) 0 1) 0 1 (by omega)
  have := haltLoopD_price_le (B := max 0 (0 + 2 ^ lay.logMemory))
    (C := max 0 (0 + 2 ^ prog.logSize)) (by omega) hd₂ (by omega) (by omega) hc₂ prog
    (memoryVec lay q) (Registers.final prog) (stepCapLite lay) 0 Registers.initial (by omega)
  have := memoryVec_price_le hs q
  have := pcFinal_price_le prog
  have := stepCap_price_le hs
  have := boundary_price_le hs input q
  have := op_twoPow_le_word (κ := lay.logMemory) (by omega)
  have := op_twoPow_le_word (κ := prog.logSize) (by omega)
  have := op_lt_le_word (a := lay.logMemory) (b := 64) (by decide)
  rw [candidateDC.price_eq, e₁, e₂, e₃, e₄]
  simp only [tableEntryC, loopRoundC] at *
  split_ifs <;> cases_opts <;> run_omega

/-- **The run in the stack's size**: with the step cap, the memory and the program within the
stack, about `2^23.2` per stack word. -/
theorem candidateD_price_le_stack {lay : LayoutLite} (hs : RunShape lay) {d : Dict}
    (hm : Fresh d tagMem) (hc : Fresh d tagCode) (prog : LeanIsaProgram) (input : PublicInput)
    (q : Vector K (2 ^ lay.stackLog)) (hS : stepCapLite lay ≤ 2 ^ lay.stackLog)
    (hκ : lay.logMemory ≤ lay.stackLog) (hℓ : prog.logSize ≤ lay.stackLog) :
    candidateDC.price d KConsts.std prog input lay q ≤ 2 ^ lay.stackLog * 9360206 + 535353 := by
  obtain ⟨-, e₁, e₂, e₃, e₄⟩ := runner_eq
  calc _ ≤ _ := candidateD_price_le hs hm hc prog input q
    _ ≤ 2 ^ lay.stackLog * runStepM + 2 ^ lay.stackLog * memPerM +
        2 ^ lay.stackLog * codePerM + candBaseM := by
      gcongr
    _ = _ := by rw [e₁, e₂, e₃, e₄]; ring

/-! ## The layout the sizes' check admits -/

open LeanVM.Extraction.AS in
/-- The sizes' check builds its layout, within the stack's bounds. -/
theorem built_of_decSizesL {bc : List K} {h : List LeanVM.Protocol.EndToEnd.Sound.EvP}
    {lay : LayoutLite} {ρ : ℕ} (hd : decSizesL bc h = some (lay, ρ)) :
    ∃ lm rows, buildLayoutLite bc lm rows = some lay ∧
      LeanVM.Parameters.Whir.minLogStack ≤ lay.stackLog ∧
      lay.stackLog ≤ LeanVM.Parameters.Whir.maxLogStack := by
  unfold decSizesL at hd
  obtain ⟨ann, -, hd⟩ := Option.bind_eq_some_iff.mp hd
  unfold sizesOfL at hd
  dsimp only at hd
  split_ifs at hd with h1 h2
  obtain ⟨lay', hb, hd⟩ := Option.bind_eq_some_iff.mp hd
  split_ifs at hd with h3
  cases hd
  exact ⟨_, _, hb, h3⟩

open LeanVM.Extraction.AS in
/-- **The run's layout facts from the sizes' check**: its shape, the step cap, the memory and
the program within the stack. -/
theorem runShape_of_decSizesL {prog : LeanIsaProgram}
    {h : List LeanVM.Protocol.EndToEnd.Sound.EvP} {lay : LayoutLite} {ρ : ℕ}
    (hd : decSizesL (bytecodeWordsF prog) h = some (lay, ρ)) :
    RunShape lay ∧ stepCapLite lay ≤ 2 ^ lay.stackLog ∧ lay.logMemory ≤ lay.stackLog ∧
      prog.logSize ≤ lay.stackLog ∧ lay.stackLog ≤ 30 := by
  obtain ⟨lm, rows, hb, -, h30⟩ := built_of_decSizesL hd
  have h30' : lay.stackLog ≤ 30 := h30
  obtain ⟨hf, hl⟩ := LeanVM.Cost.Bounds.buildLayoutLite_facts hb
  have hS := stepCapLite_le_stack hb
  have hκ := logMemory_lt_stackLog hb
  have hβ := logBytecode_lt_stackLog hb
  rw [bytecodeWordsF_eq, LeanVM.Protocol.EndToEnd.Front.log2Strict_length_bytecodeWords] at hl
  have hlb : prog.logSize = lay.logBytecode := by
    have := Option.some.inj hl
    simp only [LeanVM.Protocol.Verifier.busBits] at this
    omega
  refine ⟨⟨hf, hS.trans (Nat.pow_le_pow_right (by omega) h30')⟩, hS, hκ.le, by omega, h30'⟩

open LeanVM.Extraction.AS in
/-- **The run after the sizes' check**, from empty address tables: `2^23.2` per stack word. -/
theorem candidateD_price_le_of_decSizesL {prog : LeanIsaProgram}
    {h : List LeanVM.Protocol.EndToEnd.Sound.EvP} {lay : LayoutLite} {ρ : ℕ}
    (hd : decSizesL (bytecodeWordsF prog) h = some (lay, ρ)) {d : Dict} (hm : Fresh d tagMem)
    (hc : Fresh d tagCode) (input : PublicInput) (q : Vector K (2 ^ lay.stackLog)) :
    candidateDC.price d KConsts.std prog input lay q ≤ 2 ^ lay.stackLog * 9360206 + 535353 :=
  have ⟨hs, hS, hκ, hℓ, _⟩ := runShape_of_decSizesL hd
  candidateD_price_le_stack hs hm hc prog input q hS hκ hℓ

end

end LeanVM.Ram.Price.Ext
