/-
  LeanVM.Protocol.EndToEnd.Complete.FlushesC

  The verifier's instruction tables restated with symbolic coefficients, and the polynomials of
  their flushes as lists of terms, before the leanISA instance.
-/

module

public import LeanVM.Protocol.Spine.Instance
public import LeanVM.Parameters.MulN
public import Statement.Verifier.Layout
import LeanVM.KernelRfl

/-!
# The verifier tables, symbolically

The part of `Complete/Flushes.lean` that reads only the verifier's tables (`Verifier.tables`): the
polynomials as lists of terms (`Terms`, `termsEval`) and their canonical form (`canon`), the tables
restated with symbolic coefficients (`FormC`, `FlushesC`, `flushesC`), which the transcription is
by unfolding (`refSide_eq`), and their evaluation on a row (`refSide_eval`). The comparison with
the leanISA instance is in `Flushes.lean`; the guest's `verify_tables` proofs read only this part,
so they build beside the instance.
-/

namespace LeanVM.Protocol.EndToEnd.Complete

open LeanVM.Parameters LeanVM.Arithmetization LeanVM.Protocol LeanVM.Protocol.Verifier
open CompPoly CPoly

@[expose] public section

/-! ## Polynomials as lists of terms -/

/-- A polynomial as a list of terms: a monomial (column indices, with repetition) and its
coefficient. -/
abbrev Terms (R : Type) : Type := List (List ℕ × R)

/-- The value of a list of terms at an assignment of the columns. -/
def termsEval {R : Type} [CommRing R] (r : ℕ → R) (l : Terms R) : R :=
  (l.map fun t ↦ t.2 * (t.1.map r).prod).sum

section TermsEval

variable {R : Type} [CommRing R] (r : ℕ → R)

@[simp] theorem termsEval_nil : termsEval r ([] : Terms R) = 0 := rfl

@[simp] theorem termsEval_cons (t : List ℕ × R) (l : Terms R) :
    termsEval r (t :: l) = t.2 * (t.1.map r).prod + termsEval r l := by
  simp [termsEval]

theorem termsEval_append (a b : Terms R) :
    termsEval r (a ++ b) = termsEval r a + termsEval r b := by
  simp [termsEval]

/-- The product of two lists of terms. -/
def termsMul (a b : Terms R) : Terms R :=
  a.flatMap fun s ↦ b.map fun t ↦ (s.1 ++ t.1, s.2 * t.2)

theorem termsEval_map_mul (s : List ℕ × R) (b : Terms R) :
    termsEval r (b.map fun t ↦ (s.1 ++ t.1, s.2 * t.2)) =
      s.2 * (s.1.map r).prod * termsEval r b := by
  induction b with
  | nil => simp
  | cons t b ihb =>
    simp only [List.map_cons, termsEval_cons, List.map_append, List.prod_append, ihb]
    ring

theorem termsEval_termsMul (a b : Terms R) :
    termsEval r (termsMul a b) = termsEval r a * termsEval r b := by
  induction a with
  | nil => simp [termsMul]
  | cons s a ih =>
    simp only [termsMul, List.flatMap_cons, termsEval_append, termsEval_cons] at ih ⊢
    rw [ih, termsEval_map_mul, add_mul]

end TermsEval

/-- `x * y` in `K`, without the product when a factor is `1`, and otherwise on words (`mulN`): what
the kernel's decisions evaluate, by native operations on `ℕ`. -/
def mulK (x y : K) : K :=
  if x = 1 then y else if y = 1 then x else K.ofBits (mulN x.toBitVec.toNat y.toBitVec.toNat)

theorem mulK_eq (x y : K) : mulK x y = x * y := by
  unfold mulK
  split_ifs with hx hy
  · rw [hx, one_mul]
  · rw [hy, mul_one]
  · rw [K.mul_eq_ofBits_mulN]

/-- `termsMul` over `K`, its coefficients multiplied by `mulK`. -/
def termsMulK (a b : Terms K) : Terms K :=
  a.flatMap fun s ↦ b.map fun t ↦ (s.1 ++ t.1, mulK s.2 t.2)

theorem termsMulK_eq (a b : Terms K) : termsMulK a b = termsMul a b := by
  simp only [termsMulK, termsMul, mulK_eq]

/-- Lifting the coefficients evaluates as lifting the value. -/
theorem termsEval_map_ofK (r : ℕ → K) (l : Terms K) :
    termsEval (fun i ↦ ofK (r i)) (l.map fun u ↦ (u.1, ofK u.2)) = ofK (termsEval r l) := by
  induction l with
  | nil => simp
  | cons u l ih =>
    simp only [List.map_cons, termsEval_cons, ih, ofK_add, ofK_mul]
    congr 2
    induction u.1 with
    | nil => simp
    | cons i m ihm => simp only [List.map_cons, List.prod_cons, ihm, ofK_mul]

/-! ## The canonical form -/

/-- Lexicographic order on monomials. -/
def monoLt : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => decide (a < b) || (decide (a = b) && monoLt as bs)

/-- Insert an index into a sorted monomial. -/
def monoInsert (i : ℕ) : List ℕ → List ℕ
  | [] => [i]
  | j :: js => if i ≤ j then i :: j :: js else j :: monoInsert i js

/-- Sort a monomial's indices (insertion sort). -/
def monoSort : List ℕ → List ℕ
  | [] => []
  | i :: is => monoInsert i (monoSort is)

theorem monoSort_perm : ∀ m : List ℕ, (monoSort m).Perm m := by
  have hins : ∀ (i : ℕ) (m : List ℕ), (monoInsert i m).Perm (i :: m) := by
    intro i m
    induction m with
    | nil => rfl
    | cons j js ih =>
      unfold monoInsert
      split_ifs
      · rfl
      · exact (ih.cons j).trans (List.Perm.swap i j js)
  intro m
  induction m with
  | nil => rfl
  | cons i is ih => exact (hins i _).trans (ih.cons i)

/-- Insert a term into a list sorted by monomial, adding into an equal monomial's
coefficient. -/
def insertTerm (t : List ℕ × K) : Terms K → Terms K
  | [] => [t]
  | u :: us =>
    if u.1 = t.1 then (u.1, u.2 + t.2) :: us
    else if monoLt t.1 u.1 then t :: u :: us else u :: insertTerm t us

/-- The canonical form of a list of terms: monomials sorted, gathered in lexicographic order,
zero coefficients dropped. -/
def canon (l : Terms K) : Terms K :=
  ((l.map fun t ↦ (monoSort t.1, t.2)).foldr insertTerm []).filter fun t ↦ decide (t.2 ≠ 0)

theorem termsEval_insertTerm (r : ℕ → K) (t : List ℕ × K) :
    ∀ l : Terms K, termsEval r (insertTerm t l) = t.2 * (t.1.map r).prod + termsEval r l
  | [] => by simp [insertTerm]
  | u :: us => by
    unfold insertTerm
    split_ifs with h1 h2
    · simp only [termsEval_cons, h1]; ring
    · simp
    · simp only [termsEval_cons, termsEval_insertTerm r t us]; ring

/-- **Evaluation is invariant under the canonical form.** -/
theorem termsEval_canon (r : ℕ → K) (l : Terms K) : termsEval r (canon l) = termsEval r l := by
  have hf : ∀ m : Terms K, termsEval r (m.filter fun t ↦ decide (t.2 ≠ 0)) = termsEval r m := by
    intro m
    induction m with
    | nil => rfl
    | cons t m ih =>
      rw [List.filter_cons]
      split
      · rw [termsEval_cons, termsEval_cons, ih]
      · rename_i h
        have h0 : t.2 = 0 := by simpa using h
        rw [ih, termsEval_cons, h0, zero_mul, zero_add]
  have hfold : ∀ m : Terms K, termsEval r (m.foldr insertTerm []) = termsEval r m := by
    intro m
    induction m with
    | nil => rfl
    | cons t m ih => rw [List.foldr_cons, termsEval_insertTerm, ih, termsEval_cons]
  rw [canon, hf, hfold]
  induction l with
  | nil => rfl
  | cons t l ih =>
    simp only [List.map_cons, termsEval_cons, ih]
    congr 2
    exact ((monoSort_perm t.1).map r).prod_eq

/-! ## Rows -/

/-- A row read with zeros past its width. -/
def rowK {n : ℕ} (row : Fin n → K) : ℕ → K := fun i ↦ if h : i < n then row ⟨i, h⟩ else 0

/-- A row as the verifier's forms read it: cell `i` lifted to `E`, `0` past the width. -/
def rowFn {n : ℕ} (row : Fin n → K) : ℕ → E := fun i ↦ if h : i < n then ofK (row ⟨i, h⟩) else 0

/-- `rowFn` is the lift of `rowK`. -/
theorem rowFn_eq {n : ℕ} (row : Fin n → K) : rowFn row = fun i ↦ ofK (rowK row i) := by
  funext i
  unfold rowFn rowK
  split_ifs <;> simp

/-! ## The verifier's forms with symbolic coefficients -/

/-- A coefficient of a verifier form, as the transcription builds it. -/
inductive Coef where
  /-- `0`. -/
  | zero
  /-- `1`. -/
  | one
  /-- `GEN`. -/
  | gen
  /-- `gpow(e)`. -/
  | gpow (e : ℕ)
  /-- `GEN ** e`. -/
  | genPow (e : ℕ)
  /-- A sum. -/
  | add (a b : Coef)
  /-- A product. -/
  | mul (a b : Coef)

/-- A symbolic coefficient's value in `E`, as the transcription computes it. -/
def Coef.ev : Coef → E
  | .zero => 0
  | .one => 1
  | .gen => Verifier.gen
  | .gpow e => Verifier.gpow e
  | .genPow e => Verifier.gen ^ e
  | .add a b => a.ev + b.ev
  | .mul a b => a.ev * b.ev

/-- A symbolic coefficient's value in `K`. -/
def Coef.evK : Coef → K
  | .zero => 0
  | .one => 1
  | .gen => g
  | .gpow e => g ^ e
  | .genPow e => g ^ e
  | .add a b => a.evK + b.evK
  | .mul a b => a.evK * b.evK

/-- `GEN` is the generator of `K`, lifted. -/
theorem gen_eq_ofK : Verifier.gen = ofK g := rfl

/-- `Coef.evK`, its products by `mulK`: what `refNF` evaluates. -/
def Coef.evKFast : Coef → K
  | .zero => 0
  | .one => 1
  | .gen => g
  | .gpow e => g ^ e
  | .genPow e => g ^ e
  | .add a b => a.evKFast + b.evKFast
  | .mul a b => mulK a.evKFast b.evKFast

theorem Coef.evKFast_eq : ∀ c : Coef, c.evKFast = c.evK
  | .zero | .one | .gen | .gpow _ | .genPow _ => rfl
  | .add a b => by rw [Coef.evKFast, Coef.evK, a.evKFast_eq, b.evKFast_eq]
  | .mul a b => by rw [Coef.evKFast, Coef.evK, a.evKFast_eq, b.evKFast_eq, mulK_eq]

/-- Every coefficient lies in `K`: its value is the lift of its value in `K`. -/
theorem Coef.ev_eq : ∀ c : Coef, c.ev = ofK c.evK
  | .zero => by simp [Coef.ev, Coef.evK]
  | .one => by simp [Coef.ev, Coef.evK]
  | .gen => rfl
  | .gpow e => by simp [Coef.ev, Coef.evK, Verifier.gpow, gen_eq_ofK, ofK_pow]
  | .genPow e => by simp [Coef.ev, Coef.evK, gen_eq_ofK, ofK_pow]
  | .add a b => by simp [Coef.ev, Coef.evK, Coef.ev_eq a, Coef.ev_eq b, ofK_add]
  | .mul a b => by simp [Coef.ev, Coef.evK, Coef.ev_eq a, Coef.ev_eq b, ofK_mul]

/-- `Form` with symbolic coefficients. -/
structure FormC where
  /-- The terms. -/
  terms : List (List ℕ × Coef) := []

/-- `addTerm`. -/
def addTermC : List (List ℕ × Coef) → List ℕ → Coef → List (List ℕ × Coef)
  | [], m, c => [(m, .add .zero c)]
  | (m', c') :: rest, m, c =>
    if m' = m then (m', .add c' c) :: rest else (m', c') :: addTermC rest m c

/-- `Form.addScaled`. -/
def FormC.addScaled (f other : FormC) (weight : Coef) : FormC :=
  ⟨other.terms.foldl (fun acc t ↦ addTermC acc t.1 (.mul weight t.2)) f.terms⟩

/-- `Form.add`. -/
def FormC.add (f h : FormC) : FormC := f.addScaled h .one

/-- `Form.sum`. -/
def FormC.sum (forms : List FormC) : FormC := forms.foldl FormC.add {}

/-- `Form.const`. -/
def FormC.const (value : Coef) : FormC := ⟨[([], value)]⟩

/-- `Form.col`. -/
def FormC.col (index : ℕ) (exponent : ℕ := 0) : FormC := ⟨[([index], .gpow exponent)]⟩

/-- `Form.prod`. -/
def FormC.prod (a b : ℕ) (exponent : ℕ := 0) : FormC :=
  ⟨[([min a b, max a b], .gpow exponent)]⟩

/-- `Form.times`. -/
def FormC.times (flag : ℕ) (f : FormC) : FormC :=
  FormC.sum (f.terms.map fun (m, c) ↦
    ⟨[((match m with
      | [] => [flag]
      | [a] => [min flag a, max flag a]
      | _ => flag :: m), c)]⟩)

/-- The form the symbolic one stands for. -/
def FormC.toForm (f : FormC) : Form := ⟨f.terms.map fun t ↦ (t.1, t.2.ev)⟩

/-- Its terms over `K`. -/
def FormC.termsK (f : FormC) : Terms K := f.terms.map fun t ↦ (t.1, t.2.evK)

/-- Its terms over `K`, by `Coef.evKFast`. -/
def FormC.termsKFast (f : FormC) : Terms K := f.terms.map fun t ↦ (t.1, t.2.evKFast)

theorem FormC.termsKFast_eq (f : FormC) : f.termsKFast = f.termsK := by
  simp only [FormC.termsKFast, FormC.termsK, Coef.evKFast_eq]

/-- `Flushes` with symbolic coefficients. -/
structure FlushesC where
  /-- The pushed tuples. -/
  push : List (List FormC) := []
  /-- The pulled tuples. -/
  pull : List (List FormC) := []

namespace FlushesC

/-- `Flushes.pair`. -/
def pair (f : FlushesC) (push pull : List FormC) : FlushesC := ⟨f.push ++ [push], f.pull ++ [pull]⟩

/-- `Flushes.state_derived`. -/
def stateDerived (f : FlushesC) (pc fp : ℕ) (npc nfp : FormC) : FlushesC :=
  f.pair [FormC.const .one, npc, nfp] [FormC.const .one, FormC.col pc, FormC.col fp]

/-- `Flushes.state_step`. -/
def stateStep (f : FlushesC) (pc fp : ℕ) : FlushesC :=
  f.stateDerived pc fp (FormC.col pc 1) (FormC.col fp)

/-- `Flushes.counted`. -/
def counted (f : FlushesC) (pre : List FormC) (counter : FormC) (count : ℕ)
    (suffix : List FormC) : FlushesC :=
  f.pair (pre ++ [counter] ++ suffix) (pre ++ [FormC.col count] ++ suffix)

/-- `Flushes.bytecode`. -/
def bytecode (f : FlushesC) (pc count opcode : ℕ) (operands : List FormC) : FlushesC :=
  f.counted [FormC.const (.genPow 2), FormC.col pc] (FormC.col count 1) count
    (FormC.const (.gpow opcode) :: operands)

/-- `Flushes.memory`. -/
def memory (f : FlushesC) (address : FormC) (count : ℕ) (values : List FormC) : FlushesC :=
  f.counted [FormC.const .gen, address] (FormC.col count 1) count values

/-- `Flushes.memoryIfAny`. -/
def memoryIfAny (f : FlushesC) (flags : List ℕ) (address : FormC) (count : ℕ)
    (values : List FormC) : FlushesC :=
  f.counted [FormC.const .gen, address]
    (FormC.sum (FormC.col count :: flags.flatMap fun flag ↦
      [FormC.prod flag count 1, FormC.prod flag count])) count values

/-- `Flushes.memoryUnless`. -/
def memoryUnless (f : FlushesC) (gates : List ℕ) (address : FormC) (count : ℕ)
    (values : List FormC) : FlushesC :=
  f.counted [FormC.const .gen, address]
    (FormC.sum (FormC.col count 1 :: gates.flatMap fun gate ↦
      [FormC.prod gate count 1, FormC.prod gate count])) count values

/-- `Flushes.memory_cols`. -/
def memoryCols (f : FlushesC) (address : FormC) (count : ℕ) (columns : List ℕ) : FlushesC :=
  f.memory address count
    (columns.map (FormC.col ·) ++ List.replicate (2 - columns.length) (FormC.const .zero))

end FlushesC

/-- `flushes_arith(opcode, multiply)`, symbolically. -/
def flushesArithC (opcode : ℕ) (multiply : Bool) : FlushesC :=
  let c := columnIndexByName arithColumns
  let va := [c "va_0", c "va_1"]
  let vb := [c "vb_0", c "vb_1"]
  let result : List FormC :=
    if multiply then
      towerLanes.map fun lane ↦
        FormC.sum (lane.map fun (j, k, e) ↦ FormC.prod (va.getD j 0) (vb.getD k 0) e)
    else (List.range 2).map fun i ↦ (FormC.col (va.getD i 0)).add (FormC.col (vb.getD i 0))
  let f : FlushesC := {}
  let f := f.stateStep (c "pc") (c "fp")
  let f := f.bytecode (c "pc") (c "cnt_bc") opcode
    [FormC.col (c "o_a"), FormC.col (c "o_b"), FormC.col (c "o_c"), FormC.const .zero,
      FormC.const .zero]
  let f := f.memoryCols (FormC.prod (c "fp") (c "o_a")) (c "cnt_a") va
  let f := f.memoryCols (FormC.prod (c "fp") (c "o_b")) (c "cnt_b") vb
  f.memory (FormC.prod (c "fp") (c "o_c")) (c "cnt_c") result

/-- `flushes_set()`, symbolically. -/
def flushesSetC : FlushesC :=
  let c := columnIndexByName setColumns
  let k := [c "k_0", c "k_1"]
  let f : FlushesC := {}
  let f := f.stateStep (c "pc") (c "fp")
  let f := f.bytecode (c "pc") (c "cnt_bc") opSet
    (FormC.col (c "o") :: k.map (FormC.col ·) ++ [FormC.const .zero, FormC.const .zero])
  f.memoryCols (FormC.prod (c "fp") (c "o")) (c "cnt") k

/-- `flushes_deref()`, symbolically. -/
def flushesDerefC : FlushesC :=
  let c := columnIndexByName derefColumns
  let pc := c "pc"
  let fp := c "fp"
  let fPc := c "f_pc"
  let fFp := c "f_fp"
  let v3 := [c "v3_0", c "v3_1"]
  let gated := fun lane ↦ [FormC.col lane, FormC.prod fPc lane, FormC.prod fFp lane]
  let store : List FormC :=
    [FormC.sum (gated (v3.getD 0 0) ++ [FormC.prod fPc pc 2, FormC.prod fFp fp]),
      FormC.sum (gated (v3.getD 1 0))]
  let f : FlushesC := {}
  let f := f.stateStep pc fp
  let f := f.bytecode pc (c "cnt_bc") opDeref
    [FormC.col (c "o1"), FormC.col (c "o2"), FormC.col (c "o3"), FormC.col fPc, FormC.col fFp]
  let f := f.memoryCols (FormC.prod fp (c "o1")) (c "cnt_ptr") [c "ptr"]
  let f := f.memory (FormC.prod (c "ptr") (c "o2")) (c "cnt_target") store
  f.memoryCols (FormC.prod fp (c "o3")) (c "cnt_local") v3

/-- `flushes_jump()`, symbolically. -/
def flushesJumpC : FlushesC :=
  let c := columnIndexByName jumpColumns
  let pc := c "pc"
  let fp := c "fp"
  let b := c "b"
  let f : FlushesC := {}
  let f := f.stateDerived pc fp
    (((FormC.prod b (c "v_pc")).add (FormC.prod b pc 1)).add (FormC.col pc 1))
    (((FormC.prod b (c "v_fp")).add (FormC.prod b fp)).add (FormC.col fp))
  let f := f.bytecode pc (c "cnt_bc") opJump
    [FormC.col (c "o_c"), FormC.col (c "o_d"), FormC.col (c "o_f"), FormC.const .zero,
      FormC.const .zero]
  let f := f.memoryCols (FormC.prod fp (c "o_c")) (c "cnt_c") [c "v_cond"]
  let f := f.memoryCols (FormC.prod fp (c "o_d")) (c "cnt_d") [c "v_pc"]
  f.memoryCols (FormC.prod fp (c "o_f")) (c "cnt_f") [c "v_fp"]

/-- `layout_limb(even, odd, flag, missing)`, symbolically. -/
def layoutLimbC (even odd : Option ℕ) (flag : ℕ) (missing : Option ℕ) : FormC :=
  let a := even.orElse fun _ ↦ missing
  let b := odd.orElse fun _ ↦ missing
  if a = b then
    match a with
    | none => FormC.const .zero
    | some a => FormC.col a
  else
    FormC.sum ((match a with
      | some a => [FormC.col a, FormC.prod flag a]
      | none => []) ++
      (match b with
      | some b => [FormC.prod flag b]
      | none => []))

/-- `flushes_keccak()`, symbolically. -/
def flushesKeccakC : FlushesC :=
  let c := columnIndexByName keccakColumns
  let oM := ["o_m0", "o_m1", "o_m2", "o_m3", "o_m4", "o_m5"].map c
  let fp := c "fp"
  let fill0 := c "fill0"
  let fill1 := c "fill1"
  let flag := fun (k : ℕ) ↦ keccakInw + k
  let iw := fun (v : ℕ) ↦ keccakInw + v
  let input := fun (lane : ℕ) ↦ keccakIn + lane
  let out := fun (w : ℕ) ↦ keccakOut + w
  let sw := (List.range 8).map fun c ↦ flag (keccakFlagSw + c)
  let f : FlushesC := {}
  let f := f.stateStep (c "pc") fp
  let f := f.bytecode (c "pc") (c "cnt_bc") opKeccak
    ((oM ++ ["o_run", "o_b8", "o_cap", "o_out"].map c).map (FormC.col ·) ++
      [FormC.col (c "F"), FormC.col (c "imm")])
  let address := fun (cell : ℕ) ↦
    if cell < 6 then FormC.prod fp (oM.getD cell 0)
    else if cell < 8 then FormC.prod fp (c "o_run") (cell - 6)
    else FormC.prod fp (c "o_b8")
  let lane := fun (l : Option ℕ) ↦ l.map input
  let nodeL := flag keccakFlagNodeL
  let nodeR := flag keccakFlagNodeR
  let f := (List.range keccakReads).foldl (fun f cell ↦
    let values := ([0, 1] : List ℕ).map (fun h ↦
      let pick := fun (p : Option ℕ × Option ℕ) ↦ if h = 0 then p.1 else p.2
      let base := layoutLimbC (lane (pick (LeanVM.Semantics.cellLanes false cell)))
        (lane (pick (LeanVM.Semantics.cellLanes true cell))) (flag keccakFlagOdd) (some fill0)
      let terms : List FormC :=
        if cell = 0 ∧ h = 0 then sw.map fun s ↦ FormC.prod s fill0
        else if cell = 1 ∧ h = 0 then [FormC.prod (flag keccakFlagDig) (iw iwLo16In2)]
        else if cell = 2 ∧ h = 0 then
          [FormC.prod (flag keccakFlagKp) (input 3), FormC.prod (flag keccakFlagKp) (iw iwUswIn3)]
        else if cell = 2 ∧ h = 1 then
          FormC.col (c "imm") :: (List.range 8).flatMap fun s ↦
            [FormC.prod (flag (keccakFlagSh + s)) (input 4),
              FormC.prod (flag (keccakFlagSh + s)) (iw iwVswIn4) (8 - s)]
        else if cell = 3 ∧ h = 0 then [FormC.prod nodeR (input 5), FormC.prod nodeR (iw iwR58)]
        else if cell = 3 ∧ h = 1 then
          [FormC.prod nodeR (input 6), FormC.prod nodeR (iw (iwR58 + 1))]
        else if cell = 4 ∧ h = 0 then
          [FormC.prod (flag keccakFlagStart) (iw iwLo16In7),
            FormC.col (flag keccakFlagChain) 16,
            FormC.prod (flag keccakFlagEnc) (iw iwMidIn7),
            FormC.col (flag keccakFlagEnc) 48,
            FormC.prod nodeL (input 7), FormC.prod nodeL (iw iwLo16In7),
            FormC.prod nodeR (input 7), FormC.prod nodeR (iw (iwR58 + 2))]
        else if cell = 4 ∧ h = 1 then [FormC.prod nodeL (input 8), FormC.prod nodeR (input 8)]
        else if cell = 5 ∧ h = 0 then
          [FormC.prod nodeL (iw iwLo32In9), FormC.prod nodeR (iw iwLo32In9)]
        else []
      FormC.sum (base :: terms))
    let gates : List ℕ :=
      if cell = 0 then [flag keccakFlagDig]
      else if cell = 3 then [flag keccakFlagStart]
      else []
    f.memoryUnless gates (address cell) (keccakCnt + cell) values) f
  let f := (List.range keccakCapCells).foldl (fun f cell ↦
    f.memoryCols (FormC.prod fp (c "o_cap") cell) (keccakCnt + keccakReads + cell)
      [input (17 + 2 * cell), input (18 + 2 * cell)]) f
  let lo := fun (b : ℕ) ↦ if b = 0 then ({} : FormC) else FormC.col (iw (iwFillLo + b / 2 - 1))
  let hi := fun (b : ℕ) ↦ if b = 8 then ({} : FormC) else (FormC.col fill1).add (lo b)
  let w := fun (s : ℤ) ↦ FormC.col (out (windowWord s))
  let streamLimbs := fun (sc : ℕ) ↦
    let o : ℤ := 2 * (sc % 4)
    let limbs := [(w (-o)).add (lo (2 * (sc % 4))), w (8 - o),
      (w (16 - o)).add (hi (2 * (sc % 4) + 2)), FormC.col fill0]
    if sc < 4 then limbs else FormC.col fill0 :: limbs.take 3
  let gated := fun (base : FormC) (k : ℕ) ↦
    FormC.sum (base :: (List.range 8).map fun sc ↦
      ((streamLimbs sc).getD k {} |>.add (FormC.col (out k))).times (sw.getD sc 0))
  let trunc := flag keccakFlagTrunc
  let outOdd := flag keccakFlagOutOdd
  let st := flag keccakFlagSt
  let outLane := fun (l : Option ℕ) ↦ l.map out
  let base := keccakCnt + keccakReads + keccakCapCells
  (List.range keccakStateCells).foldl (fun f cell ↦
    let limbs : FormC × FormC :=
      if cell < keccakReads then
        (layoutLimbC (outLane (LeanVM.Semantics.cellLanes false cell).1)
            (outLane (LeanVM.Semantics.cellLanes true cell).1) outOdd none,
          layoutLimbC (outLane (LeanVM.Semantics.cellLanes false cell).2)
            (outLane (LeanVM.Semantics.cellLanes true cell).2) outOdd none)
      else
        (FormC.col (out (17 + 2 * (cell - keccakReads))),
          FormC.col (out (18 + 2 * (cell - keccakReads))))
    let written : List FormC × List ℕ :=
      if cell = 0 then ([gated limbs.1 0, gated limbs.2 1], [flag keccakFlagW0, st])
      else if cell = 1 then
        ([gated (FormC.sum [limbs.1, FormC.prod trunc (out 2), FormC.prod trunc (out 25)]) 2,
          gated (limbs.2.add (FormC.prod trunc (out 3))) 3], [flag keccakFlagW1, st])
      else ([limbs.1, limbs.2], [st])
    f.memoryIfAny written.2 (FormC.prod fp (c "o_out") cell) (base + cell) written.1) f

/-- The tables' flushes, symbolically, in opcode order. -/
def flushesC : Fin 6 → FlushesC
  | 0 => flushesArithC opXor false
  | 1 => flushesArithC opMul true
  | 2 => flushesSetC
  | 3 => flushesDerefC
  | 4 => flushesJumpC
  | 5 => flushesKeccakC

/-- The verifier table's flushes of a side. -/
def refSide (t : Fin 6) : Side → List (List Form)
  | .push => (tables.getD t default).flushes.push
  | .pull => (tables.getD t default).flushes.pull

/-- The symbolic flushes of a side. -/
def refSideC (t : Fin 6) : Side → List (List FormC)
  | .push => (flushesC t).push
  | .pull => (flushesC t).pull

/-- **The transcription is the symbolic restatement**, read through `Coef.ev`: by unfolding. -/
theorem refSide_eq : ∀ (t : Fin 6) (side : Side),
    refSide t side = (refSideC t side).map (·.map FormC.toForm)
  | 0, .push => rfl
  | 0, .pull => rfl
  | 1, .push => rfl
  | 1, .pull => rfl
  | 2, .push => rfl
  | 2, .pull => rfl
  | 3, .push => rfl
  | 3, .pull => rfl
  | 4, .push => rfl
  | 4, .pull => rfl
  | 5, .push => by kernel_rfl
  | 5, .pull => by kernel_rfl

/-- The canonical forms of the verifier's flushes of a side over `K`, sixteen slots each. -/
def refNF (t : Fin 6) (side : Side) : List (List (Terms K)) :=
  (refSideC t side).map fun coords ↦ (List.range 16).map fun k ↦ canon (coords.getD k {}).termsKFast

/-- `Form.evaluate` is the value of the form's terms. -/
theorem evaluate_eq_termsEval (f : Form) (r : ℕ → E) : f.evaluate r = termsEval r f.terms := by
  have hfold : ∀ (m : List ℕ) (c : E), m.foldl (fun acc i ↦ acc * r i) c = c * (m.map r).prod := by
    intro m
    induction m with
    | nil => simp
    | cons i m ih => intro c; rw [List.foldl_cons, ih, List.map_cons, List.prod_cons]; ring
  have hsum : ∀ (m : List E) (a : E), m.foldl (· + ·) a = a + m.sum := by
    intro m
    induction m with
    | nil => simp
    | cons x m ih => intro a; rw [List.foldl_cons, ih, List.sum_cons, add_assoc]
  simp only [Form.evaluate, sumE, hsum, zero_add, termsEval]
  exact congrArg List.sum (List.map_congr_left fun t _ ↦ hfold t.1 t.2)

/-- A symbolic form, evaluated on a row, is the lift of its terms' value over `K`. -/
theorem evaluate_toForm {n : ℕ} (f : FormC) (row : Fin n → K) :
    f.toForm.evaluate (rowFn row) = ofK (termsEval (rowK row) (canon f.termsK)) := by
  have ht : f.toForm.terms = f.termsK.map fun u ↦ (u.1, ofK u.2) := by
    simp [FormC.toForm, FormC.termsK, Coef.ev_eq]
  rw [evaluate_eq_termsEval, termsEval_canon, ← termsEval_map_ofK, rowFn_eq, ht]

/-- The verifier's flushes of a side, evaluated on a row, are the lifts of their canonical forms'
values. -/
theorem refSide_eval (t : Fin 6) (side : Side) {n : ℕ} (row : Fin n → K) :
    ((refSide t side).map fun coords ↦
        (List.range 16).map fun k ↦ (coords.getD k {}).evaluate (rowFn row)) =
      (refNF t side).map (·.map fun l ↦ ofK (termsEval (rowK row) l)) := by
  rw [refSide_eq, refNF, List.map_map, List.map_map]
  simp only [FormC.termsKFast_eq]
  refine List.map_congr_left fun coords _ ↦ ?_
  simp only [Function.comp_apply, List.map_map]
  refine List.map_congr_left fun k _ ↦ ?_
  have hd : ((coords.map FormC.toForm).getD k {}) = (coords.getD k {}).toForm := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases coords[k]? <;> rfl
  rw [Function.comp_apply, hd, evaluate_toForm]

/-- `JUMP` has two constraints, the others none. -/
theorem refNConstraints : tables.map Table.nConstraints = [0, 0, 0, 0, 2, 0] := by
  decide +kernel

end
end LeanVM.Protocol.EndToEnd.Complete
