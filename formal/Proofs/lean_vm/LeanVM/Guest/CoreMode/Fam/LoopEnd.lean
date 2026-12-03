/-
  LeanVM.Guest.CoreMode.Fam.LoopEnd

  A loop helper's end (`endOfFn`) in a form the kernel evaluates: its constants compared as numbers.
-/

module

public import LeanVM.Guest.CoreMode.Fam.LoopFast
public import LeanVM.Guest.Check
public import LeanVM.Guest.Value.Tower

/-!
# The loop's end, evaluated fast

`endOfFn` searches the ends `e < 256` for the first whose tail shape holds (`loopTail`), and each try compares the
end's constant with `g^e` as elements of `K` (`constOk`), which the kernel decides through the field's
representation. `constOkK` compares the constant's limbs as numbers (`decide_eq_ofBits`), and `endOfFnK` reads the
body's definitions as one term (`defsOf`), so the kernel finds each definition once for all the ends it tries:
`endOfFnK_eq` states it equal to `endOfFn`.
-/

namespace LeanVM.Guest.Res

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Check (limbNat)
open LeanVM.Guest.Value (kToNat_ofBits ofBits_kToNat)

@[expose] public noncomputable section

/-- **An element of `K` is `K.ofBits n`, decided on numbers.** -/
theorem decide_eq_ofBits (k : K) (n : ℕ) : decide (k = K.ofBits n) = Nat.beq (kToNat k) (n % 2 ^ 64) := by
  cases hb : Nat.beq (kToNat k) (n % 2 ^ 64)
  · apply decide_eq_false
    intro h
    subst h
    exact Nat.ne_of_beq_eq_false hb (kToNat_ofBits n)
  · apply decide_eq_true
    rw [← ofBits_kToNat k, Nat.eq_of_beq_eq_true hb, ← kToNat_ofBits n, ofBits_kToNat]

/-- `constOk`, the limbs compared as numbers. -/
def constOkK (w : E) (e : ℕ) : Bool :=
  decide (e < 2 ^ 20) && Nat.beq (limbNat w 1) 0 &&
    (if e < 64 then Nat.beq (limbNat w 0) (2 ^ e % 2 ^ 64) else Nat.beq (limbNat w 0) (Pow.gpowM e % 2 ^ 64))

theorem constOkK_eq (w : E) (e : ℕ) : constOkK w e = constOk w e := by
  have h1 : decide (w.limb 1 = 0) = Nat.beq (limbNat w 1) 0 := decide_eq_ofBits (w.limb 1) 0
  simp only [constOkK, constOk, h1, decide_eq_ofBits]
  rfl

/-- `isEndD` by `constOkK`. -/
def isEndK (as : List Atom) (p1 : Option V) (endc : Option ℕ) (y : V) : Bool :=
  match endc with
  | none => p1 == some y
  | some e => match findDef y as with
    | some (.const _ w) => constOkK w e
    | _ => false

theorem isEndK_eq (as : List Atom) (p1 : Option V) (endc : Option ℕ) (y : V) :
    isEndK as p1 endc y = isEndD as p1 endc y := by
  rcases endc with _ | e
  · rfl
  · simp only [isEndK, isEndD]
    rcases findDef y as with _ | a
    · rfl
    · cases a <;> simp only [constOkK_eq]

/-- `loopTailK`, the body's definitions `defsOf fn.body` read as one term and the end's constant by `constOkK`. -/
def loopTailE (fn : Fn) (endc : Option ℕ) : Bool :=
  match last2 fn.body, fn.params with
  | some (.callIf c g (i' :: rest), .ret []), p0 :: prest =>
      decide (g = fn.id) && decide (rest = prest) && isStepD (defsOf fn.body) p0 i' &&
        (match findDef c (defsOf fn.body) with
          | some (.add _ x y) => (isStepD (defsOf fn.body) p0 x && isEndK (defsOf fn.body) prest.head? endc y) ||
              (isStepD (defsOf fn.body) p0 y && isEndK (defsOf fn.body) prest.head? endc x)
          | _ => false)
  | _, _ => false

theorem loopTailE_eq (fn : Fn) (endc : Option ℕ) : loopTailE fn endc = (loopTail fn endc).isSome := by
  rw [← loopTailK_eq]
  unfold loopTailE loopTailK
  simp only [Exec.listSeq_eq, isEndK_eq]
  split <;> simp_all
  split <;> simp_all [Bool.and_assoc]

/-- **`endOfFn` for the kernel** (`endOfFnK_eq`). -/
def endOfFnK (fn : Fn) : Option (Option ℕ) :=
  bif loopTailE fn none then some none
  else ((List.range 256).find? fun e => loopTailE fn (some e)).map some

/-- The kernel's `endOfFnK` is `endOfFn`. -/
theorem endOfFnK_eq (fn : Fn) : endOfFnK fn = endOfFn fn := by
  unfold endOfFnK endOfFn
  simp only [loopTailE_eq, Bool.cond_eq_ite]

end

end LeanVM.Guest.Res
