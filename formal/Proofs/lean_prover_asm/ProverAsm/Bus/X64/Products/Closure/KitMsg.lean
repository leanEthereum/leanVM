module

public import ProverAsm.Bus.X64.ProductsInto.Kernel.Norm

/-!
# The closures' kit: XOR networks of carry-less products over named leaves

The message kernel (`add_message`) multiplies `F192x4`s lane by lane and sums products over the lanes
(`mul_sum`, the `Sum4`s): the code's values are XORs of carry-less products (`clmul`, `clmulhi`) whose
operands are XORs of leaves, a leaf a value the proof knows: a ghost of a cut (a reduced limb, an
accumulator's word) or a load. `ProductsInto.Kernel.Norm` checks such a network against
`mul_c0`'s over `Sym` leaves; here the leaves are named (`D`, through `leaf`), and a network may
XOR leaves themselves (an accumulator's old word, `TermD.lin`), so that:

- `termsD`: a network's terms over the named leaves (`termsD_eval`: its value is theirs, `denD`);
- `netD`: coefficient `k` of a product's network on named operands (`netD_red`: reduced, the limb
  of the product);
- `isZeroD`: the terms cancel in pairs (`isZeroD_den`), so that two networks are equal
  (`eq_of_isZeroD`) whatever the order of their XORs and of their products' operands.
-/

namespace ProverAsm.Bus.X64.Products.Closure

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Field.Lanes LeanVM.Parameters
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk xor64 clmul64 clmulhi64 pl_zero_left pl_zero_right
  ph_zero_left ph_zero_right pl_comm ph_comm)

@[expose] public section

variable {D : Type}

/-- A term over the leaves `D`: the low (`false`) or the high word of the carry-less product of two
leaves, or a leaf. -/
inductive TermD (D : Type) where
  | prod (hi : Bool) (a b : D)
  | lin (a : D)
  deriving DecidableEq

/-- A term's value, the leaves' `v`. -/
def TermD.val (v : D → BitVec 64) : TermD D → BitVec 64
  | .prod hi a b => if hi then ph (v a) (v b) else pl (v a) (v b)
  | .lin a => v a

/-- The terms' XOR. -/
def denD (v : D → BitVec 64) (l : List (TermD D)) : BitVec 64 :=
  l.foldr (fun t acc => t.val v ^^^ acc) 0#64

/-- The leaves' XOR. -/
def xsD (v : D → BitVec 64) (l : List D) : BitVec 64 := l.foldr (fun d acc => v d ^^^ acc) 0#64

/-- The products of two operands' leaves. -/
def prodsD (hi : Bool) (a b : List D) : List (TermD D) := a.flatMap fun x => b.map fun y => .prod hi x y

/-- An operand's leaves: a XOR of values each of which `leaf` names as a XOR of leaves; a XOR that
`leaf` names whole (a reduced lane, `((lo ^ spill) ^ z << 3) ^ z`) is not split. -/
def opsD (leaf : Sym → Option (List D)) : Sym → Option (List D)
  | .bin .xor .W64 a b => match leaf (.bin .xor .W64 a b) with
    | some l => some l
    | none => match opsD leaf a, opsD leaf b with
      | some l, some l' => some (l ++ l')
      | _, _ => none
  | s => leaf s

/-- A network's terms: XORs of leaves and of carry-less products of operands; a XOR that `leaf`
names whole is its leaves. -/
def termsD (leaf : Sym → Option (List D)) : Sym → Option (List (TermD D))
  | .bin .xor .W64 a b => match leaf (.bin .xor .W64 a b) with
    | some l => some (l.map .lin)
    | none => match termsD leaf a, termsD leaf b with
      | some l, some l' => some (l ++ l')
      | _, _ => none
  | .bin .clmul .W64 a b => match opsD leaf a, opsD leaf b with
    | some l, some l' => some (prodsD false l l')
    | _, _ => none
  | .bin .clmulhi .W64 a b => match opsD leaf a, opsD leaf b with
    | some l, some l' => some (prodsD true l l')
    | _, _ => none
  | s => (leaf s).map fun l => l.map .lin

/-- Coefficient `k` of the product of operands whose limb `m` is the XOR of the leaves `x m`,
`y m` (`mul_c0`, `mul_c1`, `mul_c2`'s networks), low words or high (`hi`). -/
def netD (k : Nat) (hi : Bool) (x y : Nat → List D) : List (TermD D) :=
  match k with
  | 0 => prodsD hi (x 0) (y 0) ++ prodsD hi (x 1) (y 1) ++ prodsD hi (x 2) (y 2) ++
      prodsD hi (x 1 ++ x 2) (y 1 ++ y 2)
  | 1 => prodsD hi (x 0) (y 0) ++ prodsD hi (x 0 ++ x 1) (y 0 ++ y 1) ++ prodsD hi (x 1 ++ x 2) (y 1 ++ y 2)
  | _ => prodsD hi (x 0) (y 0) ++ prodsD hi (x 1) (y 1) ++ prodsD hi (x 0 ++ x 2) (y 0 ++ y 2)

variable [DecidableEq D]

/-- Two terms are the same: the same leaf, or the same product, its operands in either order. -/
def TermD.same : TermD D → TermD D → Bool
  | .prod h a b, .prod h' a' b' => h == h' && ((a == a' && b == b') || (a == b' && b == a'))
  | .lin a, .lin b => a == b
  | _, _ => false

/-- The list without one term the same as `t`. -/
def removeD (t : TermD D) : List (TermD D) → Option (List (TermD D))
  | [] => none
  | u :: l => if t.same u then some l else (removeD t l).map (u :: ·)

/-- The terms cancel in pairs, in at most `n` steps. -/
def isZeroDF : Nat → List (TermD D) → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, t :: l => match removeD t l with
    | some l' => isZeroDF n l'
    | none => false

/-- The terms cancel in pairs. -/
def isZeroD (l : List (TermD D)) : Bool := isZeroDF l.length l

end

public section

variable {D : Type} {v : D → BitVec 64}

theorem denD_nil : denD v [] = 0#64 := rfl

theorem denD_append (l l' : List (TermD D)) : denD v (l ++ l') = denD v l ^^^ denD v l' := by
  induction l with
  | nil => simp [denD]
  | cons t l ih =>
    simp only [List.cons_append, denD, List.foldr_cons] at ih ⊢
    rw [ih, BitVec.xor_assoc]

theorem xsD_append (l l' : List D) : xsD v (l ++ l') = xsD v l ^^^ xsD v l' := by
  induction l with
  | nil => simp [xsD]
  | cons t l ih =>
    simp only [List.cons_append, xsD, List.foldr_cons] at ih ⊢
    rw [ih, BitVec.xor_assoc]

theorem denD_row (hi : Bool) (x : D) : ∀ lb : List D,
    denD v (lb.map fun y => TermD.prod hi x y) =
      if hi then ph (v x) (xsD v lb) else pl (v x) (xsD v lb)
  | [] => by cases hi <;> simp [denD, xsD, pl_zero_right, ph_zero_right]
  | y :: lb => by
    have ih := denD_row hi x lb
    simp only [List.map_cons, denD, List.foldr_cons, xsD] at ih ⊢
    rw [ih]
    cases hi <;> simp [TermD.val, pl_xor_right, ph_xor_right]

/-- **A product of two operands**: the XOR of its leaves' products. -/
theorem denD_prodsD (hi : Bool) (lb : List D) : ∀ la : List D,
    denD v (prodsD hi la lb) = if hi then ph (xsD v la) (xsD v lb) else pl (xsD v la) (xsD v lb)
  | [] => by cases hi <;> simp [prodsD, denD, xsD, pl_zero_left, ph_zero_left]
  | x :: la => by
    have ih := denD_prodsD hi lb la
    simp only [prodsD, List.flatMap_cons] at ih ⊢
    rw [denD_append, ih, denD_row hi x lb]
    cases hi <;> simp [xsD, pl_xor_left, ph_xor_left]

theorem denD_map_lin (l : List D) : denD v (l.map TermD.lin) = xsD v l := by
  induction l with
  | nil => rfl
  | cons d l ih => simp only [List.map_cons, denD, List.foldr_cons, xsD] at ih ⊢; rw [ih]; rfl

section
variable [Kraken.Labels] {env : Env} {leaf : Sym → Option (List D)}

theorem opsD_eval (hl : ∀ s l, leaf s = some l → s.eval env = xsD v l) :
    ∀ {s : Sym} {l : List D}, opsD leaf s = some l → s.eval env = xsD v l
  | .bin op w a b, l, h => by
    by_cases hx : op = .xor ∧ w = .W64
    · obtain ⟨rfl, rfl⟩ := hx
      simp only [opsD] at h
      split at h
      · rename_i l' hl'
        cases h
        exact hl _ _ hl'
      · split at h
        · rename_i la lb ha hb
          cases h
          simp only [Sym.eval, xor64, xsD_append, opsD_eval hl ha, opsD_eval hl hb]
        · cases h
    · have h' : leaf (.bin op w a b) = some l := by
        rcases op <;> rcases w <;> simp_all [opsD]
      exact hl _ _ h'
  | .lit _, l, h | .reg _, l, h | .var _, l, h | .ptr _ _, l, h | .label _, l, h | .load _ _ _, l, h
  | .loadx _ _ _ _, l, h | .retAddr, l, h | .vreg _ _, l, h | .un _ _ _, l, h | .tern _ _ _ _ _, l, h
  | .ite _ _ _, l, h => by
    simp only [opsD] at h
    exact hl _ _ h

/-- **A network's value is its terms'.** -/
theorem termsD_eval (hl : ∀ s l, leaf s = some l → s.eval env = xsD v l) :
    ∀ {s : Sym} {l : List (TermD D)}, termsD leaf s = some l → s.eval env = denD v l
  | .bin op w a b, l, h => by
    by_cases hw : w = .W64
    · subst hw
      by_cases hx : op = .xor
      · subst hx
        simp only [termsD] at h
        split at h
        · rename_i l' hl'
          cases h
          rw [denD_map_lin, hl _ _ hl']
        · split at h
          · rename_i la lb ha hb
            cases h
            simp only [Sym.eval, xor64, denD_append, termsD_eval hl ha, termsD_eval hl hb]
          · cases h
      · by_cases hc : op = .clmul
        · subst hc
          simp only [termsD] at h
          split at h
          · rename_i la lb ha hb
            cases h
            simp only [Sym.eval, clmul64, denD_prodsD, opsD_eval hl ha, opsD_eval hl hb]
            rfl
          · cases h
        · by_cases hh : op = .clmulhi
          · subst hh
            simp only [termsD] at h
            split at h
            · rename_i la lb ha hb
              cases h
              simp only [Sym.eval, clmulhi64, denD_prodsD, opsD_eval hl ha, opsD_eval hl hb]
              rfl
            · cases h
          · have h' : (leaf (.bin op .W64 a b)).map (fun l => l.map TermD.lin) = some l := by
              rcases op <;> simp_all [termsD]
            obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h'
            rw [denD_map_lin, hl _ _ hd]
    · have h' : (leaf (.bin op w a b)).map (fun l => l.map TermD.lin) = some l := by
        rcases op <;> rcases w <;> simp_all [termsD]
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h'
      rw [denD_map_lin, hl _ _ hd]
  | .lit _, l, h | .reg _, l, h | .var _, l, h | .ptr _ _, l, h | .label _, l, h | .load _ _ _, l, h
  | .loadx _ _ _ _, l, h | .retAddr, l, h | .vreg _ _, l, h | .un _ _ _, l, h | .tern _ _ _ _ _, l, h
  | .ite _ _ _, l, h => by
    simp only [termsD, Option.map_eq_some_iff] at h
    obtain ⟨d, hd, rfl⟩ := h
    rw [denD_map_lin, hl _ _ hd]

end

/-- A limb of a sum is the XOR of the limbs. -/
theorem lwk_add (m : Nat) (a b : E) : lwk m (a + b) = lwk m a ^^^ lwk m b := by
  match m with
  | 0 => exact k_add a.c0 b.c0
  | 1 => exact k_add a.c1 b.c1
  | _ + 2 => exact k_add a.c2 b.c2

/-- **A coefficient's network reduced** is the limb of the product. -/
theorem netD_red {k : Nat} (hk : k < 3) {x y : Nat → List D} {X Y : E}
    (hx : ∀ m < 3, xsD v (x m) = lwk m X) (hy : ∀ m < 3, xsD v (y m) = lwk m Y) :
    red (denD v (netD k false x y)) (denD v (netD k true x y)) = lwk k (X * Y) := by
  have x0 := hx 0 (by decide); have x1 := hx 1 (by decide); have x2 := hx 2 (by decide)
  have y0 := hy 0 (by decide); have y1 := hy 1 (by decide); have y2 := hy 2 (by decide)
  simp only [lwk] at x0 x1 x2 y0 y1 y2
  match k, hk with
  | 0, _ =>
    simp only [netD, denD_append, denD_prodsD, xsD_append, Bool.false_eq_true, ite_false, ite_true,
      x0, x1, x2, y0, y1, y2, lwk]
    rw [mul_c0]
  | 1, _ =>
    simp only [netD, denD_append, denD_prodsD, xsD_append, Bool.false_eq_true, ite_false, ite_true,
      x0, x1, x2, y0, y1, y2, lwk]
    rw [mul_c1]
  | 2, _ =>
    simp only [netD, denD_append, denD_prodsD, xsD_append, Bool.false_eq_true, ite_false, ite_true,
      x0, x1, x2, y0, y1, y2, lwk]
    rw [mul_c2]


variable [DecidableEq D]

theorem TermD.same_val {t u : TermD D} (h : t.same u = true) : t.val v = u.val v := by
  cases t <;> cases u <;> simp only [TermD.same, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    Bool.false_eq_true] at h
  · rename_i h1 a b h2 a' b'
    obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
    · rfl
    · cases h1 <;> simp [TermD.val, pl_comm, ph_comm]
  · rename_i a b
    subst h
    rfl

theorem removeD_den {t : TermD D} : ∀ {l l' : List (TermD D)}, removeD t l = some l' →
    denD v l = t.val v ^^^ denD v l' := by
  intro l
  induction l with
  | nil => intro l' h; cases h
  | cons u l ih =>
    intro l' h
    simp only [removeD] at h
    split at h
    · cases h
      rename_i hs
      simp only [denD, List.foldr_cons]
      rw [TermD.same_val hs]
    · obtain ⟨l'', h1, rfl⟩ := Option.map_eq_some_iff.mp h
      have := ih h1
      simp only [denD, List.foldr_cons] at this ⊢
      rw [this, ← BitVec.xor_assoc, BitVec.xor_comm (u.val v), BitVec.xor_assoc]

theorem isZeroDF_den : ∀ (n : Nat) {l : List (TermD D)}, isZeroDF n l = true → denD v l = 0#64
  | _, [], _ => rfl
  | 0, _ :: _, h => by simp [isZeroDF] at h
  | n + 1, t :: l, h => by
    simp only [isZeroDF] at h
    split at h
    · rename_i l' hr
      show t.val v ^^^ denD v l = 0#64
      rw [removeD_den hr, isZeroDF_den n h, BitVec.xor_zero, BitVec.xor_self]
    · cases h

theorem isZeroD_den {l : List (TermD D)} (h : isZeroD l = true) : denD v l = 0#64 := isZeroDF_den _ h

/-- **Two term lists that cancel** have the same value. -/
theorem eq_of_isZeroD {l l' : List (TermD D)} (h : isZeroD (l ++ l') = true) : denD v l = denD v l' := by
  have h0 := isZeroD_den (v := v) h
  rw [denD_append] at h0
  have h2 := congrArg (· ^^^ denD v l') h0
  simp only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] at h2
  exact h2

end

end ProverAsm.Bus.X64.Products.Closure
