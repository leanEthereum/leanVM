module

public import ProverAsm.Bus.X64.Products.Closure.KitMsg
public import ProverAsm.Bus.X64.ProductsInto.Kernel.Reduce
public import ProverAsm.Keccak.X64.HashMany.Lanes
public import Elf.X64.Sym.Cfg.Cut

/-!
# The closures' kit: what a field kernel's ghosts are

A field kernel's cuts hold, as ghosts, limbs of field values (a kernel's inputs, its reduced
products), the words of unreduced products between a product and its reduction, and the words of
unreduced accumulators (`Sum4`s). The values are lane vectors named by atoms `A` (`Arith`: an
atom's lane `i`, and for a product atom its operands, each a XOR of atoms); a ghost's fact
(`Fact`) says which:

- `lim as m i`: limb `m` of lane `i` of the XOR of the atoms `as`;
- `net P m i hi`: the low or high word of coefficient `m` of lane `i` of the product `P`, unreduced
  (`netD` of its operands' limbs);
- `acc k c q`: word `q` of coefficient `c` of accumulator `k`, whose meaning the kernel states
  apart (`accFor`);
- `xs l`: the XOR of limbs of atoms' lanes, `(a, m, i)` limb `m` of lane `i` of `a` (a Karatsuba
  operand, such as the sum of two limbs).

An edge's `σ` gives each new ghost its value in the walk's leaf; `factsOk` checks each new fact
against its value, over the leaves `leafOf`: a ghost with a `lim` fact, an input's load
(`Arith.load`), a reduction of a product's unreduced words (`redS`, the code's reduction), or an
accumulator's old word. `factsOk_inv`: the target cut's facts hold.
-/

namespace ProverAsm.Bus.X64.Products.Closure

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Field.Lanes LeanVM.Parameters
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk xo shr60 zS xor64 add64 shr64 shl64 nib_lt vlaneAt_map)
open ProverAsm.Keccak.X64.HashMany (xorLeaves eval_xorLeaves perm_xor)

@[expose] public section

/-- A kernel's arithmetic over the atoms `A`: lane `i` of each atom, a product atom's operands, the
atom an input's 8-byte load is, and the lane whose leaf stands for lane `i` of an atom (`0` for an
atom the same in every lane, such as a scalar the code loads once into several lanes). -/
structure Arith (A : Type) where
  val : A → Nat → E
  ops : A → Option (List A × List A)
  load : Nat → Nat → Option (A × Nat × Nat)
  lane : A → Nat → Nat := fun _ i => i
  lane_val : ∀ a i, val a (lane a i) = val a i := by intros; rfl

/-- Lane `i` of a XOR of atoms. -/
def Arith.sum {A : Type} (R : Arith A) (as : List A) (i : Nat) : E := (as.map fun a => R.val a i).sum

/-- The arithmetic is the atoms': a product atom is its operands' product, lane by lane. -/
def Arith.Ok {A : Type} (R : Arith A) : Prop :=
  ∀ P X Y, R.ops P = some (X, Y) → ∀ i, R.val P i = R.sum X i * R.sum Y i

/-- A leaf of a network: limb `m` of lane `i` of an atom, or the source cut's ghost `j` (an
accumulator's old word). -/
inductive Lf (A : Type) where
  | at (a : A) (m i : Nat)
  | word (j : Nat)
  deriving DecidableEq

/-- A leaf's value, the source cut's ghosts `g`. -/
def Lf.val {A : Type} (R : Arith A) (g : Nat → BitVec 64) : Lf A → BitVec 64
  | .at a m i => lwk m (R.val a i)
  | .word j => g j

/-- A ghost's fact. -/
inductive Fact (A : Type) where
  | lim (as : List A) (m i : Nat)
  | net (P : A) (m i : Nat) (hi : Bool)
  | acc (k c q : Nat)
  | xs (l : List (A × Nat × Nat))
  deriving DecidableEq

/-- The atoms `as`' limb `m` of lane `i`, as leaves. -/
def lims {A : Type} (R : Arith A) (as : List A) (m i : Nat) : List (Lf A) :=
  as.map fun a => .at a m (R.lane a i)

/-- The limbs `l` as leaves. -/
def xsLf {A : Type} (l : List (A × Nat × Nat)) : List (Lf A) := l.map fun q => .at q.1 q.2.1 q.2.2

/-- A product's unreduced word as leaves' terms: `netD` of its operands. -/
def netOf {A : Type} (R : Arith A) (P : A) (m i : Nat) (hi : Bool) : Option (List (TermD (Lf A))) :=
  (R.ops P).map fun xy => netD m hi (fun m => lims R xy.1 m i) (fun m => lims R xy.2 m i)

/-- The facts hold of the ghosts `g`: a `lim` ghost is its limb, a `net` ghost its word. -/
def FactsHold {A : Type} (R : Arith A) (F : List (Nat × Fact A)) (g : Nat → BitVec 64) : Prop :=
  ∀ q ∈ F, match q.2 with
    | .lim as m i => g q.1 = xsD (Lf.val R g) (lims R as m i)
    | .net P m i hi => ∃ l, netOf R P m i hi = some l ∧ g q.1 = denD (Lf.val R g) l
    | .acc _ _ _ => True
    | .xs l => g q.1 = xsD (Lf.val R g) (xsLf l)

variable {A : Type} [DecidableEq A]

/-- The ghost with fact `f`. -/
def ghostOf (F : List (Nat × Fact A)) (f : Fact A) : Option Nat := (F.find? (·.2 == f)).map (·.1)

/-- The ghosts' `.var`s within `n` XORs of a value. -/
def xorVars : Nat → Sym → List Nat
  | n + 1, .bin .xor .W64 a b => xorVars n a ++ xorVars n b
  | _, .var j => [j]
  | _, _ => []

/-- The ghosts' `.var`s a reduction's value may start from: the leaves of its three XORs, in either
operand. -/
def redVars (T : Sym) : List Nat := xorVars 3 T

/-- A 64-bit lane rejoined from its two dwords, as `vpshufd` leaves it. -/
def jn (x : Sym) : Sym := join32 (halfLane x 0) (halfLane x 1)

/-- A high word's nibble truncated to its low dword, as a mask lane `vpshufd` leaves. -/
def mask32 (x : Sym) : Sym := .un .trunc .W32 (shr60 x)

/-- A lane reduced (`ProductsInto.Kernel.redS`), the nibbles' lanes `mk` of the high words. -/
def redM (mk : Sym → Sym) (lo : Sym) (his : List Sym) (j : Nat) : Sym :=
  xo (xo (xo lo (shufLaneSym tabV4 (his.map mk) j)) (.bin .shl .W64 (zS (vlaneAt his j)) (.lit 3)))
    (zS (vlaneAt his j))

/-- `T` is `R`, or the XOR of the same values in another order. -/
def sameXor (T R : Sym) : Bool := T == R || (xorLeaves T).isPerm (xorLeaves R)

/-- `T` is the code's reduction (`redM`) of lane `i` of coefficient `m` of `P`, its low word the
ghost `lo`, its high word the ghost of `net P m i true` (or that ghost rejoined, `jn`), its nibbles
`shr60` or `mask32`, its XORs in any order, at any vector lane `j` (a reduced lane reads only its own
lane of the high words). -/
def isRed (F : List (Nat × Fact A)) (T : Sym) (P : A) (m i lo : Nat) : Bool :=
  match ghostOf F (.net P m i true) with
  | some h => decide (m < 3) && [Sym.var h, jn (.var h)].any fun hh => [shr60, mask32].any fun mk =>
    (List.range 4).any fun j => sameXor T (redM mk (.var lo) [hh, hh, hh, hh] j)
  | none => false

/-- `T` as a reduction of a product's unreduced words: the product's limb. -/
def redLeaf (F : List (Nat × Fact A)) (T : Sym) : Option (List (Lf A)) :=
  (redVars T).findSome? fun lo => match F.lookup lo with
    | some (.net P m i false) => if isRed F T P m i lo then some [.at P m i] else none
    | _ => none

/-- The leaves a source cut's value is: a ghost with a `lim`, an `acc` or an `xs` fact, an input's
load, a reduction of a product's unreduced words. -/
def leafOf (R : Arith A) (F : List (Nat × Fact A)) : Sym → Option (List (Lf A))
  | .var j => match F.lookup j with
    | some (.lim as m i) => some (lims R as m i)
    | some (.acc _ _ _) => some [.word j]
    | some (.xs l) => some (xsLf l)
    | _ => none
  | .load r off 8 => (R.load r off).map fun q => [.at q.1 q.2.1 q.2.2]
  | T => redLeaf F T

/-- A target's fact `f` of the value `T`. -/
def factOk (R : Arith A) (F : List (Nat × Fact A)) (accSpec : Nat → Nat → Nat → List (TermD (Lf A)))
    (f : Fact A) (T : Sym) : Bool :=
  match f with
  | .lim as m i => match opsD (leafOf R F) T with
    | some l => isZeroD (l.map .lin ++ (lims R as m i).map .lin)
    | none => false
  | .net P m i hi => match termsD (leafOf R F) T, netOf R P m i hi with
    | some l, some l' => isZeroD (l ++ l')
    | _, _ => false
  | .acc k c q => match termsD (leafOf R F) T, ghostOf F (.acc k c q) with
    | some l, some j => isZeroD (l ++ .lin (.word j) :: accSpec k c q)
    | _, _ => false
  | .xs l => match opsD (leafOf R F) T with
    | some l' => isZeroD (l'.map .lin ++ (xsLf l).map .lin)
    | none => false

/-- The target's facts `F'`: a ghost `σ` gives is checked, the others kept. -/
def factsOk (R : Arith A) (σ : List (Nat × Sym)) (F F' : List (Nat × Fact A))
    (accSpec : Nat → Nat → Nat → List (TermD (Lf A))) : Bool :=
  F'.all fun q => match σ.lookup q.1 with
    | some T => factOk R F accSpec q.2 T
    | none => F.contains q

end

public section

variable {A : Type}

theorem mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] : ∀ {l : List (α × β)} {a : α} {b : β},
    l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by cases h
  | (a', b') :: l, a, b, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i he
      cases h
      rw [beq_iff_eq] at he
      subst he
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

theorem xsD_lims (R : Arith A) (g : Nat → BitVec 64) (as : List A) (m i : Nat) :
    xsD (Lf.val R g) (lims R as m i) = lwk m (R.sum as i) := by
  induction as with
  | nil => simp [xsD, lims, Arith.sum, lwk]; split <;> rfl
  | cons a as ih =>
    simp only [lims, List.map_cons, xsD, List.foldr_cons] at ih ⊢
    rw [ih]
    simp only [Arith.sum, List.map_cons, List.sum_cons, lwk_add, Lf.val, R.lane_val]

/-- The limbs' XOR does not read the ghosts. -/
theorem xsD_xsLf (R : Arith A) (g g' : Nat → BitVec 64) :
    ∀ l : List (A × Nat × Nat), xsD (Lf.val R g) (xsLf l) = xsD (Lf.val R g') (xsLf l)
  | [] => rfl
  | q :: l => by
    have ih := xsD_xsLf R g g' l
    simp only [xsLf, xsD, List.map_cons, List.foldr_cons, Lf.val] at ih ⊢
    rw [ih]

/-- **A product's unreduced words, reduced**, are its limb. -/
theorem red_netOf {R : Arith A} (hR : R.Ok) {g : Nat → BitVec 64} {P : A} {m i : Nat} (hm : m < 3)
    {lo hi : List (TermD (Lf A))} (hlo : netOf R P m i false = some lo) (hhi : netOf R P m i true = some hi) :
    red (denD (Lf.val R g) lo) (denD (Lf.val R g) hi) = lwk m (R.val P i) := by
  unfold netOf at hlo hhi
  obtain ⟨⟨X, Y⟩, hxy, rfl⟩ := Option.map_eq_some_iff.mp hlo
  obtain ⟨⟨X', Y'⟩, hxy', rfl⟩ := Option.map_eq_some_iff.mp hhi
  rw [hxy] at hxy'
  cases hxy'
  rw [netD_red hm (X := R.sum X i) (Y := R.sum Y i) (fun m _ => xsD_lims R g X m i)
    (fun m _ => xsD_lims R g Y m i), hR P X Y hxy i]

/-- A product's unreduced word does not read the accumulators' words. -/
theorem denD_netOf_congr {R : Arith A} {P : A} {m i : Nat} {hi : Bool} {l : List (TermD (Lf A))}
    (h : netOf R P m i hi = some l) (g g' : Nat → BitVec 64) :
    denD (Lf.val R g) l = denD (Lf.val R g') l := by
  unfold netOf at h
  obtain ⟨⟨X, Y⟩, -, rfl⟩ := Option.map_eq_some_iff.mp h
  rcases m with _ | _ | m <;>
    simp only [netD, denD_append, denD_prodsD, xsD_append, xsD_lims]

variable [DecidableEq A]

theorem ghostOf_mem {F : List (Nat × Fact A)} {f : Fact A} {j : Nat} (h : ghostOf F f = some j) :
    (j, f) ∈ F := by
  unfold ghostOf at h
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
  have := List.find?_some hq
  have hm := List.mem_of_find?_eq_some hq
  simp only [beq_iff_eq] at this
  rw [← this]
  exact hm

section
variable [Kraken.Labels] {R : Arith A} {F : List (Nat × Fact A)} {env : Env}

omit [DecidableEq A] [Kraken.Labels] in
theorem net_val (hF : FactsHold R F env.vars) {j : Nat} {P : A} {m i : Nat} {hi : Bool}
    (h : (j, Fact.net P m i hi) ∈ F) :
    ∃ l, netOf R P m i hi = some l ∧ env.vars j = denD (Lf.val R env.vars) l := hF _ h

omit [DecidableEq A] in
theorem eval_jn (x : Sym) : (jn x).eval env = x.eval env := by
  rw [jn, eval_join32, eval_halfLane0, eval_halfLane1]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_append]
  by_cases h : i < 32
  · simp [h, ext, low]
  · simp [h, BitVec.getLsbD_ushiftRight, show 32 + (i - 32) = i by omega, show i - 32 < 32 by omega]

omit [DecidableEq A] in
theorem eval_mask32 (x : Sym) : (mask32 x).eval env = x.eval env >>> 60 := by
  show UnOp.apply .trunc .W32 (BinOp.apply .shr .W64 (x.eval env) (BitVec.ofNat 64 60)) = _
  rw [shr64 _ (by decide)]
  have h := nib_lt (x.eval env)
  apply BitVec.eq_of_toNat_eq
  have h32 : (2 : Nat) ^ Width.W32.bits = 4294967296 := rfl
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, h32]
  omega

omit [DecidableEq A] in
/-- **A reduced lane's value** is the reduction of its two words. -/
theorem redM_eval {mk : Sym → Sym} (hmk : ∀ x, (mk x).eval env = x.eval env >>> 60) (lo : Sym)
    {his : List Sym} (hl : his.length = 4) {j : Nat} (hj : j < 4) :
    (redM mk lo his j).eval env = red (lo.eval env) ((vlaneAt his j).eval env) := by
  let m : BitVec 256 := BitVec.ofLanes .W256 .W64
    (fun k => (vlaneAt (his.map mk) k.val).eval env) (by decide)
  have hm : VecOk env (his.map mk) m := fun k hk =>
    lane64_ofLanes .W256 _ (by decide) (j := k) (by simp only [AvxWidth.bits]; omega)
  have hv : lane64 m j = (vlaneAt his j).eval env >>> 60 := by
    rw [hm j (by omega), vlaneAt_map _ (by omega)]
    exact hmk _
  have hsp := shuf_spill4 hm hj hv (nib_lt _)
  rw [red_asm]
  simp only [redM, xo, zS, Sym.eval, xor64, add64, shl64 _ (show 3 < 64 by decide), hsp]
  generalize (vlaneAt his j).eval env = h
  rw [BitVec.xor_comm h (h + h)]
  ac_rfl

omit [DecidableEq A] in
theorem sameXor_eval {T R : Sym} (h : sameXor T R = true) : T.eval env = R.eval env := by
  unfold sameXor at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rw [eq_of_beq h]
  · rw [eval_xorLeaves env T, eval_xorLeaves env R]
    exact perm_xor ((List.isPerm_iff.mp h).map _)

theorem isRed_eval (hR : R.Ok) (hF : FactsHold R F env.vars) {T : Sym} {P : A} {m i lo : Nat}
    (hlo : (lo, Fact.net P m i false) ∈ F) (h : isRed F T P m i lo = true) :
    T.eval env = lwk m (R.val P i) := by
  unfold isRed at h
  split at h
  · rename_i hh eh
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at h
    obtain ⟨hm3, x, hx, mk, hmk, j, hj, hs⟩ := h
    have hmk' : ∀ y, (mk y).eval env = y.eval env >>> 60 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmk
      rcases hmk with rfl | rfl
      · exact fun y => shr64 _ (by decide)
      · exact eval_mask32
    rw [sameXor_eval hs, redM_eval hmk' _ (by rfl) hj]
    obtain ⟨llo, hllo, vlo⟩ := net_val hF hlo
    obtain ⟨lhi, hlhi, vhi⟩ := net_val hF (ghostOf_mem eh)
    have hxv : x.eval env = env.vars hh := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rfl
      · exact eval_jn _
    have hv : (vlaneAt [x, x, x, x] j).eval env = env.vars hh := by
      match j, hj with
      | 0, _ | 1, _ | 2, _ | 3, _ => exact hxv
    rw [hv]
    show red (env.vars lo) _ = _
    rw [vlo, vhi, red_netOf hR hm3 hllo hlhi]
  · cases h

/-- **The leaves' values.** -/
theorem leafOf_eval (hR : R.Ok) (hF : FactsHold R F env.vars)
    (hload : ∀ r off q, R.load r off = some q → env.load r off 8 = lwk q.2.1 (R.val q.1 q.2.2)) :
    ∀ s l, leafOf R F s = some l → s.eval env = xsD (Lf.val R env.vars) l := by
  intro s l h
  have hred : ∀ T, redLeaf F T = some l → T.eval env = xsD (Lf.val R env.vars) l := fun T h => by
    unfold redLeaf at h
    obtain ⟨lo, -, hlo⟩ := List.exists_of_findSome?_eq_some h
    split at hlo
    · rename_i P m i hl
      split at hlo
      · rename_i hr
        cases hlo
        rw [isRed_eval hR hF (mem_of_lookup hl) hr]
        simp [xsD, Lf.val]
      · cases hlo
    · cases hlo
  match s, h with
  | .var j, h =>
    simp only [leafOf] at h
    split at h
    · rename_i as m i hl
      cases h
      have := hF _ (mem_of_lookup hl)
      exact this
    · rename_i k c q hl
      cases h
      simp [xsD, Lf.val, Sym.eval]
    · rename_i l' hl
      cases h
      exact hF _ (mem_of_lookup hl)
    · cases h
  | .load r off n, h =>
    by_cases hn : n = 8
    · subst hn
      simp only [leafOf, Option.map_eq_some_iff] at h
      obtain ⟨q, hq, rfl⟩ := h
      simp only [xsD, List.foldr_cons, List.foldr_nil, BitVec.xor_zero, Lf.val]
      exact hload r off q hq
    · exact hred _ (by simpa [leafOf, hn] using h)
  | .lit _, h | .reg _, h | .ptr _ _, h | .label _, h | .loadx _ _ _ _, h | .retAddr, h
  | .vreg _ _, h | .bin _ _ _ _, h | .un _ _ _, h | .tern _ _ _ _ _, h | .ite _ _ _, h =>
    exact hred _ h

omit [DecidableEq A] in
theorem gOf_some {σ : List (Nat × Sym)} {j : Nat} {T : Sym} (h : σ.lookup j = some T) :
    gOf σ env j = T.eval env := by
  simp [gOf, sv, h]

omit [DecidableEq A] in
theorem gOf_none {σ : List (Nat × Sym)} {j : Nat} (h : σ.lookup j = none) : gOf σ env j = env.vars j := by
  simp [gOf, sv, h, Sym.eval]

omit [Kraken.Labels] in
/-- The checks of a list of facts, in two parts (a kernel check per part). -/
theorem factsOk_split {σ : List (Nat × Sym)} {F' : List (Nat × Fact A)} {accSpec : Nat → Nat → Nat → List (TermD (Lf A))} (n : Nat)
    (h1 : factsOk R σ F (F'.take n) accSpec = true) (h2 : factsOk R σ F (F'.drop n) accSpec = true) :
    factsOk R σ F F' accSpec = true := by
  rw [← List.take_append_drop n F']
  simp only [factsOk, List.all_append, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨h1, h2⟩

omit [Kraken.Labels] in
/-- The checks of the facts from `a` on: the `n` from `a`, then those from `a + n` on. -/
theorem factsOk_drop {σ : List (Nat × Sym)} {F' : List (Nat × Fact A)}
    {accSpec : Nat → Nat → Nat → List (TermD (Lf A))} (a n : Nat)
    (h1 : factsOk R σ F ((F'.drop a).take n) accSpec = true)
    (h2 : factsOk R σ F (F'.drop (a + n)) accSpec = true) :
    factsOk R σ F (F'.drop a) accSpec = true :=
  factsOk_split n h1 (by rw [List.drop_drop]; exact h2)

/-- **The target cut's facts**, from the source's and the checks. -/
theorem factsOk_inv (hR : R.Ok) {σ : List (Nat × Sym)} {F' : List (Nat × Fact A)}
    {accSpec : Nat → Nat → Nat → List (TermD (Lf A))} (hok : factsOk R σ F F' accSpec = true)
    (hF : FactsHold R F env.vars)
    (hload : ∀ r off q, R.load r off = some q → env.load r off 8 = lwk q.2.1 (R.val q.1 q.2.2)) :
    FactsHold R F' (gOf σ env) := by
  have hl := leafOf_eval hR hF hload
  intro q hq
  have h1 := List.all_eq_true.mp hok q hq
  obtain ⟨j, f⟩ := q
  simp only at h1 ⊢
  split at h1
  · rename_i T hT
    rw [gOf_some hT]
    unfold factOk at h1
    cases f with
    | lim as m i =>
      simp only at h1 ⊢
      split at h1
      · rename_i l hlT
        rw [opsD_eval hl hlT, ← denD_map_lin, eq_of_isZeroD h1, denD_map_lin, xsD_lims, xsD_lims]
      · cases h1
    | net P m i hi =>
      simp only at h1 ⊢
      split at h1
      · rename_i l l' hlT hl'
        exact ⟨l', hl', by rw [termsD_eval hl hlT, eq_of_isZeroD h1, denD_netOf_congr hl']⟩
      · cases h1
    | acc k c q => trivial
    | xs l =>
      simp only at h1 ⊢
      split at h1
      · rename_i l' hlT
        rw [opsD_eval hl hlT, ← denD_map_lin, eq_of_isZeroD h1, denD_map_lin, xsD_xsLf R env.vars]
      · cases h1
  · rename_i hn
    have hm : (j, f) ∈ F := by simpa using h1
    have := hF _ hm
    rw [gOf_none hn]
    cases f with
    | lim as m i => simp only at this ⊢; rw [this, xsD_lims, xsD_lims]
    | net P m i hi =>
      obtain ⟨l, hl', hv⟩ := this
      exact ⟨l, hl', by rw [hv, denD_netOf_congr hl']⟩
    | acc k c q => trivial
    | xs l => simp only at this ⊢; rw [this, xsD_xsLf R env.vars]

end

end

end ProverAsm.Bus.X64.Products.Closure
