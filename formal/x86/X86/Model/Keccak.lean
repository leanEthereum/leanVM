module

public import X86.Sym.Gf2

/-!
# Keccak-f[1600]

The permutation as `formal/Statement/Keccak.lean` defines it (`keccakRC`, `keccakRho`, `keccakPi`, `Keccak.round`,
`keccakF1600`), the definitions copied verbatim so that the two agree by `rfl` where they meet; and a round's lanes as
symbolic values (`roundS`), whose values are the round's lanes (`roundS_eval`), so that the normal forms of
`X86.Sym.Gf2` compare a compiled round with the spec's.
-/

namespace X86.Model.Keccak

open X86.Sym

@[expose] public section

/-- `KECCAK_RC`: the round constants of the `24` rounds. -/
def keccakRC : List UInt64 := [
  0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
  0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
  0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- `KECCAK_RHO`: the rotation of each lane, by index `x + 5y`. -/
def keccakRho : List Nat :=
  [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

/-- `KECCAK_PI`: where lane `i = x + 5y` lands. -/
def keccakPi (i : Nat) : Nat := i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)

/-- A Keccak state: `25` lanes of `64` bits, lane `x + 5y` at index `x + 5y`. -/
abbrev KeccakState := Vector UInt64 25

/-- Lane `i` of a state, `0` past the end. -/
def lane (a : KeccakState) (i : Nat) : UInt64 := a.toArray.getD i 0

/-- Rotate a lane left by `n < 64` bits. -/
def rot (x : UInt64) (n : Nat) : UInt64 :=
  if n = 0 then x else (x <<< n.toUInt64) ||| (x >>> (64 - n).toUInt64)

/-- One round with the round constant `rc`: θ, then ρ and π, then χ and ι. -/
def round (a : KeccakState) (rc : UInt64) : KeccakState :=
  let c : Vector UInt64 5 := Vector.ofFn fun x ↦
    lane a x ^^^ lane a (x + 5) ^^^ lane a (x + 10) ^^^ lane a (x + 15) ^^^ lane a (x + 20)
  let cAt := fun x ↦ c.toArray.getD x 0
  let a : KeccakState := Vector.ofFn fun i ↦
    lane a i ^^^ cAt ((i.val + 4) % 5) ^^^ rot (cAt ((i.val + 1) % 5)) 1
  let b : KeccakState := (List.range 25).foldl
    (fun b i ↦ b.setIfInBounds (keccakPi i) (rot (lane a i) (keccakRho.getD i 0)))
    (Vector.replicate 25 0)
  let a : KeccakState := Vector.ofFn fun i ↦
    lane b i ^^^ (~~~ lane b (i.val - i.val % 5 + (i.val + 1) % 5) &&&
      lane b (i.val - i.val % 5 + (i.val + 2) % 5))
  a.setIfInBounds 0 (lane a 0 ^^^ rc)

/-- **Keccak-f[1600]**: the `24` rounds. -/
def keccakF1600 (a : KeccakState) : KeccakState := keccakRC.foldl round a

/-! ## A round in closed form -/

/-- The lane π takes to `j`: the last `i < 25` with `keccakPi i = j`. -/
def piInv (j : Nat) : Nat := (((List.range 25).reverse.find? fun i => keccakPi i = j ∧ keccakPi i < 25).getD 0)

/-- Column `x`'s parity. -/
def cL (a : KeccakState) (x : Nat) : UInt64 :=
  lane a x ^^^ lane a (x + 5) ^^^ lane a (x + 10) ^^^ lane a (x + 15) ^^^ lane a (x + 20)

/-- Lane `i` after θ. -/
def thetaL (a : KeccakState) (i : Nat) : UInt64 := lane a i ^^^ cL a ((i + 4) % 5) ^^^ rot (cL a ((i + 1) % 5)) 1

/-- Lane `j` after ρ and π. -/
def bL (a : KeccakState) (j : Nat) : UInt64 := rot (thetaL a (piInv j)) (keccakRho.getD (piInv j) 0)

/-- Lane `i` after χ. -/
def chiL (a : KeccakState) (i : Nat) : UInt64 :=
  bL a i ^^^ (~~~ bL a (i - i % 5 + (i + 1) % 5) &&& bL a (i - i % 5 + (i + 2) % 5))

theorem lane_eq {a : KeccakState} {i : Nat} (h : i < 25) : lane a i = a[i] := by
  simp [lane, Array.getD, h]

theorem lane_ofFn {f : Fin 25 → UInt64} {i : Nat} (h : i < 25) : lane (Vector.ofFn f) i = f ⟨i, h⟩ := by
  rw [lane_eq h, Vector.getElem_ofFn]

theorem lane_setIfInBounds (v : KeccakState) (k j : Nat) (x : UInt64) (hj : j < 25) :
    lane (v.setIfInBounds k x) j = if k = j then x else lane v j := by
  rw [lane_eq hj, lane_eq hj, Vector.getElem_setIfInBounds hj]

theorem lane_foldl_set (l : List Nat) (g : Nat → Nat) (f : Nat → UInt64) (init : KeccakState) {j : Nat}
    (hj : j < 25) :
    lane (l.foldl (fun b i => b.setIfInBounds (g i) (f i)) init) j =
      ((l.reverse.find? fun i => g i = j ∧ g i < 25).map f).getD (lane init j) := by
  induction l generalizing init with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, ih, List.reverse_cons, List.find?_append, lane_setIfInBounds _ _ _ _ hj]
    cases hf : l.reverse.find? (fun i => g i = j ∧ g i < 25) with
    | some i' => rfl
    | none =>
      by_cases h : g i = j
      · simp [h, hj]
      · simp [h]

theorem piInv_isSome : ∀ j < 25, ((List.range 25).reverse.find? fun i => keccakPi i = j ∧ keccakPi i < 25).isSome := by
  decide

theorem piInv_lt : ∀ j < 25, piInv j < 25 := by decide

/-- ρ and π: lane `j` is lane `piInv j` rotated. -/
theorem lane_rhoPi (a : KeccakState) {j : Nat} (hj : j < 25) :
    lane ((List.range 25).foldl (fun b i ↦ b.setIfInBounds (keccakPi i) (rot (lane a i) (keccakRho.getD i 0)))
      (Vector.replicate 25 0)) j = rot (lane a (piInv j)) (keccakRho.getD (piInv j) 0) := by
  rw [lane_foldl_set _ _ _ _ hj]
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (piInv_isSome j hj)
  rw [hp, Option.map_some, Option.getD_some, piInv, hp, Option.getD_some]

theorem getD_ofFn5 (f : Fin 5 → UInt64) {k : Nat} (h : k < 5) : (Vector.ofFn f).toArray.getD k 0 = f ⟨k, h⟩ := by
  simp [Array.getD, h]

/-- **A round's lane in closed form.** -/
theorem lane_round (a : KeccakState) (rc : UInt64) {i : Nat} (hi : i < 25) :
    lane (round a rc) i = if i = 0 then chiL a 0 ^^^ rc else chiL a i := by
  have h5 : ∀ k, k % 5 < 5 := fun k => Nat.mod_lt _ (by decide)
  simp (disch := first | omega | exact piInv_lt _ (by omega) | exact h5 _) only [round, lane_setIfInBounds,
    lane_ofFn, lane_rhoPi, getD_ofFn5, chiL, bL, thetaL, cL]
  by_cases h0 : i = 0
  · subst h0; simp
  · simp [Ne.symm h0, h0]

/-! ## A round on symbolic lanes -/

/-- `a ^^^ b`. -/
def xS (a b : Sym) : Sym := .bin .xor .W64 a b

/-- `rot x n`. -/
def rotS (x : Sym) (n : Nat) : Sym := if n = 0 then x else .bin .rol .W64 x (.lit n)

def cS (a : Nat → Sym) (x : Nat) : Sym := xS (xS (xS (xS (a x) (a (x + 5))) (a (x + 10))) (a (x + 15))) (a (x + 20))

def thetaS (a : Nat → Sym) (i : Nat) : Sym := xS (xS (a i) (cS a ((i + 4) % 5))) (rotS (cS a ((i + 1) % 5)) 1)

def bS (a : Nat → Sym) (j : Nat) : Sym := rotS (thetaS a (piInv j)) (keccakRho.getD (piInv j) 0)

def chiS (a : Nat → Sym) (i : Nat) : Sym :=
  xS (bS a i) (.bin .and .W64 (.un .not .W64 (bS a (i - i % 5 + (i + 1) % 5))) (bS a (i - i % 5 + (i + 2) % 5)))

/-- **Lane `i` of a round on the lanes `a`, the round constant `rc`.** -/
def roundS (a : Nat → Sym) (rc : Sym) (i : Nat) : Sym := if i = 0 then xS (chiS a 0) rc else chiS a i

theorem rot_toBitVec (x : UInt64) {n : Nat} (hn : n < 64) : (rot x n).toBitVec = x.toBitVec.rotateLeft n := by
  unfold rot
  split
  · rename_i h; subst h; exact (Gf2.rotl_zero _).symm
  · rename_i h
    rw [BitVec.rotateLeft_def, Nat.mod_eq_of_lt hn]
    simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, BitVec.shiftLeft_eq',
      BitVec.ushiftRight_eq']
    have h1 : (n.toUInt64.toBitVec % 64).toNat = n := by simp; omega
    have h2 : ((64 - n).toUInt64.toBitVec % 64).toNat = 64 - n := by simp; omega
    rw [h1, h2]

theorem rho_lt : ∀ i < 25, keccakRho.getD i 0 < 64 := by decide

section
variable [Labels] {env : Env} {a : Nat → Sym} {A : KeccakState}

theorem eval_xS (x y : Sym) : (xS x y).eval env = x.eval env ^^^ y.eval env := by
  simp [xS, Sym.eval, BinOp.apply]

theorem eval_rotS (x : Sym) {n : Nat} (hn : n < 64) : (rotS x n).eval env = (x.eval env).rotateLeft n := by
  unfold rotS
  split
  · rename_i h; subst h; exact (Gf2.rotl_zero _).symm
  · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Gf2.shiftCount_lit, Nat.mod_eq_of_lt hn]

variable (ha : ∀ j < 25, (a j).eval env = (lane A j).toBitVec)
include ha

theorem eval_cS {x : Nat} (hx : x < 5) : (cS a x).eval env = (cL A x).toBitVec := by
  simp only [cS, cL, eval_xS, UInt64.toBitVec_xor, ha x (by omega), ha (x + 5) (by omega), ha (x + 10) (by omega),
    ha (x + 15) (by omega), ha (x + 20) (by omega)]

theorem eval_thetaS {i : Nat} (hi : i < 25) : (thetaS a i).eval env = (thetaL A i).toBitVec := by
  simp only [thetaS, thetaL, eval_xS, UInt64.toBitVec_xor, ha i hi, eval_cS ha (Nat.mod_lt _ (by decide)),
    eval_rotS _ (show 1 < 64 by decide), rot_toBitVec _ (show 1 < 64 by decide)]

theorem eval_bS {j : Nat} (hj : j < 25) : (bS a j).eval env = (bL A j).toBitVec := by
  simp only [bS, bL, eval_rotS _ (rho_lt _ (piInv_lt j hj)), rot_toBitVec _ (rho_lt _ (piInv_lt j hj)),
    eval_thetaS ha (piInv_lt j hj)]

theorem eval_chiS {i : Nat} (hi : i < 25) : (chiS a i).eval env = (chiL A i).toBitVec := by
  simp only [chiS, chiL, eval_xS, UInt64.toBitVec_xor, UInt64.toBitVec_and, UInt64.toBitVec_not, Sym.eval,
    BinOp.apply, UnOp.apply, low_W64, ext_W64, eval_bS ha hi, eval_bS ha (show i - i % 5 + (i + 1) % 5 < 25 by omega),
    eval_bS ha (show i - i % 5 + (i + 2) % 5 < 25 by omega)]

/-- **The symbolic round's lanes are the round's.** -/
theorem eval_roundS {rc : Sym} {rcV : UInt64} (hrc : rc.eval env = rcV.toBitVec) {i : Nat} (hi : i < 25) :
    (roundS a rc i).eval env = (lane (round A rcV) i).toBitVec := by
  rw [lane_round _ _ hi, roundS]
  split
  · rename_i h; subst h; simp only [eval_xS, eval_chiS ha (i := 0) (by decide), hrc, UInt64.toBitVec_xor]
  · exact eval_chiS ha hi

end

end

end X86.Model.Keccak
