module

public import X86.Pilot.VecBytesFast
import all Kraken.Mem

/-!
# `VGF2P8AFFINEQB`: the GF(2) affine map of each byte

Kraken runs `vgf2p8affineqb $imm, m, x, dst` as `BitVec.gf2p8affine x m imm`: byte `j` of `x` goes to `A x + c`, `A`
the 8 by 8 bit matrix in the quadword of `m` holding byte `j`, `c` the immediate; bit `i` of the image is the parity
of `x` masked by byte `7 - i` of that quadword, plus bit `i` of `c` (Intel SDM, GF2P8AFFINEQB). The symbolic executor
keeps it as `VSym.bin (.gf2p8affine imm) w x m`.

The value model: `affBit` (an image bit), `affByte` (an image byte), `gf2p8affine_getLsbD` and `gf2p8affine_lane`
(Kraken's helper bit by bit and byte by byte), `affBit_of_images` (a matrix as `ByteMap::new`'s images).

The normal form: an image bit is an XOR of products of a matrix bit and a source bit, which `VecBytes.NF` cannot
hold. `GNF` adds products of two atoms (`GAtom.and`) and bits of a vector register in the environment
(`GAtom.vreg`, a loop's accumulator); `vecBitG`/`symBitG` are `vecBitF`/`symBitF` through `gf2p8affine`, XOR, moves
and `.reg`, and `vecBitG_ok`, `symBitG_ok`, `region_bitG` read them back.
-/

namespace X86.Pilot.Gf2Affine

open X86.Sym X86.Pilot.VecBytes

@[expose] public section

/-! ## The value model -/

/-- `g 0 ^^ … ^^ g (n - 1)`. -/
def xorBits (g : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => xorBits g n ^^ g n

/-- Bit `i` of the image of byte `x` by the matrix `m`, without the constant: the parity of `x` masked by byte
`7 - i` of `m`. -/
def affBit (m : BitVec 64) (x : BitVec 8) (i : Nat) : Bool :=
  xorBits (fun k => m.getLsbD (8 * (7 - i) + k) && x.getLsbD k) 8

/-- The image of byte `x` by the matrix `m` plus the constant `c`. -/
def affByte (m : BitVec 64) (x c : BitVec 8) : BitVec 8 :=
  BitVec.ofLanes 8 1 fun i => BitVec.ofBool (affBit m x i ^^ c.getLsbD i)

theorem xorBits_congr {g g' : Nat → Bool} {n : Nat} (h : ∀ k < n, g k = g' k) : xorBits g n = xorBits g' n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [xorBits, ih fun k hk => h k (by omega), h n (by omega)]

theorem cpopNatRec_mod {w : Nat} (x : BitVec w) : ∀ n acc,
    x.cpopNatRec n acc % 2 = (acc + (xorBits (fun k => x.getLsbD k) n).toNat) % 2
  | 0, acc => by simp [xorBits]
  | n + 1, acc => by
    rw [BitVec.cpopNatRec_succ, cpopNatRec_mod x n]
    simp only [xorBits]
    cases x.getLsbD n <;> cases xorBits (fun k => x.getLsbD k) n <;> simp <;> omega

/-- The low bit of a population count is the parity. -/
theorem cpop_getLsbD_zero {w : Nat} (hw : 0 < w) (x : BitVec w) :
    x.cpop.getLsbD 0 = xorBits (fun k => x.getLsbD k) w := by
  rw [BitVec.cpop, BitVec.getLsbD_ofNat, Nat.testBit_zero, cpopNatRec_mod x w 0]
  cases xorBits (fun k => x.getLsbD k) w <;> simp [hw]

/-- **Kraken's `gf2p8affine`, bit by bit**: bit `p` is the parity of the source byte masked by the matrix row, plus
the constant's bit. -/
theorem gf2p8affine_getLsbD {w : Nat} (xs ms : BitVec w) (c : BitVec 8) {p : Nat} (hp : p < w) (hw : w % 64 = 0) :
    (BitVec.gf2p8affine xs ms c).getLsbD p =
      (xorBits (fun k => ms.getLsbD (64 * (p / 64) + 8 * (7 - p % 8) + k) && xs.getLsbD (8 * (p / 8) + k)) 8 ^^
        c.getLsbD (p % 8)) := by
  unfold BitVec.gf2p8affine
  rw [VecLanes.getLsbD_ofLanes _ (by decide) hp (by omega)]
  simp only
  rw [VecLanes.getLsbD_ofLanes _ (by decide) (Nat.mod_lt _ (by decide)) (by omega)]
  simp only [Nat.div_one, Nat.mod_one, BitVec.getLsbD_xor, BitVec.take, BitVec.getLsbD_extractLsb',
    show (0 : Nat) < 1 from Nat.one_pos, decide_true, Bool.true_and, Nat.add_zero]
  rw [cpop_getLsbD_zero (by decide), lane_bit _ _ _ _ (Nat.one_pos), Nat.one_mul, Nat.add_zero]
  congr 1
  apply xorBits_congr
  intro k hk
  rw [BitVec.getLsbD_and, lane_bit _ _ _ _ hk, lane_bit _ _ _ _ (by omega), lane_bit _ _ _ _ hk,
    Nat.div_div_eq_div_mul]
  simp only [Nat.reduceMul, Nat.add_assoc]

/-- **Kraken's `gf2p8affine`, byte by byte**: byte `j` is `affByte` of the matrix in its quadword. -/
theorem gf2p8affine_lane {w : Nat} (xs ms : BitVec w) (c : BitVec 8) {j : Nat} (hj : j < w / 8) (hw : w % 64 = 0) :
    (BitVec.gf2p8affine xs ms c).lane 8 j = affByte (ms.lane 64 (j / 8)) (xs.lane 8 j) c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [lane_bit _ _ _ _ hi, gf2p8affine_getLsbD _ _ _ (by omega) hw, affByte,
    VecLanes.getLsbD_ofLanes _ (by decide) hi (by omega)]
  simp only [Nat.div_one, Nat.mod_one, BitVec.getLsbD_ofBool, affBit]
  have h1 : (8 * j + i) / 8 = j := by omega
  have h2 : (8 * j + i) % 8 = i := by omega
  have h3 : (8 * j + i) / 64 = j / 8 := by omega
  rw [h1, h2, h3]
  simp only [decide_true, Bool.true_and]
  congr 1
  apply xorBits_congr
  intro k hk
  rw [lane_bit _ _ _ _ (by omega), lane_bit _ _ _ _ hk, Nat.add_assoc]

/-- A matrix as `ByteMap::new(images)` builds it (bit `c` of byte `7 - i` is bit `i` of `images[c]`): image bit `i`
is the XOR of bit `i` of the images of the set bits. -/
theorem affBit_of_images {m : BitVec 64} {img : Nat → BitVec 8}
    (hm : ∀ c < 8, ∀ i < 8, m.getLsbD (8 * (7 - i) + c) = (img c).getLsbD i) (x : BitVec 8) {i : Nat} (hi : i < 8) :
    affBit m x i = xorBits (fun c => x.getLsbD c && (img c).getLsbD i) 8 :=
  xorBits_congr fun c hc => by rw [hm c hc i hi, Bool.and_comm]

/-- The executor's operation, bit by bit. -/
theorem gf2p8affine_bit (imm : Nat) (w : AvxWidth) (X Y : BitVec 512) {p : Nat} (hp : p < w.bits) :
    (VBin.apply (.gf2p8affine imm) w X Y).getLsbD p =
      (xorBits (fun k => Y.getLsbD (64 * (p / 64) + 8 * (7 - p % 8) + k) && X.getLsbD (8 * (p / 8) + k)) 8 ^^
        (BitVec.ofNat 8 imm).getLsbD (p % 8)) := by
  simp only [VBin.apply, vext_bit]
  have hb := bits_cases w
  rw [gf2p8affine_getLsbD _ _ _ hp (by rcases hb with h | h | h <;> rw [h])]
  refine congrArg (· ^^ _) (xorBits_congr fun k hk => ?_)
  rw [vlow_bit, vlow_bit]
  have h1 : 64 * (p / 64) + 8 * (7 - p % 8) + k < w.bits := by rcases hb with h | h | h <;> rw [h] at hp ⊢ <;> omega
  have h2 : 8 * (p / 8) + k < w.bits := by rcases hb with h | h | h <;> rw [h] at hp ⊢ <;> omega
  simp only [h1, h2, decide_true, Bool.true_and]

/-! ## Normal forms with products -/

/-- An atom of a bit: a `VecBytes` atom, the product of two, or bit `p` of a vector register in the environment. -/
inductive GAtom
  | base (a : Atom)
  | and (a b : Atom)
  | vreg (r : RegMm) (p : Nat)
  deriving DecidableEq, Repr

/-- A bit: a constant XOR its atoms. -/
structure GNF where
  c : Bool
  atoms : List GAtom
  deriving DecidableEq, Repr

def GNF.zero : GNF := ⟨false, []⟩
def GNF.xor (a b : GNF) : GNF := ⟨a.c ^^ b.c, a.atoms ++ b.atoms⟩
def GNF.ofNF (n : NF) : GNF := ⟨n.c, n.atoms.map .base⟩
def GNF.isConst : GNF → Option Bool
  | ⟨c, []⟩ => some c
  | _ => none
def GAtom.asBase : GAtom → Option Atom
  | .base a => some a
  | _ => none

/-- The product of two bits: a constant one, or two XORs of `VecBytes` atoms, multiplied out. -/
def mulG (a b : GNF) : Option GNF :=
  match a.isConst, b.isConst with
  | some false, _ => some .zero
  | _, some false => some .zero
  | some true, _ => some b
  | _, some true => some a
  | _, _ => do
    let as ← a.atoms.mapM GAtom.asBase
    let bs ← b.atoms.mapM GAtom.asBase
    some ⟨a.c && b.c, ((if b.c then a.atoms else []) ++ (if a.c then b.atoms else [])) ++
      as.flatMap fun x => bs.map fun y => .and x y⟩

/-- `F 0 ⊕ … ⊕ F (n - 1)`. -/
def affAcc (F : Nat → Option GNF) : Nat → Option GNF
  | 0 => some .zero
  | k + 1 => do
    let s ← affAcc F k
    let t ← F k
    some (s.xor t)

mutual

/-- Bit `p < 64` of a symbolic value: `symBitF` through lanes of vectors in `vecBitG`'s form, XOR, bytes and
truncations. -/
def symBitG : Nat → Sym → Nat → Option GNF
  | 0, _, _ => none
  | f + 1, x, p =>
    match x with
    | .vlane v j => vecBitG f v (64 * j + p)
    | .bin .xor .W64 a b => do
      let u ← symBitG f a p
      let v ← symBitG f b p
      some (u.xor v)
    | .un (.bytes t n) _ a => if p < 8 * n ∧ 8 * t + p < 64 then symBitG f a (8 * t + p) else some .zero
    | .un .trunc w a => if p < w.bits then symBitG f a p else some .zero
    | _ => (symBitF (f + 1) x p).map GNF.ofNF

/-- Bit `p` of a symbolic vector: `vecBitF` through `gf2p8affine`, XOR, moves and vector registers. -/
def vecBitG : Nat → VSym → Nat → Option GNF
  | 0, _, _ => none
  | f + 1, v, p =>
    match v with
    | .reg r => some ⟨false, [.vreg r p]⟩
    | .bin .xor w x y =>
      if p < w.bits then do
        let a ← vecBitG f x p
        let b ← vecBitG f y p
        some (a.xor b)
      else some .zero
    | .bin (.gf2p8affine imm) w x y =>
      if p < w.bits then do
        let s ← affAcc (fun k => do
          let a ← vecBitG f y (64 * (p / 64) + 8 * (7 - p % 8) + k)
          let b ← vecBitG f x (8 * (p / 8) + k)
          mulG a b) 8
        some (s.xor ⟨(BitVec.ofNat 8 imm).getLsbD (p % 8), []⟩)
      else some .zero
    | .un .low w x => if p < w.bits then vecBitG f x p else some .zero
    | _ => (vecBitF (f + 1) v p).map GNF.ofNF

end

/-! ## Values -/

def GAtom.eval (E : Env) : GAtom → Bool
  | .base a => a.eval E
  | .and a b => a.eval E && b.eval E
  | .vreg r p => (E.zmms r).getLsbD p

def xorAllG (E : Env) : List GAtom → Bool
  | [] => false
  | a :: l => a.eval E ^^ xorAllG E l

def GNF.eval (E : Env) (n : GNF) : Bool := n.c ^^ xorAllG E n.atoms

theorem xorAllG_append (E : Env) (l l' : List GAtom) : xorAllG E (l ++ l') = (xorAllG E l ^^ xorAllG E l') := by
  induction l with
  | nil => simp [xorAllG]
  | cons x xs ih => simp [xorAllG, ih]

theorem GNF.eval_xor (E : Env) (a b : GNF) : (a.xor b).eval E = (a.eval E ^^ b.eval E) := by
  simp only [GNF.eval, GNF.xor, xorAllG_append]
  cases a.c <;> cases b.c <;> cases xorAllG E a.atoms <;> cases xorAllG E b.atoms <;> rfl

theorem GNF.eval_zero (E : Env) : GNF.zero.eval E = false := rfl

theorem GNF.eval_ofNF (E : Env) (n : NF) : (GNF.ofNF n).eval E = n.eval E := by
  have h : ∀ l : List Atom, xorAllG E (l.map .base) = xorAll E l := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, xorAllG, xorAll, ih, GAtom.eval]
  simp only [GNF.eval, GNF.ofNF, NF.eval, h]

theorem GNF.eval_isConst {E : Env} {a : GNF} {b : Bool} (h : a.isConst = some b) : a.eval E = b := by
  rcases a with ⟨c, _ | ⟨x, l⟩⟩
  · simp only [GNF.isConst, Option.some.injEq] at h
    subst h
    simp [GNF.eval, xorAllG]
  · simp [GNF.isConst] at h

theorem asBase_mapM {l : List GAtom} {as : List Atom} (h : l.mapM GAtom.asBase = some as) : l = as.map .base := by
  induction l generalizing as with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨a, ha, bs, hbs, rfl⟩ := h
    cases x with
    | base a' =>
      simp only [GAtom.asBase, Option.some.injEq] at ha
      subst ha
      simp [ih hbs]
    | _ => simp [GAtom.asBase] at ha

theorem xorAllG_base (E : Env) (l : List Atom) : xorAllG E (l.map .base) = xorAll E l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, xorAllG, xorAll, ih, GAtom.eval]

theorem xorAllG_prods (E : Env) (as bs : List Atom) :
    xorAllG E (as.flatMap fun x => bs.map fun y => .and x y) = (xorAll E as && xorAll E bs) := by
  have hrow : ∀ x : Atom, xorAllG E (bs.map fun y => .and x y) = (x.eval E && xorAll E bs) := by
    intro x
    induction bs with
    | nil => simp [xorAllG, xorAll]
    | cons y ys ih =>
      simp only [List.map_cons, xorAllG, xorAll, ih, GAtom.eval]
      cases x.eval E <;> simp
  induction as with
  | nil => simp [xorAllG, xorAll]
  | cons x xs ih =>
    rw [List.flatMap_cons, xorAllG_append, ih, hrow, xorAll]
    cases x.eval E <;> cases xorAll E xs <;> cases xorAll E bs <;> rfl

theorem mulG_ok {E : Env} {a b n : GNF} (h : mulG a b = some n) : n.eval E = (a.eval E && b.eval E) := by
  unfold mulG at h
  rcases ha : a.isConst with _ | _ | _ <;> rcases hb : b.isConst with _ | _ | _ <;>
    simp only [ha, hb, Option.some.injEq] at h <;>
    first
    | (subst h; simp [GNF.eval_isConst ha, GNF.eval_zero]; done)
    | (subst h; simp [GNF.eval_isConst hb, GNF.eval_zero]; done)
    | (subst h; simp [GNF.eval_isConst ha, GNF.eval_isConst hb, GNF.eval_zero]; done)
    | skip
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨as, has, bs, hbs, rfl⟩ := h
  have ea := asBase_mapM has
  have eb := asBase_mapM hbs
  rcases a with ⟨ca, la⟩
  rcases b with ⟨cb, lb⟩
  simp only at ea eb ⊢
  subst ea eb
  cases ca <;> cases cb <;>
    simp only [GNF.eval, xorAllG_append, xorAllG_prods, xorAllG_base, Bool.and_false, Bool.and_true, ite_true,
      ite_false, Bool.false_eq_true, List.append_nil, List.nil_append] <;>
    cases xorAll E as <;> cases xorAll E bs <;> rfl

theorem affAcc_ok {E : Env} {F : Nat → Option GNF} {G : Nat → Bool} :
    ∀ {n : Nat} {s : GNF}, (∀ k < n, ∀ t, F k = some t → t.eval E = G k) → affAcc F n = some s →
      s.eval E = xorBits G n
  | 0, s, _, h => by
    simp only [affAcc, Option.some.injEq] at h
    subst h
    rfl
  | n + 1, s, hF, h => by
    simp only [affAcc, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨s0, hs0, t, ht, rfl⟩ := h
    rw [GNF.eval_xor, affAcc_ok (fun k hk => hF k (by omega)) hs0, hF n (by omega) t ht]
    rfl

section
variable [Labels]

/-- **The normal form is the bit's value**, at every fuel. -/
theorem nf_okG (E : Env) : ∀ f, (∀ x p n, symBitG f x p = some n → p < 64 → (x.eval E).getLsbD p = n.eval E) ∧
    (∀ v p n, vecBitG f v p = some n → (v.eval E).getLsbD p = n.eval E)
  | 0 => ⟨fun _ _ _ h => by simp [symBitG] at h, fun _ _ _ h => by simp [vecBitG] at h⟩
  | f + 1 => by
    obtain ⟨ihS, ihV⟩ := nf_okG E f
    refine ⟨fun x p n h hp => ?_, fun v p n h => ?_⟩
    · unfold symBitG at h
      split at h
      · rename_i v j
        rw [Sym.eval, BitVec.getLsbD_extractLsb', ← ihV _ _ _ h]
        simp [hp]
      · rename_i a b
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨x1, hx1, y1, hy1, rfl⟩ := h
        rw [GNF.eval_xor, ← ihS _ _ _ hx1 hp, ← ihS _ _ _ hy1 hp]
        simp [Sym.eval, BinOp.apply, BitVec.getLsbD_xor]
      · rename_i t m w a
        simp only [Sym.eval, UnOp.apply, Sym.bytesOf, BitVec.getLsbD_ofNat, hp, decide_true, Bool.true_and]
        rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
        by_cases h2 : p < 8 * m ∧ 8 * t + p < 64
        · simp only [h2, and_self, ↓reduceIte] at h
          rw [← ihS _ _ _ h h2.2, ← BitVec.testBit_toNat, Nat.add_comm]
          simp [h2.1]
        · simp only [h2, ↓reduceIte, Option.some.injEq] at h
          subst h
          rw [GNF.eval_zero]
          by_cases h3 : p < 8 * m
          · have h4 : 64 ≤ p + 8 * t := by omega
            simp only [h3, decide_true, Bool.true_and]
            rw [BitVec.testBit_toNat]
            exact BitVec.getLsbD_of_ge _ _ h4
          · simp [h3]
      · rename_i w a
        simp only [Sym.eval, UnOp.apply, ext, low, BitVec.getLsbD_setWidth, hp, decide_true, Bool.true_and]
        by_cases h2 : p < w.bits
        · simp only [h2, ↓reduceIte] at h
          rw [← ihS _ _ _ h hp]
          simp only [h2, decide_true, Bool.true_and]
        · simp only [h2, ↓reduceIte, Option.some.injEq] at h
          subst h
          simp only [h2, decide_false, Bool.false_and, GNF.eval_zero]
      · obtain ⟨nf, hnf, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [GNF.eval_ofNF]
        exact symBitF_ok E hnf hp
    · unfold vecBitG at h
      split at h
      · rename_i r
        simp only [Option.some.injEq] at h
        subst h
        simp [VSym.eval, GNF.eval, xorAllG, GAtom.eval]
      · rename_i w x y
        by_cases hp : p < w.bits
        · simp only [hp, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨a1, ha1, b1, hb1, rfl⟩ := h
          rw [VSym.eval, xor_bit, GNF.eval_xor, ← ihV _ _ _ ha1, ← ihV _ _ _ hb1]
          simp [hp]
        · simp only [hp, ↓reduceIte, Option.some.injEq] at h
          subst h
          rw [VSym.eval, GNF.eval_zero, xor_bit]
          simp [hp]
      · rename_i imm w x y
        by_cases hp : p < w.bits
        · simp only [hp, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
          obtain ⟨s, hs, rfl⟩ := h
          rw [VSym.eval, gf2p8affine_bit imm w _ _ hp, GNF.eval_xor]
          have hc : GNF.eval E ⟨(BitVec.ofNat 8 imm).getLsbD (p % 8), []⟩ =
              (BitVec.ofNat 8 imm).getLsbD (p % 8) := by simp [GNF.eval, xorAllG]
          rw [hc, affAcc_ok (fun k _ t ht => ?_) hs]
          simp only [Option.bind_eq_some_iff] at ht
          obtain ⟨a1, ha1, b1, hb1, hmul⟩ := ht
          rw [mulG_ok hmul, ← ihV _ _ _ ha1, ← ihV _ _ _ hb1]
        · simp only [hp, ↓reduceIte, Option.some.injEq] at h
          subst h
          rw [VSym.eval, GNF.eval_zero]
          simp only [VBin.apply, vext_bit]
          exact BitVec.getLsbD_of_ge _ _ (by omega)
      · rename_i w x
        by_cases hp : p < w.bits
        · simp only [hp, ↓reduceIte] at h
          rw [VSym.eval, low_bit, ← ihV _ _ _ h]
          simp [hp]
        · simp only [hp, ↓reduceIte, Option.some.injEq] at h
          subst h
          rw [VSym.eval, GNF.eval_zero, low_bit]
          simp [hp]
      · obtain ⟨nf, hnf, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [GNF.eval_ofNF]
        exact vecBitF_ok E hnf

/-- A vector's bit, from its normal form. -/
theorem vecBitG_ok (E : Env) {f : Nat} {v : VSym} {p : Nat} {n : GNF} (h : vecBitG f v p = some n) :
    (v.eval E).getLsbD p = n.eval E := (nf_okG E f).2 v p n h

/-- A value's bit below 64, from its normal form. -/
theorem symBitG_ok (E : Env) {f : Nat} {x : Sym} {p : Nat} {n : GNF} (h : symBitG f x p = some n) (hp : p < 64) :
    (x.eval E).getLsbD p = n.eval E := (nf_okG E f).1 x p n h hp

/-- **A region's bit after a walk**, from `symBitG`'s normal form of the byte the walk leaves there. -/
theorem region_bitG {E : Env} {S : SState} {st : MachineData} (hm : Match E S st) (hwf : E.WF) {r o sz : Nat}
    (hr : S.regions[r]? = some sz) (ho : o < sz) {f t : Nat} {n : GNF}
    (h : symBitG f (loadSym S.mem r o 1) t = some n) (ht : t < 8) :
    (memByte st.dmem (E.base r + BitVec.ofNat 64 o)).getLsbD t = n.eval E := by
  have hl := hm.read hwf hr (o := o) (n := 1) (by omega) (by decide)
  rw [getLsbD_memByte, ← symBitG_ok E h (by omega), ← BitVec.testBit_toNat]
  cases hg : st.dmem.get? (E.base r + BitVec.ofNat 64 o) with
  | none =>
    exfalso
    simp only [Mem.loadInt, Mem.loadBytes, List.range_one, List.map_cons, List.map_nil, BitVec.add_zero, hg,
      List.mapM_cons, id] at hl
    simp at hl
  | some b =>
    rw [loadInt_of_get? _ _ 1 (fun _ => b) (fun i hi => by
      obtain rfl : i = 0 := by omega
      simpa using hg)] at hl
    simp only [List.range_one, List.map_cons, List.map_nil, Int.ofBytes, List.foldr_cons, List.foldr_nil,
      Int.zero_mul, Int.zero_add, Option.some.injEq, Int.ofNat_inj] at hl
    simp only [Option.getD_some]
    rw [hl]

end

/-! ## An accumulated image -/

/-- The form `vecBitG` gives bit `p` of `acc ⊕ gf2p8affine(x, broadcast m)` (the vector register `acc` read as it
was, the source bytes from byte `xo` of region `rx`, the matrix from byte `mo` of region `rm`): the eight products,
then the accumulator's bit. -/
def accForm (rm mo rx xo : Nat) (acc : RegMm) (p : Nat) : GNF :=
  ⟨false, (List.range 8).map (fun k => .and (.bit rm (mo + (7 - p % 8)) k) (.bit rx (xo + p / 8) k)) ++
    [.vreg acc p]⟩

theorem xorAllG_range (E : Env) (F : Nat → GAtom) : ∀ n,
    xorAllG E ((List.range n).map F) = xorBits (fun k => (F k).eval E) n
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, xorAllG_append, xorAllG_range E F n]
    simp [xorAllG, xorBits]

/-- **An accumulated image bit**: the accumulator's bit XOR the image bit of the source byte by the matrix. -/
theorem accForm_eval (E : Env) (rm mo rx xo : Nat) (acc : RegMm) (p : Nat) :
    (accForm rm mo rx xo acc p).eval E =
      (xorBits (fun k => (memByte E.mem0 (E.base rm + BitVec.ofNat 64 (mo + (7 - p % 8)))).getLsbD k &&
        (memByte E.mem0 (E.base rx + BitVec.ofNat 64 (xo + p / 8))).getLsbD k) 8 ^^ (E.zmms acc).getLsbD p) := by
  simp only [accForm, GNF.eval, xorAllG_append, xorAllG_range, Bool.false_xor]
  simp [xorAllG, GAtom.eval, Atom.eval]

end

end X86.Pilot.Gf2Affine
