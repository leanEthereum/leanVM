module

public import Elf.X64.Sym
public import ProverAsm.Model.Keccak.Lanes

/-!
# A normal form of the symbolic executor's 64-bit lanes, for Keccak

The executor's lanes of a Keccak round are XORs, ANDs, NOTs and rotations of 64-bit lanes, a
rotation written as a shift pair (`vpsllq`, `vpsrlq`, `vpor`), a rotation by one with an addition
(`vpaddq`) for the left shift, or a byte shuffle (`vpshufb`, which the executor reads as `ror`).
`toNF` maps such a lane to a normal form (`NF`): the rotations recognized, the XORs flattened and
their operands sorted. `eval_toNF`: the normal form has the lane's value.

`nfOps rc` is `ProverAsm.Model.Keccak`'s lanes in the normal form (`LaneOps NF`), the round
constant the lane `rc`. `round_rel`: a round over `nfOps` has, lane by lane, the value of the round
over `u64Ops` on the lanes' values. A block's output lane is then a round's when its normal form is
the model's, a closed computation.
-/

namespace ProverAsm.Keccak.X64

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Model.Keccak
open LeanVM.Parameters LeanVM.Semantics LeanVM.Fast.Keccak

@[expose] public section

/-- A lane's normal form: an atom (a lane the form does not look into), an XOR as a list
(`zero` and `xor`), a rotation left by `0 < n < 64`, an AND, a NOT, and the shifts of a shift
pair. -/
inductive NF where
  | atom (s : Sym)
  | zero
  | xor (a rest : NF)
  | rol (x : NF) (n : Nat)
  | and (a b : NF)
  | not (a : NF)
  | shl (x : NF) (n : Nat)
  | shr (x : NF) (n : Nat)

/-- Equality of normal forms, by structural recursion so that the kernel evaluates it. -/
def NF.beq : NF → NF → Bool
  | .atom s, .atom t => decide (s = t)
  | .zero, .zero => true
  | .xor a r, .xor b q => NF.beq a b && NF.beq r q
  | .rol x n, .rol y k => NF.beq x y && n == k
  | .and a b, .and c d => NF.beq a c && NF.beq b d
  | .not a, .not b => NF.beq a b
  | .shl x n, .shl y k => NF.beq x y && n == k
  | .shr x n, .shr y k => NF.beq x y && n == k
  | _, _ => false

theorem NF.eq_of_beq : ∀ {a b : NF}, NF.beq a b = true → a = b
  | .atom _, .atom _, h => by simpa [NF.beq] using h
  | .zero, .zero, _ => rfl
  | .xor _ _, .xor _ _, h => by
    simp only [NF.beq, Bool.and_eq_true] at h
    rw [NF.eq_of_beq h.1, NF.eq_of_beq h.2]
  | .rol _ _, .rol _ _, h | .shl _ _, .shl _ _, h | .shr _ _, .shr _ _, h => by
    simp only [NF.beq, Bool.and_eq_true, beq_iff_eq] at h
    rw [NF.eq_of_beq h.1, h.2]
  | .and _ _, .and _ _, h => by
    simp only [NF.beq, Bool.and_eq_true] at h
    rw [NF.eq_of_beq h.1, NF.eq_of_beq h.2]
  | .not _, .not _, h => by
    simp only [NF.beq] at h
    rw [NF.eq_of_beq h]
  | .atom _, .zero, h | .atom _, .xor _ _, h | .atom _, .rol _ _, h | .atom _, .and _ _, h
  | .atom _, .not _, h | .atom _, .shl _ _, h | .atom _, .shr _ _, h
  | .zero, .atom _, h | .zero, .xor _ _, h | .zero, .rol _ _, h | .zero, .and _ _, h
  | .zero, .not _, h | .zero, .shl _ _, h | .zero, .shr _ _, h
  | .xor _ _, .atom _, h | .xor _ _, .zero, h | .xor _ _, .rol _ _, h | .xor _ _, .and _ _, h
  | .xor _ _, .not _, h | .xor _ _, .shl _ _, h | .xor _ _, .shr _ _, h
  | .rol _ _, .atom _, h | .rol _ _, .zero, h | .rol _ _, .xor _ _, h | .rol _ _, .and _ _, h
  | .rol _ _, .not _, h | .rol _ _, .shl _ _, h | .rol _ _, .shr _ _, h
  | .and _ _, .atom _, h | .and _ _, .zero, h | .and _ _, .xor _ _, h | .and _ _, .rol _ _, h
  | .and _ _, .not _, h | .and _ _, .shl _ _, h | .and _ _, .shr _ _, h
  | .not _, .atom _, h | .not _, .zero, h | .not _, .xor _ _, h | .not _, .rol _ _, h
  | .not _, .and _ _, h | .not _, .shl _ _, h | .not _, .shr _ _, h
  | .shl _ _, .atom _, h | .shl _ _, .zero, h | .shl _ _, .xor _ _, h | .shl _ _, .rol _ _, h
  | .shl _ _, .and _ _, h | .shl _ _, .not _, h | .shl _ _, .shr _ _, h
  | .shr _ _, .atom _, h | .shr _ _, .zero, h | .shr _ _, .xor _ _, h | .shr _ _, .rol _ _, h
  | .shr _ _, .and _ _, h | .shr _ _, .not _, h | .shr _ _, .shl _ _, h => by
    simp [NF.beq] at h

/-- A key of an atom: the lanes of registers and of memory, literals, and ghost variables (the
values at a cut). -/
def symKey : Sym → List Nat
  | .vreg r j => [0, r.ctorIdx, j]
  | .load r o n => [1, r, o, n]
  | .lit n => [2, n]
  | .var j => [3, j]
  | _ => [4]

/-- A key of a normal form, the order of an XOR's operands. -/
def NF.key : NF → List Nat
  | .atom s => 0 :: symKey s
  | .zero => [1]
  | .xor a r => 2 :: (NF.key a).length :: (NF.key a ++ NF.key r)
  | .rol x n => 3 :: n :: NF.key x
  | .and a b => 4 :: (NF.key a).length :: (NF.key a ++ NF.key b)
  | .not a => 5 :: NF.key a
  | .shl x n => 6 :: n :: NF.key x
  | .shr x n => 7 :: n :: NF.key x

/-- The lexicographic order of keys. -/
def lexLe : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: l, b :: m => a < b || (a == b && lexLe l m)

/-- Insertion into a list sorted by key. -/
def insertNF (x : NF) : List NF → List NF
  | [] => [x]
  | y :: l => if lexLe x.key y.key then x :: y :: l else y :: insertNF x l

/-- Insertion sort by key (an own copy, so that the kernel evaluates it). -/
def sortNF : List NF → List NF
  | [] => []
  | x :: l => insertNF x (sortNF l)

/-- The operands of an XOR, or the normal form alone. -/
def flat : NF → List NF
  | .zero => []
  | .xor a r => a :: flat r
  | t => [t]

/-- The XOR of a list. -/
def ofList : List NF → NF
  | [] => .zero
  | x :: l => .xor x (ofList l)

/-- The XOR of two normal forms: their operands, sorted. -/
def mkXor (a b : NF) : NF := ofList (sortNF (flat a ++ flat b))

/-- A rotation left by `n`, none when `n` is a multiple of 64. -/
def mkRol (x : NF) (n : Nat) : NF := if n % 64 = 0 then x else .rol x (n % 64)

/-- A rotation from the two halves of an OR, else `none`. -/
def orNF : NF → NF → Option NF
  | .shl x n, .shr y k | .shr y k, .shl x n =>
    if NF.beq x y ∧ n + k = 64 ∧ 0 < n ∧ 0 < k then some (mkRol x n) else none
  | _, _ => none

/-- A 64-bit binary operation's normal form, from its operands' (`na`, `nb`). -/
def binNF (op : BinOp) (w : Width) (a b : Sym) (na nb : NF) : NF :=
  let s := Sym.bin op w a b
  match w, op, b with
  | .W64, .xor, _ => mkXor na nb
  | .W64, .and, _ => .and na nb
  | .W64, .or, _ => (orNF na nb).getD (.atom s)
  | .W64, .add, _ => if NF.beq na nb then .shl na 1 else .atom s
  | .W64, .shl, .lit n => if n < 64 then .shl na n else .atom s
  | .W64, .shr, .lit n => if n < 64 then .shr na n else .atom s
  | .W64, .rol, .lit n => if n < 64 then mkRol na n else .atom s
  | .W64, .ror, .lit n => if 0 < n ∧ n < 64 then mkRol na (64 - n) else .atom s
  | _, _, _ => .atom s

/-- A unary operation's normal form, from its operand's. -/
def unNF (op : UnOp) (w : Width) (a : Sym) (na : NF) : NF :=
  match w, op with
  | .W64, .not => .not na
  | _, _ => .atom (.un op w a)

/-- A lane's normal form. -/
def toNF : Sym → NF
  | .bin op w a b => binNF op w a b (toNF a) (toNF b)
  | .un op w a => unNF op w a (toNF a)
  | s => .atom s

/-! ## Words -/

theorem rotateLeft_zero (x : BitVec 64) : x.rotateLeft 0 = x := by
  rw [BitVec.rotateLeft_def]
  simp [BitVec.ushiftRight_eq_zero]

theorem shl_or_shr (x : BitVec 64) {n k : Nat} (h : n + k = 64) (hn : 0 < n) (hk : 0 < k) :
    x <<< n ||| x >>> k = x.rotateLeft n := by
  rw [BitVec.rotateLeft_def, Nat.mod_eq_of_lt (by omega), show 64 - n = k by omega]

theorem shiftCount_lit {n : Nat} (h : n < 64) : shiftCount .W64 (BitVec.ofNat 64 n) = n := by
  simp only [shiftCount, shiftMask, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [show (0x3f : Nat) = 2 ^ 6 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem add_self_eq (x : BitVec 64) : x + x = x <<< 1 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]
  rw [Nat.mul_two]

theorem toBitVec_rot (u : UInt64) {n : Nat} (hn : n < 64) :
    (Keccak.rot u n).toBitVec = u.toBitVec.rotateLeft n := by
  unfold Keccak.rot
  split
  · subst_vars
    rw [rotateLeft_zero]
  · rename_i h0
    rw [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
      BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.rotateLeft_def]
    congr 2
    · simp [Nat.mod_eq_of_lt hn]
    · simp [Nat.mod_eq_of_lt hn]
      omega

variable [Kraken.Labels] (env : Env)

/-- A normal form's value. -/
def NF.eval : NF → BitVec 64
  | .atom s => s.eval env
  | .zero => 0
  | .xor a r => NF.eval a ^^^ NF.eval r
  | .rol x n => (NF.eval x).rotateLeft n
  | .and a b => NF.eval a &&& NF.eval b
  | .not a => ~~~NF.eval a
  | .shl x n => NF.eval x <<< n
  | .shr x n => NF.eval x >>> n

/-! ## The normal form has the lane's value -/

theorem eval_ofList_append (l m : List NF) :
    (ofList (l ++ m)).eval env = (ofList l).eval env ^^^ (ofList m).eval env := by
  induction l with
  | nil => simp [ofList, NF.eval]
  | cons x l ih => simp [ofList, NF.eval, ih, BitVec.xor_assoc]

theorem eval_ofList_perm {l m : List NF} (h : l.Perm m) :
    (ofList l).eval env = (ofList m).eval env := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ofList, NF.eval, ih]
  | swap x y l =>
    simp only [ofList, NF.eval]
    rw [← BitVec.xor_assoc, ← BitVec.xor_assoc, BitVec.xor_comm (NF.eval env y)]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem eval_ofList_flat (a : NF) : (ofList (flat a)).eval env = a.eval env := by
  induction a with
  | zero => rfl
  | xor a r _ ih => simp only [flat, ofList, NF.eval, ih]
  | _ => simp [flat, ofList, NF.eval]

omit [Kraken.Labels] in
theorem insertNF_perm (x : NF) : ∀ l, (insertNF x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: l => by
    unfold insertNF
    split
    · exact List.Perm.refl _
    · exact ((insertNF_perm x l).cons y).trans (List.Perm.swap x y l)

omit [Kraken.Labels] in
theorem sortNF_perm : ∀ l, (sortNF l).Perm l
  | [] => List.Perm.refl _
  | x :: l => (insertNF_perm x _).trans ((sortNF_perm l).cons x)

theorem eval_mkXor (a b : NF) : (mkXor a b).eval env = a.eval env ^^^ b.eval env := by
  rw [mkXor, eval_ofList_perm env (sortNF_perm _), eval_ofList_append,
    eval_ofList_flat, eval_ofList_flat]

theorem eval_mkRol (x : NF) (n : Nat) : (mkRol x n).eval env = (x.eval env).rotateLeft n := by
  unfold mkRol
  split
  · rename_i h
    rw [← BitVec.rotateLeft_mod_eq_rotateLeft, show n % 64 = 0 from h, rotateLeft_zero]
  · rw [NF.eval, BitVec.rotateLeft_mod_eq_rotateLeft]

theorem eval_orNF {na nb r : NF} (h : orNF na nb = some r) :
    r.eval env = na.eval env ||| nb.eval env := by
  unfold orNF at h
  split at h
  · split at h
    · rename_i hc
      obtain ⟨hxy, hnk, hn, hk⟩ := hc
      cases NF.eq_of_beq hxy
      cases h
      rw [eval_mkRol, NF.eval, NF.eval, shl_or_shr _ hnk hn hk]
    · cases h
  · split at h
    · rename_i hc
      obtain ⟨hxy, hnk, hn, hk⟩ := hc
      cases NF.eq_of_beq hxy
      cases h
      rw [eval_mkRol, NF.eval, NF.eval, BitVec.or_comm, shl_or_shr _ hnk hn hk]
    · cases h
  · cases h

theorem eval_binNF (op : BinOp) (w : Width) (a b : Sym) {na nb : NF}
    (ha : na.eval env = a.eval env) (hb : nb.eval env = b.eval env) :
    (binNF op w a b na nb).eval env = (Sym.bin op w a b).eval env := by
  unfold binNF
  split
  · rw [eval_mkXor, ha, hb]; rfl
  · rw [NF.eval, ha, hb]; rfl
  · cases hr : orNF na nb with
    | none => rfl
    | some r => rw [Option.getD_some, eval_orNF env hr, ha, hb]; rfl
  · split
    · rename_i h
      cases NF.eq_of_beq h
      rw [NF.eval, ← add_self_eq, Sym.eval, ← hb, ha]; rfl
    · rfl
  · split
    · rename_i n h
      rw [NF.eval, ha]
      simp only [Sym.eval, BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq, shiftCount_lit h]
    · rfl
  · split
    · rename_i n h
      rw [NF.eval, ha]
      simp only [Sym.eval, BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq, shiftCount_lit h]
      rfl
    · rfl
  · split
    · rename_i n h
      rw [eval_mkRol, ha]
      simp only [Sym.eval, BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq, shiftCount_lit h]
    · rfl
  · split
    · rename_i n h
      rw [eval_mkRol, ha]
      simp only [Sym.eval, BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq,
        shiftCount_lit h.2, BitVec.rotateRight_def, BitVec.rotateLeft_def,
        Nat.mod_eq_of_lt h.2, Nat.mod_eq_of_lt (show 64 - n < 64 by omega),
        show 64 - (64 - n) = n by omega, BitVec.or_comm]
    · rfl
  · rfl

theorem eval_unNF (op : UnOp) (w : Width) (a : Sym) {na : NF} (ha : na.eval env = a.eval env) :
    (unNF op w a na).eval env = (Sym.un op w a).eval env := by
  unfold unNF
  split
  · rw [NF.eval, ha]
    simp only [Sym.eval, UnOp.apply, ext, low, Width.bits, BitVec.setWidth_eq]
  · rfl

/-- **The normal form has the lane's value.** -/
theorem eval_toNF : (s : Sym) → (toNF s).eval env = s.eval env
  | .bin op w a b => eval_binNF env op w a b (eval_toNF a) (eval_toNF b)
  | .un op w a => eval_unNF env op w a (eval_toNF a)
  | .lit _ | .reg _ | .var _ | .ptr _ _ | .label _ | .load _ _ _ | .loadx _ _ _ _ | .retAddr
  | .vreg _ _ | .tern _ _ _ _ _ | .ite _ _ _ => rfl

/-! ## The model's round in the normal form -/

/-- The model's lane operations in the normal form, the round constant the lane `rc`. -/
def nfOps (rc : NF) : LaneOps NF where
  splat _ := rc
  xor := mkXor
  rotl := mkRol
  chi a b c := mkXor a (.and (.not b) c)

omit [Kraken.Labels] in
@[simp] theorem nfOps_xor (r : NF) : (nfOps r).xor = mkXor := rfl
omit [Kraken.Labels] in
@[simp] theorem nfOps_rotl (r : NF) : (nfOps r).rotl = mkRol := rfl
omit [Kraken.Labels] in
@[simp] theorem nfOps_chi (r : NF) : (nfOps r).chi = fun a b c => mkXor a (.and (.not b) c) := rfl
omit [Kraken.Labels] in
@[simp] theorem nfOps_splat (r : NF) (u : UInt64) : (nfOps r).splat u = r := rfl

omit [Kraken.Labels] in
@[simp] theorem u64Ops_xor : u64Ops.xor = (· ^^^ ·) := rfl
omit [Kraken.Labels] in
@[simp] theorem u64Ops_rotl : u64Ops.rotl = Keccak.rot := rfl
omit [Kraken.Labels] in
@[simp] theorem u64Ops_chi : u64Ops.chi = fun a b c => a ^^^ (~~~b &&& c) := rfl
omit [Kraken.Labels] in
@[simp] theorem u64Ops_splat (u : UInt64) : u64Ops.splat u = u := rfl

/-- A normal form has the value of a word. -/
def Rel (x : NF) (u : UInt64) : Prop := x.eval env = u.toBitVec

theorem rel_xor {a b : NF} {u v : UInt64} (ha : Rel env a u) (hb : Rel env b v) :
    Rel env (mkXor a b) (u ^^^ v) := by
  rw [Rel, eval_mkXor, ha, hb, UInt64.toBitVec_xor]

theorem rel_rotl {a : NF} {u : UInt64} {n : Nat} (hn : n < 64) (ha : Rel env a u) :
    Rel env (mkRol a n) (Keccak.rot u n) := by
  rw [Rel, eval_mkRol, ha, toBitVec_rot u hn]

theorem rel_chi {a b c : NF} {u v w : UInt64} (ha : Rel env a u) (hb : Rel env b v)
    (hc : Rel env c w) : Rel env (mkXor a (.and (.not b) c)) (u ^^^ (~~~v &&& w)) := by
  rw [Rel, eval_mkXor, NF.eval, NF.eval, ha, hb, hc, UInt64.toBitVec_xor, UInt64.toBitVec_and,
    UInt64.toBitVec_not]

variable {env}

theorem theta_rel {rcN : NF} {c : Vector NF 5} {c' : Vector UInt64 5}
    (hc : ∀ x (h : x < 5), Rel env c[x] c'[x]) :
    ∀ x (h : x < 5), Rel env (theta (nfOps rcN) c)[x] (theta u64Ops c')[x] := by
  intro x hx
  simp only [theta, Vector.getElem_ofFn, nfOps_xor, nfOps_rotl, u64Ops_xor, u64Ops_rotl]
  exact rel_xor env (hc _ _) (rel_rotl env (by decide) (hc _ _))

theorem piRow_rel {rcN : NF} {a : Vector NF 25} {a' : KeccakState} {d : Vector NF 5}
    {d' : Vector UInt64 5} (ha : ∀ i (h : i < 25), Rel env a[i] a'[i])
    (hd : ∀ x (h : x < 5), Rel env d[x] d'[x]) (y x : Nat) (hx : x < 5) :
    Rel env (piRow (nfOps rcN) a d y)[x] (piRow u64Ops a' d' y)[x] := by
  have ht : ∀ i (h : i < 25), Rel env (t (nfOps rcN) a d i h) (t u64Ops a' d' i h) :=
    fun i h => rel_xor env (ha i h) (hd _ _)
  rcases y with _ | _ | _ | _ | y <;>
  · match x, hx with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ =>
      simp only [piRow, nfOps_rotl, u64Ops_rotl, Vector.getElem_mk, List.getElem_toArray,
        List.getElem_cons_zero, List.getElem_cons_succ]
      first
      | exact ht _ _
      | exact rel_rotl env (by decide) (ht _ _)

theorem chiRow_rel {rcN : NF} {rc : UInt64} (hrc : Rel env rcN rc) {b : Vector NF 5}
    {b' : Vector UInt64 5} (hb : ∀ x (h : x < 5), Rel env b[x] b'[x]) (y x : Nat) (hx : x < 5) :
    Rel env (chiRow (nfOps rcN) b y rc)[x] (chiRow u64Ops b' y rc)[x] := by
  have hchi : ∀ i j k (hi : i < 5) (hj : j < 5) (hk : k < 5),
      Rel env ((nfOps rcN).chi b[i] b[j] b[k]) (u64Ops.chi b'[i] b'[j] b'[k]) :=
    fun i j k hi hj hk => rel_chi env (hb i hi) (hb j hj) (hb k hk)
  unfold chiRow
  split
  · simp only [Vector.getElem_set]
    split
    · exact rel_xor env (hchi _ _ _ _ _ _) hrc
    · match x, hx with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => first | contradiction | exact hchi _ _ _ _ _ _
  · match x, hx with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => exact hchi _ _ _ _ _ _

/-- **A round in the normal form has the value of the round on words**, lane by lane. -/
theorem round_rel {rcN : NF} {rc : UInt64} (hrc : Rel env rcN rc) {a out : Vector NF 25}
    {a' out' : KeccakState} {c : Vector NF 5} {c' : Vector UInt64 5}
    (ha : ∀ i (h : i < 25), Rel env a[i] a'[i]) (hc : ∀ x (h : x < 5), Rel env c[x] c'[x])
    (i : Nat) (hi : i < 25) :
    Rel env (round (nfOps rcN) 5 a out c rc).1[i] (round u64Ops 5 a' out' c' rc).1[i] := by
  rw [round_fst_getElem, round_fst_getElem, ite_pos (by omega), ite_pos (by omega), outRow,
    outRow]
  exact chiRow_rel hrc (fun x hx => piRow_rel ha (theta_rel hc) _ x hx) _ _ _

end

end ProverAsm.Keccak.X64
