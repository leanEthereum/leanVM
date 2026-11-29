module

public import X86.Pilot.DropFields

/-!
# Pilot: the drop glue of a vector of structs

Dropping a vector whose elements (of a fixed size) hold vectors: each element's nonzero capacities' buffers freed,
element by element, then the outer buffer (by a call or a tail jump to `free`), or not at all for `<Vec<T> as
Drop>::drop`, which takes the elements' pointer and count in RDI and RSI. Before the loop, `self`'s own vectors may be
freed. One proof (`spec`) over a `Shape` and a list of boundaries between walks, as `DropFields`: a boundary is
before the loop (`pre`), in an element (`loop`, the element a region of its own at its index), or after it (`post`).
A register a boundary knows is an affine form over `self`, the outer pointer, the count and the index (`Aff`); a
leaf's registers are read back into such forms (`rd`), so one decided check (`allOk`) covers every turn: the back
edge's registers are the head's at the next index, its test the count's.
-/

namespace X86.Pilot.DropLoop

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DropKit
open X86.Pilot.DropFields (cs6 memR memR_iff allOf_of)

@[expose] public section

/-! ## Affine forms -/

/-- `s * self + p * ptr + l * len + i * index + k`. -/
structure Aff where
  s : BitVec 64
  p : BitVec 64
  l : BitVec 64
  i : BitVec 64
  k : BitVec 64

namespace Aff

def cst (n : BitVec 64) : Aff := ⟨0, 0, 0, 0, n⟩
def add (a b : Aff) : Aff := ⟨a.s + b.s, a.p + b.p, a.l + b.l, a.i + b.i, a.k + b.k⟩
def neg (a : Aff) : Aff := ⟨-a.s, -a.p, -a.l, -a.i, -a.k⟩
def scale (n : BitVec 64) (a : Aff) : Aff := ⟨a.s * n, a.p * n, a.l * n, a.i * n, a.k * n⟩
def eqb (a b : Aff) : Bool := a.s == b.s && a.p == b.p && a.l == b.l && a.i == b.i && a.k == b.k
def isCst (a : Aff) : Bool := a.s == 0 && a.p == 0 && a.l == 0 && a.i == 0
/-- At index 0. -/
def at0 (a : Aff) : Aff := ⟨a.s, a.p, a.l, 0, a.k⟩
/-- At the next index. -/
def nx (a : Aff) : Aff := ⟨a.s, a.p, a.l, a.i, a.k + a.i⟩

def val (a : Aff) (S P L : BitVec 64) (i : Nat) : BitVec 64 :=
  a.s * S + a.p * P + a.l * L + a.i * BitVec.ofNat 64 i + a.k

variable {S P L : BitVec 64} {i : Nat}

theorem z_mul (x : BitVec 64) : (0 : BitVec 64) * x = 0 := BitVec.zero_mul
theorem mul_z (x : BitVec 64) : x * (0 : BitVec 64) = 0 := BitVec.mul_zero
theorem o_mul (x : BitVec 64) : (1 : BitVec 64) * x = x := BitVec.one_mul _
theorem add_z (x : BitVec 64) : x + (0 : BitVec 64) = x := BitVec.add_zero _
theorem z_add (x : BitVec 64) : (0 : BitVec 64) + x = x := BitVec.zero_add _

theorem eqb_iff {a b : Aff} : a.eqb b = true ↔ a = b := by
  cases a; cases b
  simp only [eqb, Bool.and_eq_true, beq_iff_eq, mk.injEq, and_assoc]

theorem val_add (a b : Aff) : (a.add b).val S P L i = a.val S P L i + b.val S P L i := by
  simp only [val, add, BitVec.add_mul]
  ac_rfl

theorem val_neg (a : Aff) : a.neg.val S P L i = -(a.val S P L i) := by
  simp only [val, neg, BitVec.neg_mul, BitVec.neg_add, BitVec.sub_eq_add_neg]

theorem val_scale (n : BitVec 64) (a : Aff) : (a.scale n).val S P L i = a.val S P L i * n := by
  simp only [val, scale, BitVec.add_mul]
  ac_rfl

theorem val_cst (n : BitVec 64) : (cst n).val S P L i = n := by
  simp only [val, cst, z_mul, z_add]

theorem val_isCst {a : Aff} (h : a.isCst = true) : a.val S P L i = a.k := by
  simp only [isCst, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  simp only [val, h1, h2, h3, h4, z_mul, z_add]

theorem val_at0 (a : Aff) (j : Nat) : a.at0.val S P L j = a.val S P L 0 := by
  simp only [val, at0, z_mul, show BitVec.ofNat 64 0 = 0 from rfl, mul_z]

theorem val_nx (a : Aff) : a.nx.val S P L i = a.val S P L (i + 1) := by
  simp only [val, nx, BitVec.ofNat_add, BitVec.mul_add, BitVec.mul_one]
  ac_rfl

end Aff

/-! ## The shape -/

/-- A drop glue's shape: `self`'s size, the pushes and saves (as `DropFields.Shape`), `self`'s vectors freed before
the loop, the element's size and vectors (capacity offset, pointer offset), and the outer vector's (capacity, pointer,
count) offsets in `self`, or `none` for a slice in RDI and RSI with nothing freed after the loop. -/
structure Shape where
  sz : Nat
  P : Nat
  saves : List (Reg64 × Nat)
  pre : List (Nat × Nat)
  esz : Nat
  evs : List (Nat × Nat)
  outer : Option (Nat × Nat × Nat)

inductive Ph where
  | pre
  | loop
  | post
  deriving DecidableEq

/-- A boundary between walks: its directive, phase, vectors done (of `self`'s, of the element's), registers known. -/
structure Bnd where
  j : Nat
  ph : Ph
  v : Nat
  rv : List (Reg64 × Aff)

def bget (bs : List Bnd) (i : Nat) : Bnd := bs.getD i ⟨0, .post, 0, []⟩

def selfA : Aff := ⟨1, 0, 0, 0, 0⟩
def ptrA : Aff := ⟨0, 1, 0, 0, 0⟩
def lenA : Aff := ⟨0, 0, 1, 0, 0⟩
/-- `len - index - 1`, the back edge's test. -/
def cntA : Aff := ⟨0, 0, 1, -1, -1⟩

/-- A register lookup. -/
def look (l : List (Reg64 × Aff)) (r : Reg64) : Option Aff := (l.find? fun p => decide (p.1 = r)).map Prod.snd

theorem look_mem {l : List (Reg64 × Aff)} {r : Reg64} {a : Aff} (h : look l r = some a) : (r, a) ∈ l := by
  unfold look at h
  cases hf : l.find? (fun p => decide (p.1 = r)) with
  | none => rw [hf] at h; cases h
  | some p =>
    rw [hf] at h
    cases h
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    rw [← hp]
    exact List.mem_of_find?_eq_some hf

section
variable (sh : Shape)

def regsOf (ph : Ph) : List Nat := [sh.sz, sh.P + 16, if ph = .loop then sh.esz else 0]

/-- A region pointer read. -/
def rdPtr (lp : Bool) (r : Nat) (o : Int) : Option Aff :=
  if r = 0 then some ⟨1, 0, 0, 0, BitVec.ofInt 64 o⟩
  else if r = 2 ∧ lp = true then some ⟨0, 1, 0, BitVec.ofNat 64 sh.esz, BitVec.ofInt 64 o⟩ else none

/-- A load from `self`: the outer pointer or count. -/
def rdLoad (r o n : Nat) : Option Aff :=
  if r = 0 ∧ n = 8 then
    match sh.outer with
    | some (_, p, l) => if o = p then some ptrA else if o = l then some lenA else none
    | none => none
  else none

/-- An operation on read forms. -/
def rdBin (op : BinOp) (w : Width) (a b : Option Aff) (same : Bool) : Option Aff :=
  match op, w, a, b with
  | .add, .W64, some a, some b => some (a.add b)
  | .sub, .W64, some a, some b => some (a.add b.neg)
  | .mul, .W64, some a, some b => if b.isCst then some (a.scale b.k) else none
  | .shl, .W64, some a, some b => if b.isCst ∧ b.k.toNat < 64 then some (a.scale (BitVec.twoPow 64 b.k.toNat)) else none
  | .and, .W64, some a, _ => if same then some a else none
  | _, _, _, _ => none

/-- **A value read as an affine form**, the registers `src` knows, with fuel. -/
def rd (lp : Bool) (src : List (Reg64 × Aff)) : Nat → Sym → Option Aff
  | 0, _ => none
  | f + 1, s => match s with
    | .lit n => some (.cst (BitVec.ofNat 64 n))
    | .reg r => look src r
    | .ptr r o => rdPtr sh lp r o
    | .load r o n => rdLoad sh r o n
    | .bin op w x y => rdBin op w (rd lp src f x) (rd lp src f y) (x == y)
    | _ => none

/-- An equality test read: the difference's form. -/
def cmpK (lp : Bool) (src : List (Reg64 × Aff)) (c : SBool) : Option Aff :=
  match c with
  | .cmp .eq .W64 x y =>
    match rd sh lp src 8 x, rd sh lp src 8 y with
    | some a, some b => some (a.add b.neg)
    | _, _ => none
  | _ => none

/-- A test read: the difference's form, negated or not. -/
def condK (lp : Bool) (src : List (Reg64 × Aff)) (c : SBool) : Option (Aff × Bool) :=
  match c with
  | .not c' => (cmpK sh lp src c').map fun a => (a, true)
  | c => (cmpK sh lp src c).map fun a => (a, false)

/-- A known register's symbolic value at a walk's start: a region pointer, a literal, or the register itself. -/
def symOf (lp : Bool) (r : Reg64) (a : Aff) : Sym :=
  if a.p == 0 && a.l == 0 && a.i == 0 then
    if a.s == 1 then .ptr 0 a.k.toInt else if a.s == 0 then .lit a.k.toNat else .reg r
  else if lp && a.s == 0 && a.p == 1 && a.l == 0 && a.i == BitVec.ofNat 64 sh.esz then .ptr 2 a.k.toInt
  else .reg r

end

/-! ## Values -/

section
variable (sh : Shape)

def selfOf (m : MachineData) : BitVec 64 := reg m .rdi
def wOf (m : MachineData) (o : Nat) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 o)
def ptrOf (m : MachineData) : BitVec 64 :=
  match sh.outer with
  | some (_, p, _) => wOf m p
  | none => reg m .rdi
def lenOf (m : MachineData) : BitVec 64 :=
  match sh.outer with
  | some (_, _, l) => wOf m l
  | none => reg m .rsi
def nOf (m : MachineData) : Nat := (lenOf sh m).toNat
def elemOf (m : MachineData) (i : Nat) : BitVec 64 := ptrOf sh m + BitVec.ofNat 64 (sh.esz * i)
def vl (m : MachineData) (i : Nat) (a : Aff) : BitVec 64 := a.val (selfOf m) (ptrOf sh m) (lenOf sh m) i

end

/-! ## Reading forms back -/

section
variable {sh : Shape} [Labels]

theorem rdPtr_eval {E : Env} {m : MachineData} {i : Nat} {lp : Bool} (hb0 : E.base 0 = selfOf m)
    (hb2 : lp = true → E.base 2 = elemOf sh m i) {r : Nat} {o : Int} {a : Aff} (h : rdPtr sh lp r o = some a) :
    (Sym.ptr r o).eval E = vl sh m i a := by
  show E.base r + BitVec.ofInt 64 o = _
  unfold rdPtr at h
  split at h
  · cases h
    rename_i hr
    subst hr
    simp only [vl, Aff.val, hb0, Aff.o_mul, Aff.z_mul, Aff.add_z]
  · split at h
    · cases h
      rename_i _ hr
      obtain ⟨rfl, hl⟩ := hr
      simp only [vl, Aff.val, hb2 hl, elemOf, Aff.o_mul, Aff.z_mul, Aff.z_add, Aff.add_z, BitVec.ofNat_mul]
    · cases h

theorem rdLoad_eval {E : Env} {m : MachineData} {i : Nat}
    (hld : ∀ o, o + 8 ≤ sh.sz → E.load 0 o 8 = wOf m o)
    (hout : ∀ c p l, sh.outer = some (c, p, l) → p + 8 ≤ sh.sz ∧ l + 8 ≤ sh.sz) {r o n : Nat} {a : Aff}
    (h : rdLoad sh r o n = some a) : (Sym.load r o n).eval E = vl sh m i a := by
  show E.load r o n = _
  unfold rdLoad at h
  split at h
  · rename_i hrn
    obtain ⟨rfl, rfl⟩ := hrn
    split at h
    · rename_i c p l ho
      obtain ⟨hp, hl⟩ := hout c p l ho
      split at h
      · cases h
        rename_i hop
        subst hop
        rw [hld _ hp]
        simp only [vl, Aff.val, ptrA, ptrOf, ho, Aff.o_mul, Aff.z_mul, Aff.z_add, Aff.add_z]
      · split at h
        · cases h
          rename_i hol
          subst hol
          rw [hld _ hl]
          simp only [vl, Aff.val, lenA, lenOf, ho, Aff.o_mul, Aff.z_mul, Aff.z_add, Aff.add_z]
        · cases h
    · cases h
  · cases h

omit [Labels] in
theorem shl_cnt {k : BitVec 64} (h : k.toNat < 64) : shiftCount .W64 k = k.toNat := by
  have h8 : (low .W8 k).toNat = k.toNat := by
    unfold low
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by simp only [Width.bits]; omega)
  unfold shiftCount shiftMask
  rw [h8, show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem rdBin_eval {E : Env} {m : MachineData} {i : Nat} {op : BinOp} {w : Width} {x y : Sym}
    {a b : Option Aff} {same : Bool} {c : Aff}
    (hx : ∀ a', a = some a' → x.eval E = vl sh m i a') (hy : ∀ b', b = some b' → y.eval E = vl sh m i b')
    (hs : same = true → x = y) (h : rdBin op w a b same = some c) :
    (Sym.bin op w x y).eval E = vl sh m i c := by
  show op.apply w (x.eval E) (y.eval E) = _
  unfold rdBin at h
  split at h
  · cases h
    rw [hx _ rfl, hy _ rfl]
    simp only [BinOp.apply, low_W64, ext_W64, vl, Aff.val_add]
  · cases h
    rw [hx _ rfl, hy _ rfl]
    simp only [BinOp.apply, low_W64, ext_W64, vl, Aff.val_add, Aff.val_neg, BitVec.sub_eq_add_neg]
  · split at h
    · cases h
      rename_i hc
      rw [hx _ rfl, hy _ rfl]
      simp only [BinOp.apply, low_W64, ext_W64, vl, Aff.val_scale, Aff.val_isCst hc]
    · cases h
  · split at h
    · cases h
      rename_i hc
      rw [hx _ rfl, hy _ rfl]
      simp only [BinOp.apply, low_W64, ext_W64, vl, Aff.val_scale, Aff.val_isCst hc.1, shl_cnt hc.2,
        BitVec.shiftLeft_eq_mul_twoPow]
    · cases h
  · split at h
    · cases h
      rename_i hsm
      rw [← hs hsm, hx _ rfl]
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    · cases h
  · cases h

/-- **The reader's soundness**: a form read from a symbolic value is its value. -/
theorem rd_eval {E : Env} {m : MachineData} {i : Nat} {lp : Bool} {src : List (Reg64 × Aff)}
    (hb0 : E.base 0 = selfOf m) (hb2 : lp = true → E.base 2 = elemOf sh m i)
    (hreg : ∀ p ∈ src, E.regs p.1 = vl sh m i p.2) (hld : ∀ o, o + 8 ≤ sh.sz → E.load 0 o 8 = wOf m o)
    (hout : ∀ c p l, sh.outer = some (c, p, l) → p + 8 ≤ sh.sz ∧ l + 8 ≤ sh.sz) :
    ∀ f s a, rd sh lp src f s = some a → s.eval E = vl sh m i a := by
  intro f
  induction f with
  | zero => intro s a h; cases h
  | succ f ih =>
    intro s a h
    cases s with
    | lit n =>
      cases h
      show BitVec.ofNat 64 n = _
      simp only [vl, Aff.val_cst]
    | reg r => exact hreg _ (look_mem h)
    | ptr r o => exact rdPtr_eval hb0 hb2 h
    | load r o n => exact rdLoad_eval hld hout h
    | bin op w x y =>
      exact rdBin_eval (fun a' ha => ih x a' ha) (fun b' hb => ih y b' hb) (fun hs => beq_iff_eq.mp hs) h
    | _ => cases h

theorem cmpK_eval {E : Env} {m : MachineData} {i : Nat} {lp : Bool} {src : List (Reg64 × Aff)}
    (hrd : ∀ s a, rd sh lp src 8 s = some a → s.eval E = vl sh m i a) {c : SBool} {a : Aff}
    (h : cmpK sh lp src c = some a) : c.eval E = (vl sh m i a == 0) := by
  unfold cmpK at h
  split at h
  · rename_i x y
    split at h
    · rename_i a1 b1 h1 h2
      cases h
      show CmpOp.apply .eq .W64 (x.eval E) (y.eval E) = _
      rw [hrd _ _ h1, hrd _ _ h2]
      simp only [CmpOp.apply, low_W64, vl, Aff.val_add, Aff.val_neg]
      rw [← BitVec.sub_eq_add_neg]
      cases hq : (a1.val (selfOf m) (ptrOf sh m) (lenOf sh m) i == b1.val (selfOf m) (ptrOf sh m) (lenOf sh m) i)
      · have hne := ne_of_beq_false hq
        symm
        rw [beq_eq_false_iff_ne]
        intro h0
        have h1 := BitVec.sub_add_cancel (a1.val (selfOf m) (ptrOf sh m) (lenOf sh m) i)
          (b1.val (selfOf m) (ptrOf sh m) (lenOf sh m) i)
        rw [h0, Aff.z_add] at h1
        exact hne h1.symm
      · rw [beq_iff_eq.mp hq, BitVec.sub_self]
        rfl
    · cases h
  · cases h

theorem condK_eval {E : Env} {m : MachineData} {i : Nat} {lp : Bool} {src : List (Reg64 × Aff)}
    (hrd : ∀ s a, rd sh lp src 8 s = some a → s.eval E = vl sh m i a) {c : SBool} {a : Aff} {f : Bool}
    (h : condK sh lp src c = some (a, f)) : c.eval E = ((vl sh m i a == 0) != f) := by
  unfold condK at h
  split at h
  · rename_i c'
    cases hc : cmpK sh lp src c' with
    | none => rw [hc] at h; cases h
    | some a' =>
      rw [hc] at h
      cases h
      show (!c'.eval E) = _
      rw [cmpK_eval hrd hc]
      generalize (vl sh m i a == 0) = t
      cases t <;> rfl
  · cases hc : cmpK sh lp src c with
    | none => rw [hc] at h; cases h
    | some a' =>
      rw [hc] at h
      cases h
      rw [cmpK_eval hrd hc]
      generalize (vl sh m i a == 0) = t
      cases t <;> rfl

end

/-! ## The decided check -/

section
variable (sh : Shape)

def zeroR (r o : Nat) : SBool := .cmp .eq .W64 (.load r o 8) (.lit 0)

/-- The vector a position tests next: its region, capacity and pointer offsets. -/
def curV : Ph → Nat → Option (Nat × Nat × Nat)
  | .pre, v => if v < sh.pre.length then some (0, sh.pre.getD v (0, 0)) else none
  | .loop, v => if v < sh.evs.length then some (2, sh.evs.getD v (0, 0)) else none
  | .post, v => if v = 0 then sh.outer.map fun o => (0, o.1, o.2.1) else none

/-- Where a leaf's conditions lead from `B`: the phase and vectors done, whether the index steps, whether the
current capacity was found nonzero. -/
def adv (B : Bnd) (cs : List (SBool × Bool)) : Option (Ph × Nat × Bool × Bool) :=
  match cs with
  | [] => some (B.ph, B.v, false, false)
  | [(c, b)] =>
    match curV sh B.ph B.v with
    | some (r, o, _) => if c == zeroR r o then some (B.ph, if b then B.v + 1 else B.v, false, !b) else none
    | none =>
      match condK sh (B.ph == .loop) B.rv c with
      | some (d, f) =>
        if B.ph == .pre && (d.eqb lenA || d.eqb lenA.neg) then
          some (if b != f then .post else .loop, 0, false, false)
        else if B.ph == .loop && (d.eqb cntA || d.eqb cntA.neg) then
          some (if b != f then .post else .loop, 0, true, false)
        else none
      | none => none
  | _ => none

/-- A target's form as the source reads it: at index 0 from before the loop, at the next index across the back edge. -/
def trOf (B : Bnd) (st : Bool) (a : Aff) : Aff := if B.ph = .pre then a.at0 else if st then a.nx else a

/-- `S`'s registers read as `rv`'s forms (through `tr`); every other callee-saved register saved, or untouched and
unknown to `src`. -/
def regsOk (lp : Bool) (S : SState) (src : List (Reg64 × Aff)) (tr : Aff → Aff) (rv : List (Reg64 × Aff)) : Bool :=
  rv.all (fun p => decide (p.1 ≠ .rsp) && match S.reg p.1 with
    | some s => (match rd sh lp src 8 s with | some a => a.eqb (tr p.2) | none => false)
    | none => false) &&
  cs6.all fun q => memR q rv || memR q sh.saves || (S.reg q == some (.reg q) && !memR q src)

/-- The first boundary (after `b` if `fwd`) at directive `j` with phase `ph` and `v` vectors done. -/
def tgt (bs : List Bnd) (b j : Nat) (ph : Ph) (v : Nat) (fwd : Bool) : Option Nat :=
  (List.range bs.length).find? fun i =>
    (!fwd || decide (b < i)) && (bget bs i).j == j && decide ((bget bs i).ph = ph) && (bget bs i).v == v

def tgtOk (bs : List Bnd) (b j : Nat) (ph : Ph) (v : Nat) (fwd : Bool) (B : Bnd) (S : SState) (st call : Bool) :
    Bool :=
  match tgt bs b j ph v fwd with
  | some i => regsOk sh (B.ph == .loop) S B.rv (trOf B st) (bget bs i).rv &&
      (!call || (bget bs i).rv.all fun p => calleeSaved p.1)
  | none => false

/-- At the exit: the saved registers popped, the others the caller's. -/
def exitOk (S : SState) (src : List (Reg64 × Aff)) : Bool :=
  popsOk S 1 sh.saves && cs6.all fun q => memR q sh.saves || !memR q src

/-- Every block freed. -/
def final (ph : Ph) (v : Nat) : Bool := decide (ph = .post) && v == (if sh.outer.isSome then 1 else 0)

/-- RDI the current vector's pointer: its load, or after the loop the outer pointer. -/
def rdiOk (B : Bnd) (S : SState) (tail : Bool) : Bool :=
  match curV sh B.ph B.v with
  | some (r, _, p) => S.reg .rdi == some (.load r p 8) ||
      (tail && decide (B.ph = .post) && match S.reg .rdi with
        | some s => (match rd sh false B.rv 8 s with | some a => a.eqb ptrA | none => false)
        | none => false)
  | none => false

/-- A leaf's stop, its conditions leading to `ph'`, `v'`. -/
def stopOk (bs : List Bnd) (b jc : Nat) (lf : Leaf) (ph' : Ph) (v' : Nat) (st nz : Bool) : Bool :=
  let B := bget bs b
  match lf.stop with
  | .at j => !nz && lf.S.reg .rsp == some (.ptr 1 8) &&
      tgtOk sh bs b j ph' v' (decide (ph' = B.ph) && v' == B.v && !st) B lf.S st false
  | .call l j => nz && l == "free" && j == jc && decide (B.ph ≠ .post) && lf.S.reg .rsp == some (.ptr 1 0) &&
      rdiOk sh B lf.S false && tgtOk sh bs b j B.ph (B.v + 1) false B lf.S false true
  | .ret a => !nz && a == .load 1 (sh.P + 8) 8 && lf.S.reg .rsp == some (.ptr 1 ((sh.P + 16 : Nat) : Int)) &&
      exitOk sh lf.S B.rv && final sh ph' v'
  | .out l => nz && l == "free" && final sh B.ph (B.v + 1) &&
      lf.S.reg .rsp == some (.ptr 1 ((sh.P + 8 : Nat) : Int)) && rdiOk sh B lf.S true && exitOk sh lf.S B.rv
  | .stuck _ => false

/-- A leaf of the walk from boundary `b`. -/
def leafOk (bs : List Bnd) (b jc : Nat) (lf : Leaf) : Bool :=
  lf.S.regions == regsOf sh (bget bs b).ph && writesWithin lf.S [(1, 0, 8)] &&
  match adv sh (bget bs b) lf.conds with
  | some (ph', v', st, nz) => stopOk sh bs b jc lf ph' v' st nz
  | none => false

/-- The registers the entry knows. -/
def src0 : List (Reg64 × Aff) :=
  match sh.outer with
  | some _ => [(.rdi, selfA)]
  | none => [(.rdi, ptrA), (.rsi, lenA)]

def B0 : Bnd := ⟨0, .pre, 0, src0 sh⟩

def bS (B : Bnd) : SState :=
  init (regsOf sh B.ph) ((.rsp, .ptr 1 8) :: B.rv.map fun p => (p.1, symOf sh (B.ph == .loop) p.1 p.2))

def eS : SState :=
  init (regsOf sh .pre)
    ((.rsp, .ptr 1 ((sh.P + 8 : Nat) : Int)) :: (src0 sh).map fun p => (p.1, symOf sh false p.1 p.2))

/-- An entry leaf's stop: the pushes, then a boundary; or the return, nothing to free. -/
def entryStop (bs : List Bnd) (lf : Leaf) (ph' : Ph) (v' : Nat) (st : Bool) : Bool :=
  match lf.stop with
  | .at j => writesWithin lf.S [(1, 8, sh.P + 8)] && lf.S.reg .rsp == some (.ptr 1 8) &&
      (sh.saves.all fun p => loadSym lf.S.mem 1 p.2 8 == .reg p.1) &&
      tgtOk sh bs 0 j ph' v' false (B0 sh) lf.S st false
  | .ret a => lf.S.mem == [] && a == .load 1 (sh.P + 8) 8 &&
      lf.S.reg .rsp == some (.ptr 1 ((sh.P + 16 : Nat) : Int)) && popsOk lf.S 1 [] && final sh ph' v'
  | _ => false

/-- A leaf of the entry's walk. -/
def entryOk (bs : List Bnd) (lf : Leaf) : Bool :=
  lf.S.regions == regsOf sh .pre &&
  match adv sh (B0 sh) lf.conds with
  | some (ph', v', st, nz) => !nz && entryStop sh bs lf ph' v' st
  | none => false

def offOk : Bool :=
  (sh.pre.all fun p => decide (p.1 + 8 ≤ sh.sz) && decide (p.2 + 8 ≤ sh.sz)) &&
  (sh.evs.all fun p => decide (p.1 + 8 ≤ sh.esz) && decide (p.2 + 8 ≤ sh.esz)) &&
  (match sh.outer with
   | some (c, p, l) => decide (c + 8 ≤ sh.sz) && decide (p + 8 ≤ sh.sz) && decide (l + 8 ≤ sh.sz)
   | none => true) &&
  (sh.saves.all fun p => decide (8 ≤ p.2) && decide (p.2 + 8 ≤ sh.P + 8))

def bndOk (B : Bnd) : Bool :=
  match B.ph with
  | .pre => decide (B.v ≤ sh.pre.length)
  | .loop => decide (B.v ≤ sh.evs.length)
  | .post => B.v == 0

/-- **The decided check**: the offsets in range, the boundaries' positions, the entry's walk and each boundary's. -/
def allOk (c : List Directive) (jt : List (Nat × Nat)) (bs : List Bnd) : Bool :=
  offOk sh && bs.all (bndOk sh) &&
  (match run c jt (bs.map (·.j)) 0 (eS sh) with
   | some lv => lv.all (entryOk sh bs)
   | none => false) &&
  (List.range bs.length).all fun b =>
    match run c jt (bs.map (·.j)) (bget bs b).j (bS sh (bget bs b)) with
    | some lv => lv.all (leafOk sh bs b (DropFields.callRet lv))
    | none => false

end


/-! ## The blocks -/

section
variable [AllocModel] (sh : Shape)

/-- A call's return address slot, region 1's base. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (sh.P + 8)
/-- The stack the function and its `free` calls use. -/
def W (m : MachineData) : BitVec 64 := F sh m - BitVec.ofNat 64 stack
/-- A block's registered size. -/
def bsz (m : MachineData) (p : BitVec 64) : Nat := (live m.dmem p).getD 0
/-- The vector at `base` (capacity, pointer offsets): its block if its capacity is nonzero. -/
def blkAt (m : MachineData) (base : BitVec 64) (o : Nat × Nat) : List (BitVec 64 × Nat) :=
  if word m.dmem (base + BitVec.ofNat 64 o.1) = 0 then [] else
    [(word m.dmem (base + BitVec.ofNat 64 o.2), bsz m (word m.dmem (base + BitVec.ofNat 64 o.2)))]

/-- The `j`th vector's block: `self`'s before the loop, then each element's, then the outer buffer. -/
def slotF (m : MachineData) (j : Nat) : List (BitVec 64 × Nat) :=
  if j < sh.pre.length then blkAt m (selfOf m) (sh.pre.getD j (0, 0))
  else if j - sh.pre.length < nOf sh m * sh.evs.length then
    blkAt m (elemOf sh m ((j - sh.pre.length) / sh.evs.length))
      (sh.evs.getD ((j - sh.pre.length) % sh.evs.length) (0, 0))
  else
    match sh.outer with
    | some (c, p, _) => if j = sh.pre.length + nOf sh m * sh.evs.length then blkAt m (selfOf m) (c, p) else []
    | none => []

/-- The blocks of the first `n` vectors. -/
def upto (m : MachineData) (n : Nat) : List (BitVec 64 × Nat) := ((List.range n).map (slotF sh m)).flatten
def total (m : MachineData) : Nat :=
  sh.pre.length + nOf sh m * sh.evs.length + if sh.outer.isSome then 1 else 0
def blocks (m : MachineData) : List (BitVec 64 × Nat) := upto sh m (total sh m)
/-- The blocks before the outer buffer's. -/
def inner (m : MachineData) : List (BitVec 64 × Nat) := upto sh m (sh.pre.length + nOf sh m * sh.evs.length)

/-- A position's vectors done. -/
def lin (m : MachineData) : Ph → Nat → Nat → Nat
  | .pre, v, _ => v
  | .loop, v, i => sh.pre.length + i * sh.evs.length + v
  | .post, v, _ => sh.pre.length + nOf sh m * sh.evs.length + v

/-- The measure's position: each phase change and back edge a step. -/
def lin2 (m : MachineData) : Ph → Nat → Nat → Nat
  | .pre, v, _ => v
  | .loop, v, i => sh.pre.length + 1 + i * (sh.evs.length + 1) + v
  | .post, v, _ => sh.pre.length + 1 + nOf sh m * (sh.evs.length + 1) + v

/-- A position a boundary may hold. -/
def ValidP (m : MachineData) : Ph → Nat → Nat → Prop
  | .pre, v, i => v ≤ sh.pre.length ∧ i = 0
  | .loop, v, i => v ≤ sh.evs.length ∧ i < nOf sh m
  | .post, v, _ => v = 0

/-- The current vector's base: the element in the loop, else `self`. -/
def cB (m : MachineData) (ph : Ph) (i : Nat) : BitVec 64 := if ph = .loop then elemOf sh m i else selfOf m
/-- Region 2's size. -/
def cN (ph : Ph) : Nat := if ph = .loop then sh.esz else 0

/-- A block the value owns: nonnull, live, data memory, apart from the registry, the stack and `self`. -/
def OwnB (m : MachineData) (b : BitVec 64 × Nat) : Prop :=
  b.1 ≠ 0 ∧ live m.dmem b.1 = some b.2 ∧ Mapped m.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ Apart b.1 b.2 base size ∧
    Apart b.1 b.2 (W sh m) (stack + sh.P + 16) ∧ Apart b.1 b.2 (selfOf m) sh.sz

/-- The precondition: `self`, the elements and the stack data memory, not wrapping, apart from each other and the
registry; DF clear; each nonzero capacity's buffer owned, the buffers distinct and apart, those before the outer
buffer apart from the elements. -/
structure Pre (m : MachineData) : Prop where
  sMap : Mapped m.dmem (selfOf m) sh.sz
  sNw : NoWrap (selfOf m) sh.sz
  sp : stack + sh.P + 8 ≤ (rspOf m).toNat
  wMap : Mapped m.dmem (W sh m) (stack + sh.P + 16)
  wNw : NoWrap (W sh m) (stack + sh.P + 16)
  wG : Apart (W sh m) (stack + sh.P + 16) base size
  sW : Apart (selfOf m) sh.sz (W sh m) (stack + sh.P + 16)
  sG : Apart (selfOf m) sh.sz base size
  df : m.df = false
  tMap : Mapped m.dmem (ptrOf sh m) (sh.esz * nOf sh m)
  tNw : NoWrap (ptrOf sh m) (sh.esz * nOf sh m)
  tW : Apart (ptrOf sh m) (sh.esz * nOf sh m) (W sh m) (stack + sh.P + 16)
  tG : Apart (ptrOf sh m) (sh.esz * nOf sh m) base size
  tS : Apart (ptrOf sh m) (sh.esz * nOf sh m) (selfOf m) sh.sz
  own : ∀ b ∈ blocks sh m, OwnB sh m b
  dist : (blocks sh m).Pairwise fun b b' => b.1 ≠ b'.1 ∧ Apart b.1 b.2 b'.1 b'.2
  tB : ∀ b ∈ inner sh m, Apart b.1 b.2 (ptrOf sh m) (sh.esz * nOf sh m)

/-- The postcondition: the owned buffers freed (`Eff`), the function's stack below RSP the only other change; the
callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  Eff m m' (blocks sh m) (W sh m) (stack + sh.P + 8) ∧ ∀ r, calleeSaved r = true → reg m' r = reg m r

/-- A walk's regions: `self`, the frame, the element (in the loop; else empty, at `self`). -/
def R (m : MachineData) (ph : Ph) (i : Nat) : List (BitVec 64 × Nat) :=
  [(selfOf m, sh.sz), (F sh m, sh.P + 16), (cB sh m ph i, cN sh ph)]

/-- The bytes kept to the end: the saves, the return address, `self`, the elements. -/
structure Kp (m d : MachineData) : Prop where
  saves : ∀ p ∈ sh.saves, word d.dmem (F sh m + BitVec.ofNat 64 p.2) = reg m p.1
  ret : ∀ j < 8, d.dmem.get? (rspOf m + BitVec.ofNat 64 j) = m.dmem.get? (rspOf m + BitVec.ofNat 64 j)
  self : ∀ j < sh.sz, d.dmem.get? (selfOf m + BitVec.ofNat 64 j) = m.dmem.get? (selfOf m + BitVec.ofNat 64 j)
  store : ∀ j < sh.esz * nOf sh m,
    d.dmem.get? (ptrOf sh m + BitVec.ofNat 64 j) = m.dmem.get? (ptrOf sh m + BitVec.ofNat 64 j)

/-- Addresses outside the kept bytes. -/
def Excl (m : MachineData) (X : BitVec 64 → Prop) : Prop :=
  (∀ p ∈ sh.saves, ∀ j < 8, ¬X (F sh m + BitVec.ofNat 64 p.2 + BitVec.ofNat 64 j)) ∧
  (∀ j < 8, ¬X (rspOf m + BitVec.ofNat 64 j)) ∧ (∀ j < sh.sz, ¬X (selfOf m + BitVec.ofNat 64 j)) ∧
  ∀ j < sh.esz * nOf sh m, ¬X (ptrOf sh m + BitVec.ofNat 64 j)

/-- **At a boundary** `B`, index `i`: RSP after the pushes, the known registers' forms, the other callee-saved
registers saved or the caller's, the saves, the return address, `self` and the elements kept, the first vectors'
blocks freed. -/
structure At (m : MachineData) (B : Bnd) (i : Nat) (d : MachineData) : Prop where
  rsp : rspOf d = F sh m + BitVec.ofNat 64 8
  regs : ∀ p ∈ B.rv, reg d p.1 = vl sh m i p.2
  keep : ∀ q, calleeSaved q = true → q ∉ sh.saves.map Prod.fst → q ∉ B.rv.map Prod.fst → reg d q = reg m q
  kp : Kp sh m d
  eff : Eff m d (upto sh m (lin sh m B.ph B.v i)) (W sh m) (stack + sh.P + 8)

variable {sh}

theorem upto_succ (m : MachineData) (n : Nat) : upto sh m (n + 1) = upto sh m n ++ slotF sh m n := by
  simp only [upto, List.range_succ, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
    List.flatten_cons, List.flatten_nil, List.append_nil]

theorem upto_add (m : MachineData) (n k : Nat) :
    upto sh m (n + k) = upto sh m n ++ ((List.range k).map fun j => slotF sh m (n + j)).flatten := by
  simp only [upto, List.range_add, List.map_append, List.flatten_append, List.map_map]
  rfl

theorem upto_le {m : MachineData} {n n' : Nat} (h : n ≤ n') : ∃ r, upto sh m n' = upto sh m n ++ r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨_, upto_add m n k⟩

omit [AllocModel] in
theorem curV_some {ph : Ph} {v r c p : Nat} (h : curV sh ph v = some (r, c, p)) :
    r = (if ph = .loop then 2 else 0) ∧
    match ph with
    | .pre => v < sh.pre.length ∧ (c, p) ∈ sh.pre
    | .loop => v < sh.evs.length ∧ (c, p) ∈ sh.evs
    | .post => v = 0 ∧ ∃ l, sh.outer = some (c, p, l) := by
  cases ph with
  | pre =>
    simp only [curV] at h
    split at h
    · rename_i hv
      injection h with h
      injection h with h0 hx
      subst h0
      refine ⟨rfl, hv, ?_⟩
      rw [← hx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]
      exact List.getElem_mem hv
    · cases h
  | loop =>
    simp only [curV] at h
    split at h
    · rename_i hv
      injection h with h
      injection h with h0 hx
      subst h0
      refine ⟨rfl, hv, ?_⟩
      rw [← hx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some]
      exact List.getElem_mem hv
    · cases h
  | post =>
    simp only [curV] at h
    split at h
    · rename_i hv
      cases ho : sh.outer with
      | none => rw [ho] at h; cases h
      | some o =>
        rw [ho] at h
        cases h
        exact ⟨rfl, hv, o.2.2, rfl⟩
    · cases h

/-- The current vector's slot is its block. -/
theorem slot_cur (m : MachineData) {ph : Ph} {v i r c p : Nat} (h : curV sh ph v = some (r, c, p))
    (hv : ValidP sh m ph v i) : slotF sh m (lin sh m ph v i) = blkAt m (cB sh m ph i) (c, p) := by
  cases ph with
  | pre =>
    simp only [curV] at h
    split at h
    · rename_i hlt
      injection h with h
      injection h with _ hx
      simp only [slotF, lin, hlt, ↓reduceIte, cB, reduceCtorEq, hx]
    · cases h
  | loop =>
    simp only [curV] at h
    split at h
    · rename_i hlt
      injection h with h
      injection h with _ hx
      have hi := hv.2
      have hE : 0 < sh.evs.length := by omega
      have h1 : (i + 1) * sh.evs.length ≤ nOf sh m * sh.evs.length := Nat.mul_le_mul_right _ hi
      rw [Nat.succ_mul] at h1
      have hd : (i * sh.evs.length + v) / sh.evs.length = i := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hE, Nat.div_eq_of_lt hlt, Nat.zero_add]
      have hm : (i * sh.evs.length + v) % sh.evs.length = v := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      simp only [slotF, lin, cB, ↓reduceIte, show ¬(sh.pre.length + i * sh.evs.length + v <
        sh.pre.length) by omega, show sh.pre.length + i * sh.evs.length + v - sh.pre.length =
        i * sh.evs.length + v by omega, show i * sh.evs.length + v < nOf sh m * sh.evs.length by omega, hd, hm, hx]
    · cases h
  | post =>
    obtain ⟨-, hv0, l, ho⟩ := curV_some h
    subst hv0
    simp only [slotF, lin, cB, reduceCtorEq, ↓reduceIte, ho, Nat.add_zero, Nat.lt_irrefl,
      show ¬(sh.pre.length + nOf sh m * sh.evs.length < sh.pre.length) by omega, Nat.add_sub_cancel_left]

/-- **A vector done**: the next position's blocks, the current one's and its block. -/
theorem upto_cur (m : MachineData) {ph : Ph} {v i r c p : Nat} (h : curV sh ph v = some (r, c, p))
    (hv : ValidP sh m ph v i) :
    upto sh m (lin sh m ph (v + 1) i) = upto sh m (lin sh m ph v i) ++ blkAt m (cB sh m ph i) (c, p) := by
  rw [← slot_cur m h hv, ← upto_succ]
  cases ph <;> rfl

omit [AllocModel] in
/-- A valid position's vectors are before the outer buffer's. -/
theorem lin_le {m : MachineData} {ph : Ph} {v i : Nat} (hv : ValidP sh m ph v i) :
    lin sh m ph v i ≤ sh.pre.length + nOf sh m * sh.evs.length := by
  cases ph with
  | pre => exact Nat.le_trans hv.1 (Nat.le_add_right _ _)
  | loop =>
    have h1 : (i + 1) * sh.evs.length ≤ nOf sh m * sh.evs.length := Nat.mul_le_mul_right _ hv.2
    have h2 := hv.1
    rw [Nat.succ_mul] at h1
    simp only [lin]
    omega
  | post => simp only [lin, show v = 0 from hv]; omega

/-- The current vector's position is within the blocks: the blocks split around its block. -/
theorem blocks_cur (m : MachineData) {ph : Ph} {v i r c p : Nat} (h : curV sh ph v = some (r, c, p))
    (hv : ValidP sh m ph v i) :
    ∃ rest, blocks sh m = upto sh m (lin sh m ph v i) ++ blkAt m (cB sh m ph i) (c, p) ++ rest := by
  have ht : sh.pre.length + nOf sh m * sh.evs.length ≤ total sh m := Nat.le_add_right _ _
  have hlt : lin sh m ph (v + 1) i ≤ total sh m := by
    cases ph with
    | pre =>
      obtain ⟨-, hl, -⟩ := curV_some h
      simp only [lin]; omega
    | loop =>
      obtain ⟨-, hl, -⟩ := curV_some h
      have h1 : (i + 1) * sh.evs.length ≤ nOf sh m * sh.evs.length := Nat.mul_le_mul_right _ hv.2
      rw [Nat.succ_mul] at h1
      simp only [lin]; omega
    | post =>
      obtain ⟨-, hv0, l, ho⟩ := curV_some h
      simp only [lin, total, ho, Option.isSome_some, ↓reduceIte]; omega
  obtain ⟨rest, hr⟩ := upto_le (m := m) hlt
  exact ⟨rest, by rw [blocks, hr, upto_cur m h hv]⟩

end

/-! ## The steps -/

section
variable [AllocModel] {sh : Shape}

theorem nat_of {m : MachineData} (hpre : Pre sh m) :
    (F sh m).toNat = (rspOf m).toNat - (sh.P + 8) ∧ (W sh m).toNat = (rspOf m).toNat - (sh.P + 8) - stack := by
  have h := hpre.sp
  have hl := (rspOf m).isLt
  constructor
  · unfold F; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  · unfold W F; rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

omit [AllocModel] in
theorem rsp_eq (m : MachineData) : F sh m + BitVec.ofNat 64 (sh.P + 8) = rspOf m := BitVec.sub_add_cancel _ _
theorem wF (m : MachineData) : W sh m + BitVec.ofNat 64 stack = F sh m := BitVec.sub_add_cancel _ _

theorem mem_inner {m : MachineData} {ph : Ph} {v i : Nat} (hv : ValidP sh m ph v i) {b : BitVec 64 × Nat}
    (hb : b ∈ upto sh m (lin sh m ph v i)) : b ∈ inner sh m := by
  obtain ⟨r, hr⟩ := upto_le (m := m) (lin_le hv)
  unfold inner; rw [hr]; exact List.mem_append_left _ hb

theorem inner_blocks {m : MachineData} {b : BitVec 64 × Nat} (hb : b ∈ inner sh m) : b ∈ blocks sh m := by
  obtain ⟨r, hr⟩ := upto_le (m := m) (Nat.le_add_right (sh.pre.length + nOf sh m * sh.evs.length)
    (if sh.outer.isSome then 1 else 0))
  unfold blocks total; rw [hr]; exact List.mem_append_left _ hb

theorem own_upto {m : MachineData} (hpre : Pre sh m) {ph : Ph} {v i : Nat} (hv : ValidP sh m ph v i)
    {b : BitVec 64 × Nat} (hb : b ∈ upto sh m (lin sh m ph v i)) : OwnB sh m b :=
  hpre.own b (inner_blocks (mem_inner hv hb))

theorem clear_of {m : MachineData} {b : BitVec 64 × Nat} (h : OwnB sh m b) : Clear b (W sh m) (stack + sh.P + 8) :=
  ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1.mono (Nat.le_refl _) (by omega)⟩

theorem elem_nat {m : MachineData} (hpre : Pre sh m) {i : Nat} (hi : i < nOf sh m) :
    (elemOf sh m i).toNat = (ptrOf sh m).toNat + sh.esz * i ∧ sh.esz * i + sh.esz ≤ sh.esz * nOf sh m := by
  have h1 : sh.esz * (i + 1) ≤ sh.esz * nOf sh m := Nat.mul_le_mul_left _ hi
  rw [Nat.mul_succ] at h1
  have t0 := hpre.tNw
  unfold NoWrap at t0
  have hl := (ptrOf sh m).isLt
  refine ⟨?_, h1⟩
  unfold elemOf
  rcases Nat.eq_zero_or_pos sh.esz with h0 | h0
  · simp [h0]
  · rw [toNat_add_ofNat _ _ (by omega)]

/-- Region 2 at a valid position: data memory, not wrapping, apart from `self` and the stack. -/
theorem cur_ok {m d : MachineData} (hpre : Pre sh m) {ph : Ph} {v i : Nat} (hv : ValidP sh m ph v i)
    (hst : ∀ j < sh.esz * nOf sh m,
      d.dmem.get? (ptrOf sh m + BitVec.ofNat 64 j) = m.dmem.get? (ptrOf sh m + BitVec.ofNat 64 j)) :
    Mapped d.dmem (cB sh m ph i) (cN sh ph) ∧ NoWrap (cB sh m ph i) (cN sh ph) ∧
      Apart (cB sh m ph i) (cN sh ph) (selfOf m) sh.sz ∧
      Apart (cB sh m ph i) (cN sh ph) (W sh m) (stack + sh.P + 16) := by
  by_cases hl : ph = .loop
  · subst hl
    have hi := hv.2
    obtain ⟨he, h1⟩ := elem_nat hpre hi
    have t0 := hpre.tNw; have tS := hpre.tS; have tW := hpre.tW
    unfold NoWrap at t0; unfold Apart at tS tW
    simp only [cB, cN, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hm : Mapped d.dmem (ptrOf sh m) (sh.esz * nOf sh m) := fun j hj => by
        rw [hst j hj]; exact hpre.tMap j hj
      exact hm.shift (by omega)
    · unfold NoWrap; omega
    · unfold Apart; omega
    · unfold Apart; omega
  · have s0 := hpre.sNw; have sW := hpre.sW
    unfold NoWrap at s0; unfold Apart at sW
    simp only [cB, cN, hl, ↓reduceIte]
    exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), by unfold NoWrap; omega, by unfold Apart; omega,
      by unfold Apart; omega⟩

/-- The stack still data memory. -/
theorem win_mapped {m d : MachineData} (hpre : Pre sh m) {ph : Ph} {v i : Nat} (hv : ValidP sh m ph v i)
    (he : Eff m d (upto sh m (lin sh m ph v i)) (W sh m) (stack + sh.P + 8)) :
    Mapped d.dmem (W sh m) (stack + sh.P + 16) :=
  he.mapped hpre.wMap hpre.wNw fun b hb => by
    obtain ⟨-, -, -, hn, -, hw, -⟩ := own_upto hpre hv hb
    exact ⟨hn, hw.symm⟩

theorem frame_ok {m d : MachineData} (hpre : Pre sh m) {ph : Ph} {v i : Nat} (hv : ValidP sh m ph v i)
    (he : Eff m d (upto sh m (lin sh m ph v i)) (W sh m) (stack + sh.P + 8)) :
    Mapped d.dmem (F sh m) (sh.P + 16) ∧ NoWrap (F sh m) (sh.P + 16) := by
  have w0 := hpre.wNw
  unfold NoWrap at w0
  rw [← wF]
  exact ⟨(win_mapped hpre hv he).shift (by omega), hpre.wNw.shift (by omega) (by omega)⟩

omit [AllocModel] in
theorem symOf_eval [Labels] {m d : MachineData} {ph : Ph} {i : Nat} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {r : Reg64} {a : Aff} (hr : reg d r = vl sh m i a) :
    (symOf sh (ph == .loop) r a).eval (Env.ofMachine d (R sh m ph i) vars ret) = reg d r := by
  unfold symOf
  split
  · rename_i h1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨⟨hp, hl⟩, hi⟩ := h1
    split
    · rename_i h2
      simp only [beq_iff_eq] at h2
      rw [hr]
      show selfOf m + BitVec.ofInt 64 a.k.toInt = _
      simp only [BitVec.ofInt_toInt, vl, Aff.val, hp, hl, hi, h2, Aff.o_mul, Aff.z_mul, Aff.add_z]
    · split
      · rename_i _ h2
        simp only [beq_iff_eq] at h2
        rw [hr]
        show BitVec.ofNat 64 a.k.toNat = _
        simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, vl, Aff.val, hp, hl, hi, h2, Aff.z_mul, Aff.z_add]
      · rfl
  · split
    · rename_i _ h2
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      obtain ⟨⟨⟨⟨hlp, hs⟩, hp⟩, hl⟩, hi⟩ := h2
      have hph : ph = .loop := hlp
      subst hph
      rw [hr]
      show elemOf sh m i + BitVec.ofInt 64 a.k.toInt = _
      simp only [BitVec.ofInt_toInt, vl, Aff.val, hs, hp, hl, hi, elemOf, Aff.o_mul, Aff.z_mul, Aff.z_add,
        Aff.add_z, BitVec.ofNat_mul]
    · rfl

theorem env_ok [Labels] {m d : MachineData} (hpre : Pre sh m) {B : Bnd} {i : Nat} (hv : ValidP sh m B.ph B.v i)
    (hat : At sh m B i d) (ret : BitVec 64) :
    (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) ret).WF ∧
      Match (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) ret) (bS sh B) d := by
  obtain ⟨hF, hW⟩ := nat_of hpre
  have sW := hpre.sW
  unfold Apart at sW
  obtain ⟨hFm, hFn⟩ := frame_ok hpre hv hat.eff
  obtain ⟨hcm, hcn, hcs, hcw⟩ := cur_ok hpre hv hat.kp.store
  have hsm : Mapped d.dmem (selfOf m) sh.sz := fun j hj => by rw [hat.kp.self j hj]; exact hpre.sMap j hj
  have hsF : Apart (selfOf m) sh.sz (F sh m) (sh.P + 16) := by unfold Apart; rw [hF]; rw [hW] at sW; omega
  have hFc : Apart (F sh m) (sh.P + 16) (cB sh m B.ph i) (cN sh B.ph) := by
    have := hcw; unfold Apart at this ⊢; rw [hF]; rw [hW] at this; omega
  refine ⟨Env.wf_of ⟨⟨hsm, hpre.sNw⟩, ⟨hFm, hFn⟩, ⟨hcm, hcn⟩, trivial⟩ (by simp [R, hsF, hFc, hcs.symm]),
    match_ofMachine ⟨rfl, rfl, by simp only [cN], trivial⟩ ⟨?_, ?_⟩ trivial trivial trivial⟩
  · exact hat.rsp.trans (eval_ptr rfl 8).symm
  · exact allOf_of fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact (symOf_eval (hat.regs q hq)).symm

theorem load_self [Labels] {m d : MachineData} (hpre : Pre sh m) {B : Bnd} {i : Nat} (hat : At sh m B i d)
    {ret : BitVec 64} {o : Nat} (ho : o + 8 ≤ sh.sz) :
    (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) ret).load 0 o 8 = wOf m o := by
  have hsm : Mapped d.dmem (selfOf m) sh.sz := fun j hj => by rw [hat.kp.self j hj]; exact hpre.sMap j hj
  rw [load_eq (r := 0) rfl hsm ho]
  exact word_congr fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hat.kp.self _ (by omega)

theorem load_elem [Labels] {m d : MachineData} (hpre : Pre sh m) {B : Bnd} {i : Nat} (hl : B.ph = .loop)
    (hi : i < nOf sh m) (hat : At sh m B i d) {ret : BitVec 64} {o : Nat} (ho : o + 8 ≤ sh.esz) :
    (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) ret).load 2 o 8 =
      word m.dmem (elemOf sh m i + BitVec.ofNat 64 o) := by
  obtain ⟨he, h1⟩ := elem_nat hpre hi
  obtain ⟨hcm, -⟩ := cur_ok (ph := .loop) (v := 0) hpre ⟨Nat.zero_le _, hi⟩ hat.kp.store
  have hr : (R sh m B.ph i)[2]? = some (elemOf sh m i, sh.esz) := by simp [R, cB, cN, hl]
  rw [load_eq (r := 2) hr (by simpa [cB, cN] using hcm) ho]
  refine word_congr fun j hj => ?_
  have t0 := hpre.tNw
  unfold NoWrap at t0
  rw [show elemOf sh m i + BitVec.ofNat 64 o + BitVec.ofNat 64 j = ptrOf sh m + BitVec.ofNat 64
    (sh.esz * i + (o + j)) by rw [elemOf, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
      ← BitVec.ofNat_add]]
  exact hat.kp.store _ (by omega)

/-- The hypotheses of the reader's soundness at a boundary. -/
theorem rd_at [Labels] {m d : MachineData} (hpre : Pre sh m) (hoff : offOk sh = true) {B : Bnd} {i : Nat}
    (hat : At sh m B i d) {ret : BitVec 64} :
    ∀ f s a, rd sh (B.ph == .loop) B.rv f s = some a →
      s.eval (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) ret) = vl sh m i a := by
  have hout : ∀ c p l, sh.outer = some (c, p, l) → p + 8 ≤ sh.sz ∧ l + 8 ≤ sh.sz := by
    intro c p l ho
    simp only [offOk, ho, Bool.and_eq_true, decide_eq_true_eq] at hoff
    exact ⟨hoff.1.2.1.2, hoff.1.2.2⟩
  refine rd_eval (Env.base_eq rfl) (fun hl => ?_) (fun p hp => hat.regs p hp) (fun o ho => load_self hpre hat ho) hout
  have : B.ph = .loop := beq_iff_eq.mp hl
  simp [R, cB, this]

end

section
variable [AllocModel] {sh : Shape}

omit [AllocModel] in
theorem Kp.keep {m d d' : MachineData} {X : BitVec 64 → Prop} (h : Kp sh m d) (hs : SameOutside d.dmem d'.dmem X)
    (hx : Excl sh m X) : Kp sh m d' :=
  ⟨fun p hp => (hs.word (hx.1 p hp)).trans (h.saves p hp), fun j hj => (hs _ (hx.2.1 j hj)).trans (h.ret j hj),
    fun j hj => (hs _ (hx.2.2.1 j hj)).trans (h.self j hj), fun j hj => (hs _ (hx.2.2.2 j hj)).trans (h.store j hj)⟩

theorem excl_walk {m : MachineData} (hpre : Pre sh m) (hoff : offOk sh = true) : Excl sh m (InRange (F sh m) 8) := by
  have hsv : ∀ p ∈ sh.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.P + 8 := by
    simp only [offOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hoff
    exact hoff.2
  obtain ⟨hF, hW⟩ := nat_of hpre
  have s0 := hpre.sNw; have w0 := hpre.wNw; have sW := hpre.sW; have hsp := hpre.sp
  have t0 := hpre.tNw; have tW := hpre.tW
  have hl := (rspOf m).isLt
  unfold NoWrap at s0 w0 t0; unfold Apart at sW tW
  refine ⟨fun p hp j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · have := hsv p hp
    range_omega
  · range_omega
  · range_omega
  · range_omega

theorem excl_free {m : MachineData} (hpre : Pre sh m) (hoff : offOk sh = true) {p : BitVec 64} {n : Nat}
    (hpn : NoWrap p n) (hpw : Apart p n (W sh m) (stack + sh.P + 16)) (hps : Apart p n (selfOf m) sh.sz)
    (hpt : Apart p n (ptrOf sh m) (sh.esz * nOf sh m)) :
    Excl sh m fun q => InRange p n q ∨ InRange base size q ∨ InRange (W sh m) stack q := by
  have hsv : ∀ p ∈ sh.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.P + 8 := by
    simp only [offOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hoff
    exact hoff.2
  obtain ⟨hF, hW⟩ := nat_of hpre
  have s0 := hpre.sNw; have w0 := hpre.wNw; have sW := hpre.sW; have hsp := hpre.sp; have sG := hpre.sG
  have wG := hpre.wG; have b0 := base_nw (self := ‹AllocModel›)
  have t0 := hpre.tNw; have tW := hpre.tW; have tG := hpre.tG
  have hl := (rspOf m).isLt
  unfold NoWrap at s0 w0 hpn b0 t0; unfold Apart at sW sG wG hpw hps tW tG hpt
  refine ⟨fun q hq j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · have := hsv q hq
    range_omega
  · range_omega
  · range_omega
  · range_omega

/-- A walk writes only a call's return address slot. -/
theorem walk_same [Labels] {m d d' : MachineData} (hpre : Pre sh m) {B : Bnd} {i : Nat}
    (hv : ValidP sh m B.ph B.v i) (hat : At sh m B i d) {ret : BitVec 64} {S : SState}
    (hm : Match (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) ret) S d') (hww : writesWithin S [(1, 0, 8)] = true) :
    SameOutside d.dmem d'.dmem (InRange (F sh m) 8) := by
  obtain ⟨hwf, -⟩ := env_ok hpre hv hat ret
  have h := hm.sameOutside_range hwf hww (r := 1) (sz := sh.P + 16) (lo := 0) (hi := 8) rfl
    ((frame_ok hpre hv hat.eff).2.mono (by omega)) (by decide)
  simp only [BitVec.add_zero, Nat.sub_zero] at h
  exact h

/-- The window's part from a call's return address slot. -/
theorem in_win {m : MachineData} (hpre : Pre sh m) {q : BitVec 64} (h : InRange (F sh m) 8 q) :
    InRange (W sh m) (stack + sh.P + 8) q := by
  have w0 := hpre.wNw
  unfold NoWrap at w0
  rw [← wF] at h
  exact h.widen (by omega) (hpre.wNw.mono (by omega)) (by decide)

/-- Through a walk, the effects kept. -/
theorem eff_walk [Labels] {m d d' : MachineData} (hpre : Pre sh m) {B : Bnd} {i : Nat}
    (hv : ValidP sh m B.ph B.v i) (hat : At sh m B i d) {ret : BitVec 64} {S : SState}
    (hm : Match (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) ret) S d') (hww : writesWithin S [(1, 0, 8)] = true) :
    Eff m d' (upto sh m (lin sh m B.ph B.v i)) (W sh m) (stack + sh.P + 8) := by
  obtain ⟨hwf, -⟩ := env_ok hpre hv hat ret
  have w0 := hpre.wNw
  unfold NoWrap at w0
  exact DropFields.Eff.keep hat.eff ((walk_same hpre hv hat hm hww).mono fun q h => in_win hpre h) (hm.kept hwf)
    hm.df (hpre.wNw.mono (by omega)) (hpre.wG.mono (by omega) (Nat.le_refl _))
    fun b hb => clear_of (own_upto hpre hv hb)

omit [AllocModel] in
theorem regsOk_spec {lp : Bool} {S : SState} {src : List (Reg64 × Aff)} {tr : Aff → Aff} {rv : List (Reg64 × Aff)}
    (h : regsOk sh lp S src tr rv = true) :
    (∀ p ∈ rv, ∃ s a, S.reg p.1 = some s ∧ rd sh lp src 8 s = some a ∧ a = tr p.2) ∧
    ∀ q, calleeSaved q = true → q ∉ rv.map Prod.fst → q ∉ sh.saves.map Prod.fst →
      S.reg q = some (.reg q) ∧ q ∉ src.map Prod.fst := by
  simp only [regsOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun p hp => ?_, fun q hq hn hs => ?_⟩
  · have h3 := (h1 p hp).2
    split at h3
    · rename_i s hs
      split at h3
      · rename_i a ha
        exact ⟨s, a, hs, ha, Aff.eqb_iff.mp h3⟩
      · cases h3
    · cases h3
  · have h3 := h2 q (calleeSaved_mem hq)
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h3
    rcases h3 with (h3 | h3) | ⟨h3, h4⟩
    · exact absurd (memR_iff.mp h3) hn
    · exact absurd (memR_iff.mp h3) hs
    · refine ⟨h3, fun hm => ?_⟩
      rw [memR_iff.mpr hm] at h4
      exact absurd h4 (by decide)

/-- **A cut leaf**: the next boundary. -/
theorem at_cut [Labels] {m d d' : MachineData} (hpre : Pre sh m) (hoff : offOk sh = true) {B : Bnd} {i : Nat}
    (hv : ValidP sh m B.ph B.v i) (hat : At sh m B i d) {ret : BitVec 64} {S : SState}
    (hm : Match (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) ret) S d') (hww : writesWithin S [(1, 0, 8)] = true)
    (hsp : S.reg .rsp = some (.ptr 1 8)) {B' : Bnd} {tr : Aff → Aff}
    (hr : regsOk sh (B.ph == .loop) S B.rv tr B'.rv = true) {i' : Nat} (htr : ∀ a, vl sh m i (tr a) = vl sh m i' a)
    (hd : upto sh m (lin sh m B'.ph B'.v i') = upto sh m (lin sh m B.ph B.v i)) : At sh m B' i' d' := by
  obtain ⟨r1, r2⟩ := regsOk_spec hr
  refine ⟨(hm.regs .rsp _ hsp).trans (eval_ptr rfl 8), fun p hp => ?_, fun q hq hs hn => ?_,
    hat.kp.keep (walk_same hpre hv hat hm hww) (excl_walk hpre hoff), hd ▸ eff_walk hpre hv hat hm hww⟩
  · obtain ⟨s, a, hs, ha, rfl⟩ := r1 p hp
    exact (hm.regs p.1 _ hs).trans ((rd_at hpre hoff hat 8 s _ ha).trans (htr p.2))
  · obtain ⟨h1, h2⟩ := r2 q hq hn hs
    exact (hm.regs q _ h1).trans (hat.keep q hq hs h2)

omit [AllocModel] in
theorem cur_off (hoff : offOk sh = true) {ph : Ph} {v r c p : Nat} (h : curV sh ph v = some (r, c, p)) :
    c + 8 ≤ (if ph = .loop then sh.esz else sh.sz) ∧ p + 8 ≤ (if ph = .loop then sh.esz else sh.sz) := by
  simp only [offOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hoff
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := hoff
  obtain ⟨-, hc⟩ := curV_some h
  cases ph with
  | pre => simpa only [reduceCtorEq, ↓reduceIte] using h1 _ hc.2
  | loop => simpa only [↓reduceIte] using h2 _ hc.2
  | post =>
    obtain ⟨-, l, ho⟩ := hc
    rw [ho] at h3
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    simpa only [reduceCtorEq, ↓reduceIte] using And.intro h3.1.1 h3.1.2

/-- A current vector's word, read. -/
theorem ld_cur [Labels] {m d : MachineData} (hpre : Pre sh m) (hoff : offOk sh = true) {B : Bnd} {i : Nat}
    (hv : ValidP sh m B.ph B.v i) (hat : At sh m B i d) {ret : BitVec 64} {r c p : Nat}
    (h : curV sh B.ph B.v = some (r, c, p)) {o : Nat} (ho : o = c ∨ o = p) :
    (Sym.load r o 8).eval (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) ret) =
      word m.dmem (cB sh m B.ph i + BitVec.ofNat 64 o) := by
  obtain ⟨hr, -⟩ := curV_some h
  have hb := cur_off hoff h
  have hb' : o + 8 ≤ (if B.ph = .loop then sh.esz else sh.sz) := by
    rcases ho with rfl | rfl
    · exact hb.1
    · exact hb.2
  show (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) ret).load r o 8 = _
  by_cases hl : B.ph = .loop
  · simp only [hl, ↓reduceIte] at hr hb'
    subst hr
    have hi : i < nOf sh m := by have h' := hv; rw [hl] at h'; exact h'.2
    rw [load_elem hpre hl hi hat hb']
    simp only [cB, hl, ↓reduceIte]
  · simp only [hl, ↓reduceIte] at hr hb'
    subst hr
    rw [load_self hpre hat hb']
    simp only [cB, hl, ↓reduceIte]
    rfl

/-- The current vector's pointer. -/
def cP (m : MachineData) (ph : Ph) (i p : Nat) : BitVec 64 := word m.dmem (cB sh m ph i + BitVec.ofNat 64 p)

omit [AllocModel] in
theorem valid_succ {m : MachineData} {ph : Ph} {v i r c p : Nat} (h : curV sh ph v = some (r, c, p))
    (hv : ValidP sh m ph v i) (hpost : ph ≠ .post) : ValidP sh m ph (v + 1) i := by
  obtain ⟨-, hc⟩ := curV_some h
  cases ph with
  | pre => exact ⟨hc.1, hv.2⟩
  | loop => exact ⟨hc.1, hv.2⟩
  | post => exact absurd rfl hpost

/-- The current vector's block, if its capacity is nonzero: owned, apart from those freed before, the next blocks. -/
theorem cur_blk {m : MachineData} (hpre : Pre sh m) {ph : Ph} {v i r c p : Nat} (h : curV sh ph v = some (r, c, p))
    (hv : ValidP sh m ph v i) (hc : word m.dmem (cB sh m ph i + BitVec.ofNat 64 c) ≠ 0) :
    OwnB sh m (cP (sh := sh) m ph i p, bsz m (cP (sh := sh) m ph i p)) ∧
    (∀ a ∈ upto sh m (lin sh m ph v i), a.1 ≠ cP (sh := sh) m ph i p ∧
      Apart a.1 a.2 (cP (sh := sh) m ph i p) (bsz m (cP (sh := sh) m ph i p))) ∧
    upto sh m (lin sh m ph (v + 1) i) =
      upto sh m (lin sh m ph v i) ++ [(cP (sh := sh) m ph i p, bsz m (cP (sh := sh) m ph i p))] ∧
    (ph ≠ .post → (cP (sh := sh) m ph i p, bsz m (cP (sh := sh) m ph i p)) ∈ inner sh m) := by
  have hb : blkAt m (cB sh m ph i) (c, p) = [(cP (sh := sh) m ph i p, bsz m (cP (sh := sh) m ph i p))] := by
    simp only [blkAt, hc, ↓reduceIte]; rfl
  obtain ⟨rest, hr⟩ := blocks_cur m h hv
  rw [hb] at hr
  have hu := upto_cur m h hv
  rw [hb] at hu
  have hd := hpre.dist
  rw [hr, List.pairwise_append, List.pairwise_append] at hd
  refine ⟨hpre.own _ (by rw [hr]; simp), fun a ha => hd.1.2.2 a ha _ (List.mem_singleton_self _), hu,
    fun hp => mem_inner (valid_succ h hv hp) (by rw [hu]; simp)⟩

/-- The block of the current vector at a machine the effects so far reach: still live and data memory. -/
theorem blk_live {m d : MachineData} (hpre : Pre sh m) {ph : Ph} {v i r c p : Nat}
    (h : curV sh ph v = some (r, c, p)) (hv : ValidP sh m ph v i)
    (hc : word m.dmem (cB sh m ph i + BitVec.ofNat 64 c) ≠ 0)
    (he : Eff m d (upto sh m (lin sh m ph v i)) (W sh m) (stack + sh.P + 8)) :
    live d.dmem (cP (sh := sh) m ph i p) = some (bsz m (cP (sh := sh) m ph i p)) ∧
      Mapped d.dmem (cP (sh := sh) m ph i p) (bsz m (cP (sh := sh) m ph i p)) := by
  obtain ⟨⟨-, hl, hmap, hnw, -⟩, hd, -⟩ := cur_blk hpre h hv hc
  exact ⟨(he.2.1 _ fun b hb => Ne.symm (hd b hb).1).trans hl, fun j hj =>
    he.2.2.2.1 _ (notIn_any hnw (fun b hb => ⟨(own_upto hpre hv hb).2.2.2.1, (hd b hb).2.symm⟩) hj) (hmap j hj)⟩

/-- The effects so far and the current block freed by `free`: the next position's. -/
theorem eff_free {m d d' : MachineData} (hpre : Pre sh m) {ph : Ph} {v i r c p : Nat}
    (h : curV sh ph v = some (r, c, p)) (hv : ValidP sh m ph v i)
    (hc : word m.dmem (cB sh m ph i + BitVec.ofNat 64 c) ≠ 0)
    (he : Eff m d (upto sh m (lin sh m ph v i)) (W sh m) (stack + sh.P + 8)) {WB : BitVec 64}
    (hf : Eff d d' [(cP (sh := sh) m ph i p, bsz m (cP (sh := sh) m ph i p))] WB stack)
    (hw : ∀ q, InRange WB stack q → InRange (W sh m) (stack + sh.P + 8) q) :
    Eff m d' (upto sh m (lin sh m ph (v + 1) i)) (W sh m) (stack + sh.P + 8) := by
  have w0 := hpre.wNw
  unfold NoWrap at w0
  obtain ⟨⟨-, -, -, hnw, -⟩, hd, hu, -⟩ := cur_blk hpre h hv hc
  rw [hu]
  exact he.trans (hf.widen hw) (hpre.wNw.mono (by omega)) (fun b hb => clear_of (own_upto hpre hv hb))
    fun b hb b2 hb2 => by
      rw [List.mem_singleton] at hb2; subst hb2
      exact ⟨(hd b hb).1, hnw, (hd b hb).2⟩

end

section
variable [AllocModel] {sh : Shape}

/-- **A call leaf**: `free` on the current vector's buffer, then the next boundary. -/
theorem at_call [Host] (hfree : Spec (Labels.label "free") FreePre FreePost) {m d : MachineData} (hpre : Pre sh m)
    (hoff : offOk sh = true) {B : Bnd} {i : Nat} (hv : ValidP sh m B.ph B.v i) (hat : At sh m B i d) {k jr : Nat}
    {S : SState} {st : MachineState}
    (hm : Match (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) (Host.addrOf (k + jr)).toBitVec) S st.data)
    (hpc : Stop.Ok (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) (Host.addrOf (k + jr)).toBitVec) k st
      (.call "free" jr))
    (hww : writesWithin S [(1, 0, 8)] = true) (hsp : S.reg .rsp = some (.ptr 1 0)) {r c p : Nat}
    (hcur : curV sh B.ph B.v = some (r, c, p)) (hpost : B.ph ≠ .post) (hdi : S.reg .rdi = some (.load r p 8))
    (hc : word m.dmem (cB sh m B.ph i + BitVec.ofNat 64 c) ≠ 0) {B' : Bnd} (hph : B'.ph = B.ph)
    (hv' : B'.v = B.v + 1) {tr : Aff → Aff} (hr : regsOk sh (B.ph == .loop) S B.rv tr B'.rv = true)
    (htr : ∀ a, vl sh m i (tr a) = vl sh m i a) (hcs : ∀ p ∈ B'.rv, calleeSaved p.1 = true)
    {Q : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + jr) → At sh m B' i st'.data → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  obtain ⟨hF, hW⟩ := nat_of hpre
  have w0 := hpre.wNw; have hsp0 := hpre.sp
  unfold NoWrap at w0
  have hkp := hat.kp.keep (walk_same hpre hv hat hm hww) (excl_walk hpre hoff)
  have he := eff_walk hpre hv hat hm hww
  have hdi' : reg st.data .rdi = cP (sh := sh) m B.ph i p :=
    (hm.regs .rdi _ hdi).trans (ld_cur hpre hoff hv hat hcur (.inr rfl))
  have hsp' : rspOf st.data = F sh m := (hm.regs .rsp _ hsp).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
  obtain ⟨⟨hp0, -, -, hnw, hg, hwp, hps⟩, -, -, hin⟩ := cur_blk hpre hcur hv hc
  obtain ⟨hl', hmap'⟩ := blk_live hpre hcur hv hc he
  have hpt := hpre.tB _ (hin hpost)
  have hwin : win st.data = W sh m := by unfold win; rw [hsp']; rfl
  have hwm : Mapped st.data.dmem (W sh m) (stack + sh.P + 16) := win_mapped hpre hv he
  have hpreF : FreePre st.data := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, .inr ⟨bsz m (cP (sh := sh) m B.ph i p), ?_⟩⟩
    · rw [hsp', hF]; omega
    · rw [hwin]; exact hwm.mono (by omega)
    · rw [hwin]; exact hpre.wNw.mono (by omega)
    · rw [hwin]; exact hpre.wG.mono (by omega) (Nat.le_refl _)
    · rw [hm.df]; exact hat.eff.2.2.2.2.trans hpre.df
    · rw [hdi']; exact ⟨hl', hmap', hnw, hg, by rw [hwin]; exact hwp.mono (Nat.le_refl _) (by omega)⟩
  refine call_leaf hpc hfree hpreF fun st2 hpc2 hsp2 hq => cont st2 hpc2 ?_
  have h0 : reg st.data .rdi ≠ 0 := by rw [hdi']; exact hp0
  have hl'' := hl'
  rw [← hdi'] at hl''
  obtain ⟨-, -, -, haf, ⟨hcsF, -, -⟩⟩ := hq.2 _ hl'' h0
  have hef := Eff.ofFree hq hl'' h0
  rw [hwin, hdi'] at hef
  rw [hdi'] at haf
  unfold AFrame at haf
  rw [hwin] at haf
  obtain ⟨r1, r2⟩ := regsOk_spec hr
  have he' := eff_free hpre hcur hv hc he hef fun q hq => hq.mono (by omega)
  refine ⟨hsp2.trans (by rw [hsp']), fun q hq => ?_, fun q hq hs hn => ?_,
    hkp.keep haf (excl_free hpre hoff hnw hwp hps hpt), by rw [hph, hv']; exact he'⟩
  · obtain ⟨s, a, hs, ha, rfl⟩ := r1 q hq
    exact (hcsF q.1 (hcs q hq)).trans ((hm.regs q.1 _ hs).trans ((rd_at hpre hoff hat 8 s _ ha).trans (htr q.2)))
  · obtain ⟨h1, h2⟩ := r2 q hq hn hs
    exact (hcsF q hq).trans ((hm.regs q _ h1).trans (hat.keep q hq hs h2))

variable (sh) in
/-- The return. -/
def Ret [Host] (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post sh m st.data

/-- The callee-saved registers at the exit. -/
theorem exit_cs [Labels] {m d : MachineData} (hpre : Pre sh m) (hoff : offOk sh = true) {B : Bnd} {i : Nat}
    (hv : ValidP sh m B.ph B.v i) (hat : At sh m B i d) {ret : BitVec 64} {S : SState} {st : MachineState}
    (hm : Match (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) ret) S st.data) (hex : exitOk sh S B.rv = true) :
    ∀ q, calleeSaved q = true → reg st.data q = reg m q := by
  have hsv : ∀ p ∈ sh.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.P + 8 := by
    simp only [offOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hoff
    exact hoff.2
  simp only [exitOk, Bool.and_eq_true, List.all_eq_true] at hex
  obtain ⟨hpop, hk⟩ := hex
  refine exit_saved hm (r := 1) rfl (frame_ok hpre hv hat.eff).1 hpop
    (fun p hp => ⟨by have := hsv p hp; omega, hat.kp.saves p hp⟩) fun q hq hn => hat.keep q hq hn ?_
  have h3 := hk q (calleeSaved_mem hq)
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h3
  rcases h3 with h3 | h3
  · exact absurd (memR_iff.mp h3) hn
  · intro hm'
    rw [memR_iff.mpr hm'] at h3
    exact absurd h3 (by decide)

/-- **A `ret` leaf**: the return, every block freed. -/
theorem ret_exit [Host] {m d : MachineData} (hpre : Pre sh m) (hoff : offOk sh = true) {B : Bnd} {i : Nat}
    (hv : ValidP sh m B.ph B.v i) (hat : At sh m B i d) {ret : BitVec 64} {S : SState} {st : MachineState}
    (hm : Match (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) ret) S st.data) (hww : writesWithin S [(1, 0, 8)] = true)
    (hsp : S.reg .rsp = some (.ptr 1 ((sh.P + 16 : Nat) : Int)))
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 1 (sh.P + 8) 8).eval (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) ret)))
    (hex : exitOk sh S B.rv = true) (hd : blocks sh m = upto sh m (lin sh m B.ph B.v i)) : Ret sh m st := by
  refine ⟨exit_ret (r := 1) rfl (frame_ok hpre hv hat.eff).1 (by omega) ?_ hpc, exit_rsp hm rfl hsp ?_,
    hd ▸ eff_walk hpre hv hat hm hww, exit_cs hpre hoff hv hat hm hex⟩
  · rw [rsp_eq]; exact word_congr hat.kp.ret
  · rw [show sh.P + 16 = sh.P + 8 + 8 by omega, BitVec.ofNat_add, ← BitVec.add_assoc, rsp_eq]

/-- **A tail jump to `free`** on the current vector's buffer, the last. -/
theorem tail_exit [Host] (hfree : Spec (Labels.label "free") FreePre FreePost) {m d : MachineData} (hpre : Pre sh m)
    (hoff : offOk sh = true) {B : Bnd} {i : Nat} (hv : ValidP sh m B.ph B.v i) (hat : At sh m B i d)
    {ret : BitVec 64} {S : SState} {st : MachineState}
    (hm : Match (Env.ofMachine d (R sh m B.ph i) (fun _ => 0) ret) S st.data) (hww : writesWithin S [(1, 0, 8)] = true)
    (hsp : S.reg .rsp = some (.ptr 1 ((sh.P + 8 : Nat) : Int))) (hpc : st.pc = Labels.label "free") {r c p : Nat}
    (hcur : curV sh B.ph B.v = some (r, c, p)) (hdi : reg st.data .rdi = cP (sh := sh) m B.ph i p)
    (hc : word m.dmem (cB sh m B.ph i + BitVec.ofNat 64 c) ≠ 0) (hex : exitOk sh S B.rv = true)
    (hd : blocks sh m = upto sh m (lin sh m B.ph (B.v + 1) i)) : Eventually (step1 Host.exe) (Ret sh m) st := by
  obtain ⟨d', pc⟩ := st
  simp only at hpc hdi
  subst hpc
  obtain ⟨hF, hW⟩ := nat_of hpre
  have w0 := hpre.wNw; have hsp0 := hpre.sp; have wG := hpre.wG
  unfold NoWrap at w0; unfold Apart at wG
  have hkp := hat.kp.keep (walk_same hpre hv hat hm hww) (excl_walk hpre hoff)
  have he := eff_walk hpre hv hat hm hww
  have hcs := exit_cs hpre hoff hv hat hm hex
  have hsp' : rspOf d' = rspOf m := (hm.regs .rsp _ hsp).trans ((eval_ptr rfl (sh.P + 8)).trans (rsp_eq m))
  obtain ⟨⟨hp0, -, -, hnw, hg, hwp, -⟩, -, -, -⟩ := cur_blk hpre hcur hv hc
  obtain ⟨hl', hmap'⟩ := blk_live hpre hcur hv hc he
  dsimp only at hnw hg hwp
  unfold Apart at hwp
  have hwin : win d' = W sh m + BitVec.ofNat 64 (sh.P + 8) := by
    apply BitVec.eq_of_toNat_eq
    have hl64 := (rspOf m).isLt
    unfold win
    rw [hsp', BitVec.toNat_sub, toNat_add_ofNat _ _ (by omega), hW]
    simp only [BitVec.toNat_ofNat]
    omega
  have hwm : Mapped d'.dmem (W sh m) (stack + sh.P + 16) := win_mapped hpre hv he
  have hpreF : FreePre d' := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, .inr ⟨bsz m (cP (sh := sh) m B.ph i p), ?_⟩⟩
    · rw [hsp']; omega
    · rw [hwin]; exact hwm.shift (by omega)
    · rw [hwin]; exact hpre.wNw.shift (by omega) (by omega)
    · rw [hwin]; unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · rw [hm.df]; exact hat.eff.2.2.2.2.trans hpre.df
    · rw [hdi]
      exact ⟨hl', hmap', hnw, hg, by rw [hwin]; unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
  have h0 : reg d' .rdi ≠ 0 := by rw [hdi]; exact hp0
  have hl'' := hl'
  rw [← hdi] at hl''
  refine Eventually.bind (hfree d' hpreF) fun st3 ⟨hpc3, hsp3, hq⟩ => .done _ ⟨?_, ?_, ?_, ?_⟩
  · rw [hpc3]; unfold retOf; rw [hsp', loadInt_congr hkp.ret]
  · rw [hsp3, hsp']
  · have hef := Eff.ofFree hq hl'' h0
    rw [hwin, hdi] at hef
    rw [hd]
    refine eff_free hpre hcur hv hc he hef fun q hq => ?_
    rcases Nat.eq_zero_or_pos stack with hs0 | hpos
    · unfold InRange at hq; omega
    · exact hq.widen (by omega) (hpre.wNw.mono (by omega)) hpos
  · intro q hcq
    exact (hq.2 _ hl'' h0).2.2.2.2.1 q hcq |>.trans (hcs q hcq)

end

/-! ## Reading the check -/

section
variable {sh : Shape}

/-- The index after a leaf. -/
def ix (i : Nat) : Bool → Nat
  | true => i + 1
  | false => i

theorem tgtOk_spec {bs : List Bnd} {b j : Nat} {ph : Ph} {v : Nat} {fwd : Bool} {B : Bnd} {S : SState}
    {st call : Bool} (h : tgtOk sh bs b j ph v fwd B S st call = true) :
    ∃ i, i < bs.length ∧ (fwd = true → b < i) ∧ (bget bs i).j = j ∧ (bget bs i).ph = ph ∧ (bget bs i).v = v ∧
      regsOk sh (B.ph == .loop) S B.rv (trOf B st) (bget bs i).rv = true ∧
      (call = true → ∀ p ∈ (bget bs i).rv, calleeSaved p.1 = true) := by
  unfold tgtOk at h
  split at h
  · rename_i i hi
    have hm := List.mem_of_find?_eq_some hi
    have hp := List.find?_some hi
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hp
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    refine ⟨i, List.mem_range.mp hm, fun hf => ?_, hp.1.1.2, hp.1.2, hp.2, h.1, fun hc p hq => ?_⟩
    · rcases hp.1.1.1 with h5 | h5
      · rw [hf] at h5; exact absurd h5 (by decide)
      · exact h5
    · rcases h.2 with h5 | h5
      · rw [hc] at h5; exact absurd h5 (by decide)
      · exact h5 p hq
  · exact absurd h (by decide)

theorem leafOk_spec {bs : List Bnd} {b jc : Nat} {lf : Leaf} (h : leafOk sh bs b jc lf = true) :
    lf.S.regions = regsOf sh (bget bs b).ph ∧ writesWithin lf.S [(1, 0, 8)] = true ∧
    ∃ ph' v' st nz, adv sh (bget bs b) lf.conds = some (ph', v', st, nz) ∧
      stopOk sh bs b jc lf ph' v' st nz = true := by
  simp only [leafOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  split at h3
  · rename_i ph' v' st nz ha
    exact ⟨ph', v', st, nz, ha, h3⟩
  · exact absurd h3 (by decide)

theorem entryOk_spec {bs : List Bnd} {lf : Leaf} (h : entryOk sh bs lf = true) :
    lf.S.regions = regsOf sh .pre ∧ ∃ ph' v' st, adv sh (B0 sh) lf.conds = some (ph', v', st, false) ∧
      entryStop sh bs lf ph' v' st = true := by
  simp only [entryOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h3⟩ := h
  refine ⟨h1, ?_⟩
  split at h3
  · rename_i ph' v' st nz ha
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h3
    exact ⟨ph', v', st, h3.1 ▸ ha, h3.2⟩
  · exact absurd h3 (by decide)

theorem allOk_spec {c : List Directive} {jt : List (Nat × Nat)} {bs : List Bnd} (h : allOk sh c jt bs = true) :
    offOk sh = true ∧ (∀ B ∈ bs, bndOk sh B = true) ∧
    (∃ lv, run c jt (bs.map (·.j)) 0 (eS sh) = some lv ∧ ∀ lf ∈ lv, entryOk sh bs lf = true) ∧
    ∀ b < bs.length, ∃ lv, run c jt (bs.map (·.j)) (bget bs b).j (bS sh (bget bs b)) = some lv ∧
      ∀ lf ∈ lv, leafOk sh bs b (DropFields.callRet lv) lf = true := by
  simp only [allOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, ?_, fun b hb => ?_⟩
  · split at h3
    · rename_i lv hr; exact ⟨lv, hr, fun lf hl => List.all_eq_true.mp h3 lf hl⟩
    · exact absurd h3 (by decide)
  · have h5 := h4 b (List.mem_range.mpr hb)
    split at h5
    · rename_i lv hr; exact ⟨lv, hr, fun lf hl => List.all_eq_true.mp h5 lf hl⟩
    · exact absurd h5 (by decide)

theorem bget_mem {bs : List Bnd} {b : Nat} (h : b < bs.length) : bget bs b ∈ bs := by
  unfold bget
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem valid_of {m : MachineData} {B : Bnd} {i : Nat} (h : bndOk sh B = true) (h0 : B.ph = .pre → i = 0)
    (hl : B.ph = .loop → i < nOf sh m) : ValidP sh m B.ph B.v i := by
  unfold bndOk at h
  cases hph : B.ph with
  | pre => rw [hph] at h; exact ⟨of_decide_eq_true h, h0 hph⟩
  | loop => rw [hph] at h; exact ⟨of_decide_eq_true h, hl hph⟩
  | post => rw [hph] at h; exact beq_iff_eq.mp h

theorem lin2_le {m : MachineData} {ph : Ph} {v i : Nat} (hv : ValidP sh m ph v i) :
    lin2 sh m ph v i ≤ sh.pre.length + 2 + nOf sh m * (sh.evs.length + 1) := by
  cases ph with
  | pre => exact Nat.le_trans hv.1 (by omega)
  | loop =>
    have h1 : (i + 1) * (sh.evs.length + 1) ≤ nOf sh m * (sh.evs.length + 1) := Nat.mul_le_mul_right _ hv.2
    have h2 := hv.1
    rw [Nat.succ_mul] at h1
    simp only [lin2]
    omega
  | post => simp only [lin2, show v = 0 from hv]; omega

theorem lin2_succ (m : MachineData) (ph : Ph) (v i : Nat) : lin2 sh m ph (v + 1) i = lin2 sh m ph v i + 1 := by
  cases ph <;> rfl

theorem lin_final {m : MachineData} {ph : Ph} {v i : Nat} (h : final sh ph v = true) :
    lin sh m ph v i = total sh m := by
  simp only [final, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem tr_val {m : MachineData} {B : Bnd} {i : Nat} {st : Bool} (h0 : B.ph = .pre → i = 0)
    (hst : B.ph = .pre → st = false) (a : Aff) : vl sh m i (trOf B st a) = vl sh m (ix i st) a := by
  unfold trOf
  by_cases hp : B.ph = .pre
  · simp only [hp, ↓reduceIte]
    rw [h0 hp, hst hp]
    exact Aff.val_at0 a 0
  · simp only [hp, ↓reduceIte]
    cases st
    · rfl
    · exact Aff.val_nx a

theorem bool_flip {x b f : Bool} (h : b = (x != f)) : x = (b != f) := by
  subst h; cases x <;> cases f <;> rfl

theorem len_zero {m : MachineData} {i : Nat} {d : Aff} (hd : d = lenA ∨ d = lenA.neg) :
    (vl sh m i d == 0) = (nOf sh m == 0) := by
  have hl : vl sh m i lenA = lenOf sh m := by
    simp only [vl, Aff.val, lenA, Aff.z_mul, Aff.o_mul, Aff.z_add, Aff.add_z]
  have hz : (lenOf sh m == 0) = (nOf sh m == 0) := by
    unfold nOf
    cases h : (lenOf sh m == 0)
    · have h' := ne_of_beq_false h
      symm; rw [beq_eq_false_iff_ne]; intro h0; exact h' (BitVec.eq_of_toNat_eq (by simpa using h0))
    · rw [beq_iff_eq.mp h]; rfl
  rcases hd with rfl | rfl
  · rw [hl, hz]
  · simp only [vl, Aff.val_neg]
    rw [show lenA.val (selfOf m) (ptrOf sh m) (lenOf sh m) i = vl sh m i lenA from rfl, hl, ← hz]
    cases h : (lenOf sh m == 0)
    · have h' := ne_of_beq_false h
      rw [beq_eq_false_iff_ne]; intro h0; exact h' (BitVec.neg_eq_zero_iff.mp h0)
    · rw [beq_iff_eq.mp h]; rfl

theorem cnt_eq {L : BitVec 64} {i : Nat} (hi : i < L.toNat) : L - BitVec.ofNat 64 i - 1 = 0 ↔ i + 1 = L.toNat := by
  have hl := L.isLt
  rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
    BitVec.toNat_eq]
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem cnt_zero {m : MachineData} {i : Nat} (hi : i < nOf sh m) {d : Aff} (hd : d = cntA ∨ d = cntA.neg) :
    (vl sh m i d == 0) = (i + 1 == nOf sh m) := by
  have hl : vl sh m i cntA = lenOf sh m - BitVec.ofNat 64 i - 1 := by
    simp only [vl, Aff.val, cntA, Aff.z_mul, Aff.o_mul, Aff.z_add, BitVec.neg_mul, BitVec.sub_eq_add_neg]
  have hz : (lenOf sh m - BitVec.ofNat 64 i - 1 == 0) = (i + 1 == nOf sh m) := by
    cases h : (i + 1 == nOf sh m)
    · rw [beq_eq_false_iff_ne]; intro h0; exact ne_of_beq_false h ((cnt_eq hi).mp h0)
    · rw [beq_iff_eq]; exact (cnt_eq hi).mpr (beq_iff_eq.mp h)
  rcases hd with rfl | rfl
  · rw [hl, hz]
  · simp only [vl, Aff.val_neg]
    rw [show cntA.val (selfOf m) (ptrOf sh m) (lenOf sh m) i = vl sh m i cntA from rfl, hl, ← hz]
    cases h : (lenOf sh m - BitVec.ofNat 64 i - 1 == 0)
    · have h' := ne_of_beq_false h
      rw [beq_eq_false_iff_ne]; intro h0; exact h' (BitVec.neg_eq_zero_iff.mp h0)
    · rw [beq_iff_eq.mp h]; rfl

end

section
variable {sh : Shape} {bs : List Bnd} {b jc : Nat} {lf : Leaf} {ph' : Ph} {v' : Nat} {st nz : Bool}

theorem stopOk_at {j : Nat} (h : stopOk sh bs b jc lf ph' v' st nz = true) (hs : lf.stop = .at j) :
    nz = false ∧ lf.S.reg .rsp = some (.ptr 1 8) ∧
    tgtOk sh bs b j ph' v' (decide (ph' = (bget bs b).ph) && v' == (bget bs b).v && !st) (bget bs b) lf.S st false =
      true := by
  simp only [stopOk, hs, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨h1, h2, h3⟩

theorem stopOk_call {l : Label} {j : Nat} (h : stopOk sh bs b jc lf ph' v' st nz = true) (hs : lf.stop = .call l j) :
    nz = true ∧ l = "free" ∧ j = jc ∧ (bget bs b).ph ≠ .post ∧ lf.S.reg .rsp = some (.ptr 1 0) ∧
    rdiOk sh (bget bs b) lf.S false = true ∧
    tgtOk sh bs b j (bget bs b).ph ((bget bs b).v + 1) false (bget bs b) lf.S false true = true := by
  simp only [stopOk, hs, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem stopOk_ret {a : Sym} (h : stopOk sh bs b jc lf ph' v' st nz = true) (hs : lf.stop = .ret a) :
    nz = false ∧ a = .load 1 (sh.P + 8) 8 ∧ lf.S.reg .rsp = some (.ptr 1 ((sh.P + 16 : Nat) : Int)) ∧
    exitOk sh lf.S (bget bs b).rv = true ∧ final sh ph' v' = true := by
  simp only [stopOk, hs, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

theorem stopOk_out {l : Label} (h : stopOk sh bs b jc lf ph' v' st nz = true) (hs : lf.stop = .out l) :
    nz = true ∧ l = "free" ∧ final sh (bget bs b).ph ((bget bs b).v + 1) = true ∧
    lf.S.reg .rsp = some (.ptr 1 ((sh.P + 8 : Nat) : Int)) ∧ rdiOk sh (bget bs b) lf.S true = true ∧
    exitOk sh lf.S (bget bs b).rv = true := by
  simp only [stopOk, hs, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem stopOk_stuck {i : Nat} (h : stopOk sh bs b jc lf ph' v' st nz = true) (hs : lf.stop = .stuck i) : False := by
  simp only [stopOk, hs] at h
  exact absurd h (by decide)

theorem entryStop_at {j : Nat} (h : entryStop sh bs lf ph' v' st = true) (hs : lf.stop = .at j) :
    writesWithin lf.S [(1, 8, sh.P + 8)] = true ∧ lf.S.reg .rsp = some (.ptr 1 8) ∧
    (∀ p ∈ sh.saves, loadSym lf.S.mem 1 p.2 8 = .reg p.1) ∧
    tgtOk sh bs 0 j ph' v' false (B0 sh) lf.S st false = true := by
  simp only [entryStop, hs, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, h3, h4⟩

theorem entryStop_ret {a : Sym} (h : entryStop sh bs lf ph' v' st = true) (hs : lf.stop = .ret a) :
    lf.S.mem = [] ∧ a = .load 1 (sh.P + 8) 8 ∧ lf.S.reg .rsp = some (.ptr 1 ((sh.P + 16 : Nat) : Int)) ∧
    popsOk lf.S 1 [] = true ∧ final sh ph' v' = true := by
  simp only [entryStop, hs, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

theorem entryStop_other (h : entryStop sh bs lf ph' v' st = true) : (∃ j, lf.stop = .at j) ∨ ∃ a, lf.stop = .ret a := by
  unfold entryStop at h
  split at h
  · exact .inl ⟨_, by assumption⟩
  · exact .inr ⟨_, by assumption⟩
  · exact absurd h (by decide)

theorem rdiOk_spec {B : Bnd} {S : SState} {tail : Bool} (h : rdiOk sh B S tail = true) {r c p : Nat}
    (hc : curV sh B.ph B.v = some (r, c, p)) :
    S.reg .rdi = some (.load r p 8) ∨ (B.ph = .post ∧ ∃ s, S.reg .rdi = some s ∧ rd sh false B.rv 8 s = some ptrA) := by
  unfold rdiOk at h
  rw [hc] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with h | ⟨⟨-, hp⟩, h⟩
  · exact .inl h
  · refine .inr ⟨hp, ?_⟩
    split at h
    · rename_i s hs
      split at h
      · rename_i a ha
        exact ⟨s, hs, by rw [ha, Aff.eqb_iff.mp h]⟩
      · cases h
    · cases h

end

section
variable [AllocModel] {sh : Shape}

/-- **What a leaf's conditions mean**: a capacity found nonzero (a call or tail jump follows), or the next position,
its index, its blocks those of the current one, and progress (or the same position, a later boundary). -/
theorem adv_spec [Labels] {E : Env} {m : MachineData} {B : Bnd} {i : Nat} (hv : ValidP sh m B.ph B.v i)
    (hrd : ∀ s a, rd sh (B.ph == .loop) B.rv 8 s = some a → s.eval E = vl sh m i a)
    (hld : ∀ r c p, curV sh B.ph B.v = some (r, c, p) →
      (Sym.load r c 8).eval E = word m.dmem (cB sh m B.ph i + BitVec.ofNat 64 c))
    {cs : List (SBool × Bool)} (hcd : CondsOk E cs) {ph' : Ph} {v' : Nat} {st nz : Bool}
    (h : adv sh B cs = some (ph', v', st, nz)) :
    (nz = true → ph' = B.ph ∧ v' = B.v ∧ st = false ∧ ∃ r c p, curV sh B.ph B.v = some (r, c, p) ∧
      word m.dmem (cB sh m B.ph i + BitVec.ofNat 64 c) ≠ 0) ∧
    (nz = false → (B.ph = .pre → st = false) ∧ (ph' = .pre → ix i st = 0) ∧ (ph' = .loop → ix i st < nOf sh m) ∧
      upto sh m (lin sh m ph' v' (ix i st)) = upto sh m (lin sh m B.ph B.v i) ∧
      (lin2 sh m B.ph B.v i < lin2 sh m ph' v' (ix i st) ∨ (ph' = B.ph ∧ v' = B.v ∧ st = false))) := by
  have hpre0 : B.ph = .pre → i = 0 := fun hp => by have h' := hv; rw [hp] at h'; exact h'.2
  have hloop : B.ph = .loop → i < nOf sh m := fun hp => by have h' := hv; rw [hp] at h'; exact h'.2
  unfold adv at h
  split at h
  · injection h with h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨fun h => absurd h (by decide), fun _ => ⟨fun _ => rfl, hpre0, hloop, rfl, .inr ⟨rfl, rfl, rfl⟩⟩⟩
  · rename_i c b
    have hcb : c.eval E = b := hcd.1
    split at h
    · rename_i r o p hcur
      split at h
      · rename_i hc
        rw [beq_iff_eq.mp hc] at hcb
        have hz : (word m.dmem (cB sh m B.ph i + BitVec.ofNat 64 o) == 0) = b := by
          rw [← hcb]
          simp only [zeroR, SBool.eval, CmpOp.apply, low_W64]
          rw [hld r o p hcur]
          rfl
        injection h with h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        cases b with
        | true =>
          refine ⟨fun h => absurd h (by decide), fun _ => ⟨fun _ => rfl, hpre0, hloop, ?_, .inl ?_⟩⟩
          · simp only [↓reduceIte, ix]
            rw [upto_cur m hcur hv]
            simp only [blkAt, beq_iff_eq.mp hz, ↓reduceIte, List.append_nil]
          · simp only [↓reduceIte, ix, lin2_succ]
            omega
        | false =>
          refine ⟨fun _ => ⟨by simp, rfl, rfl, r, o, p, hcur, fun h0 => ?_⟩, fun h => absurd h (by decide)⟩
          rw [h0] at hz
          exact absurd hz (by decide)
      · cases h
    · rename_i hcur
      split at h
      · rename_i dd f hk
        have hval := condK_eval hrd hk
        rw [hcb] at hval
        have hx := bool_flip hval
        split at h
        · rename_i hpl
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Aff.eqb_iff] at hpl
          obtain ⟨hph, hd⟩ := hpl
          rw [len_zero hd] at hx
          have hvn : B.v = sh.pre.length := by
            have h' := hv
            rw [hph] at h' hcur
            simp only [curV] at hcur
            have h2 := h'.1
            split at hcur
            · cases hcur
            · omega
          have hi0 := hpre0 hph
          injection h with h
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          cases hbf : (b != f) with
          | false =>
            rw [hbf] at hx
            have hn : nOf sh m ≠ 0 := fun h0 => by rw [h0] at hx; exact absurd hx (by decide)
            refine ⟨fun h => absurd h (by decide), fun _ => ⟨fun _ => rfl, fun h => absurd h (by decide),
              fun _ => ?_, ?_, .inl ?_⟩⟩
            · simp only [ix]; omega
            · rw [hph, hvn, hi0]
              simp only [Bool.false_eq_true, ↓reduceIte, ix, lin, Nat.zero_mul, Nat.add_zero]
            · rw [hph, hvn, hi0]
              simp only [Bool.false_eq_true, ↓reduceIte, ix, lin2, Nat.zero_mul, Nat.add_zero]
              omega
          | true =>
            rw [hbf] at hx
            have hn : nOf sh m = 0 := beq_iff_eq.mp hx
            refine ⟨fun h => absurd h (by decide), fun _ => ⟨fun _ => rfl, fun h => absurd h (by decide),
              fun h => absurd h (by decide), ?_, .inl ?_⟩⟩
            · rw [hph, hvn]
              simp only [↓reduceIte, lin, hn, Nat.zero_mul, Nat.add_zero]
            · rw [hph, hvn]
              simp only [↓reduceIte, lin2, hn, Nat.zero_mul, Nat.add_zero]
              omega
        · split at h
          · rename_i _ hpl
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Aff.eqb_iff] at hpl
            obtain ⟨hph, hd⟩ := hpl
            have hi := hloop hph
            rw [cnt_zero hi hd] at hx
            have hvn : B.v = sh.evs.length := by
              have h' := hv
              rw [hph] at h' hcur
              simp only [curV] at hcur
              have h2 := h'.1
              split at hcur
              · cases hcur
              · omega
            injection h with h
            simp only [Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h
            have hE1 : (i + 1) * (sh.evs.length + 1) = i * (sh.evs.length + 1) + (sh.evs.length + 1) := Nat.succ_mul _ _
            have hE2 : (i + 1) * sh.evs.length = i * sh.evs.length + sh.evs.length := Nat.succ_mul _ _
            cases hbf : (b != f) with
            | false =>
              rw [hbf] at hx
              have hn : i + 1 ≠ nOf sh m := ne_of_beq_false hx
              refine ⟨fun h => absurd h (by decide), fun _ => ⟨(fun h => by rw [hph] at h; exact absurd h (by decide)),
                fun h => absurd h (by decide), fun _ => ?_, ?_, .inl ?_⟩⟩
              · simp only [ix]; omega
              · rw [hph, hvn]
                simp only [Bool.false_eq_true, ↓reduceIte, ix, lin]
                rw [hE2]
                exact congrArg _ (by omega)
              · rw [hph, hvn]
                simp only [Bool.false_eq_true, ↓reduceIte, ix, lin2]
                omega
            | true =>
              rw [hbf] at hx
              have hn : i + 1 = nOf sh m := beq_iff_eq.mp hx
              refine ⟨fun h => absurd h (by decide), fun _ => ⟨(fun h => by rw [hph] at h; exact absurd h (by decide)),
                fun h => absurd h (by decide), fun h => absurd h (by decide), ?_, .inl ?_⟩⟩
              · rw [hph, hvn]
                simp only [↓reduceIte, ix, lin, ← hn]
                rw [hE2]
                exact congrArg _ (by omega)
              · rw [hph, hvn]
                simp only [↓reduceIte, ix, lin2, ← hn]
                omega
          · cases h
      · cases h
  · cases h

end

/-! ## The entry and the contract -/

section
variable [AllocModel] {sh : Shape}

omit [AllocModel] in
theorem src0_ok (m : MachineData) : ∀ p ∈ src0 sh, reg m p.1 = vl sh m 0 p.2 := by
  unfold src0
  cases ho : sh.outer with
  | some o =>
    intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    simp only [vl, Aff.val, selfA, Aff.o_mul, Aff.z_mul, Aff.add_z]
    rfl
  | none =>
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp only [vl, Aff.val, ptrA, ptrOf, ho, Aff.o_mul, Aff.z_mul, Aff.z_add, Aff.add_z]
    · simp only [vl, Aff.val, lenA, lenOf, ho, Aff.o_mul, Aff.z_mul, Aff.z_add, Aff.add_z]

omit [AllocModel] in
theorem out_ok (hoff : offOk sh = true) : ∀ c p l, sh.outer = some (c, p, l) → p + 8 ≤ sh.sz ∧ l + 8 ≤ sh.sz := by
  intro c p l ho
  simp only [offOk, ho, Bool.and_eq_true, decide_eq_true_eq] at hoff
  exact ⟨hoff.1.2.1.2, hoff.1.2.2⟩

theorem entry_env [Labels] {m : MachineData} (hpre : Pre sh m) :
    (Env.ofMachine m (R sh m .pre 0) (fun _ => 0) 0).WF ∧
      Match (Env.ofMachine m (R sh m .pre 0) (fun _ => 0) 0) (eS sh) m := by
  obtain ⟨hF, hW⟩ := nat_of hpre
  have s0 := hpre.sNw; have w0 := hpre.wNw; have sW := hpre.sW
  unfold NoWrap at s0 w0; unfold Apart at sW
  have hFm : Mapped m.dmem (F sh m) (sh.P + 16) := by rw [← wF]; exact hpre.wMap.shift (by omega)
  have hFn : NoWrap (F sh m) (sh.P + 16) := by rw [← wF]; exact hpre.wNw.shift (by omega) (by omega)
  have hsF : Apart (selfOf m) sh.sz (F sh m) (sh.P + 16) := by unfold Apart; rw [hF]; rw [hW] at sW; omega
  obtain ⟨hcm, hcn, hcs, hcw⟩ := cur_ok (d := m) (ph := .pre) (v := 0) hpre ⟨Nat.zero_le _, rfl⟩ fun _ _ => rfl
  have hFc : Apart (F sh m) (sh.P + 16) (cB sh m .pre 0) (cN sh .pre) := by
    have := hcw; unfold Apart at this ⊢; rw [hF]; rw [hW] at this; omega
  refine ⟨Env.wf_of ⟨⟨hpre.sMap, hpre.sNw⟩, ⟨hFm, hFn⟩, ⟨hcm, hcn⟩, trivial⟩ (by simp [R, hsF, hFc, hcs.symm]),
    match_ofMachine ⟨rfl, rfl, by simp only [cN], trivial⟩ ⟨?_, ?_⟩ trivial trivial trivial⟩
  · exact ((eval_ptr rfl (sh.P + 8)).trans (rsp_eq m)).symm
  · exact allOf_of fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact (symOf_eval (src0_ok m q hq)).symm

/-- **The entry's walk to a boundary**: the pushes, nothing freed. -/
theorem entry_at [Labels] {m d : MachineData} (hpre : Pre sh m) (hoff : offOk sh = true) {S : SState}
    (hm : Match (Env.ofMachine m (R sh m .pre 0) (fun _ => 0) 0) S d)
    (hwf : (Env.ofMachine m (R sh m .pre 0) (fun _ => 0) 0).WF) (hreg : S.regions = regsOf sh .pre)
    (hww : writesWithin S [(1, 8, sh.P + 8)] = true) (hsp : S.reg .rsp = some (.ptr 1 8))
    (hsa : ∀ p ∈ sh.saves, loadSym S.mem 1 p.2 8 = .reg p.1) {B' : Bnd}
    (hr : regsOk sh false S (src0 sh) Aff.at0 B'.rv = true) (hd : upto sh m (lin sh m B'.ph B'.v 0) = []) :
    At sh m B' 0 d := by
  have hsv : ∀ p ∈ sh.saves, 8 ≤ p.2 ∧ p.2 + 8 ≤ sh.P + 8 := by
    simp only [offOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hoff
    exact hoff.2
  obtain ⟨hF, hW⟩ := nat_of hpre
  have s0 := hpre.sNw; have w0 := hpre.wNw; have sW := hpre.sW; have hsp0 := hpre.sp
  have t0 := hpre.tNw; have tW := hpre.tW
  have hl := (rspOf m).isLt
  unfold NoWrap at s0 w0 t0; unfold Apart at sW tW
  have hFn : NoWrap (F sh m) (sh.P + 16) := by rw [← wF]; exact hpre.wNw.shift (by omega) (by omega)
  have hs := hm.sameOutside_range hwf hww (r := 1) (sz := sh.P + 16) (lo := 8) (hi := sh.P + 8) rfl
    (hFn.mono (by omega)) (by simp)
  simp only [Nat.add_sub_cancel] at hs
  obtain ⟨r1, r2⟩ := regsOk_spec hr
  have hrd := rd_eval (sh := sh) (E := Env.ofMachine m (R sh m .pre 0) (fun _ => 0) 0) (m := m) (i := 0)
    (lp := false) (src := src0 sh) (Env.base_eq rfl) (fun h => absurd h (by decide)) (fun p hp => src0_ok m p hp)
    (fun o ho => load_eq (r := 0) rfl hpre.sMap ho) (out_ok hoff)
  refine ⟨(hm.regs .rsp _ hsp).trans (eval_ptr rfl 8), fun p hp => ?_, fun q hq hs' hn => ?_,
    ⟨fun p hp => ?_, fun j hj => hs _ ?_, fun j hj => hs _ ?_, fun j hj => hs _ ?_⟩, ?_⟩
  · obtain ⟨s, a, hs1, ha, rfl⟩ := r1 p hp
    exact (hm.regs p.1 _ hs1).trans ((hrd 8 s _ ha).trans (Aff.val_at0 p.2 0))
  · exact hm.regs q _ (r2 q hq hn hs').1
  · have := hsv p hp
    rw [hm.word hwf (r := 1) (sz := sh.P + 16) (by rw [hreg]; rfl) rfl (by omega), hsa p hp]
    rfl
  · range_omega
  · range_omega
  · range_omega
  · rw [hd]
    refine Eff.none (hpre.wNw.mono (by omega)) (hpre.wG.mono (by omega) (Nat.le_refl _)) (hs.mono fun q h => ?_)
      (hm.kept hwf) hm.df
    rw [← wF, BitVec.add_assoc, ← BitVec.ofNat_add] at h
    rcases Nat.eq_zero_or_pos sh.P with hp0 | hpos
    · unfold InRange at h; omega
    · exact h.widen (by omega) (hpre.wNw.mono (by omega)) hpos

/-- **The entry's return**: nothing to free. -/
theorem entry_ret [Host] {m : MachineData} (hpre : Pre sh m) {S : SState} {st : MachineState}
    (hm : Match (Env.ofMachine m (R sh m .pre 0) (fun _ => 0) 0) S st.data)
    (hwf : (Env.ofMachine m (R sh m .pre 0) (fun _ => 0) 0).WF) (hmem : S.mem = [])
    (hsp : S.reg .rsp = some (.ptr 1 ((sh.P + 16 : Nat) : Int)))
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 1 (sh.P + 8) 8).eval (Env.ofMachine m (R sh m .pre 0) (fun _ => 0) 0)))
    (hpop : popsOk S 1 [] = true) (hb : blocks sh m = []) : Ret sh m st := by
  have hd : st.data.dmem = m.dmem := Match.dmem_eq hm hwf hmem
  have w0 := hpre.wNw
  unfold NoWrap at w0
  have hFm : Mapped m.dmem (F sh m) (sh.P + 16) := by rw [← wF]; exact hpre.wMap.shift (by omega)
  refine ⟨exit_ret (r := 1) rfl hFm (by omega) (by rw [rsp_eq]) hpc, exit_rsp hm rfl hsp ?_, ?_, ?_⟩
  · rw [show sh.P + 16 = sh.P + 8 + 8 by omega, BitVec.ofNat_add, ← BitVec.add_assoc, rsp_eq]
  · rw [hb]
    exact Eff.none (hpre.wNw.mono (by omega)) (hpre.wG.mono (by omega) (Nat.le_refl _)) (fun q _ => by rw [hd])
      (by rw [hd]; exact Kept.refl _) hm.df
  · exact exit_saved hm (r := 1) rfl hFm hpop (fun p hp => absurd hp List.not_mem_nil) fun q _ _ => rfl

/-- **The contract**: placed anywhere, a code whose walks pass the check frees each owned buffer. -/
theorem spec [Host] {c : List Directive} {jt : List (Nat × Nat)} {k : Nat} {bs : List Bnd} (hp : Placed c k)
    (hok : allOk sh c jt bs = true) (hfree : Spec (Labels.label "free") FreePre FreePost) :
    Spec (Host.addrOf k) (Pre sh) (Post sh) := by
  intro m hpre
  obtain ⟨hoff, hbnd, ⟨lv0, hrun0, he0⟩, hbs⟩ := allOk_spec hok
  have main : ∀ N K b i, sh.pre.length + 2 + nOf sh m * (sh.evs.length + 1) -
      lin2 sh m (bget bs b).ph (bget bs b).v i = N → bs.length - b = K → b < bs.length →
      ((bget bs b).ph = .pre → i = 0) → ((bget bs b).ph = .loop → i < nOf sh m) →
      ∀ st : MachineState, st.pc = Host.addrOf (k + (bget bs b).j) → At sh m (bget bs b) i st.data →
      Eventually (step1 Host.exe) (Ret sh m) st := by
    intro N
    refine Nat.strongRecOn N ?_
    intro N ihN K
    refine Nat.strongRecOn K ?_
    intro K ihK b i hN hK hbl h0 hl st hpc hat
    have hv := valid_of (hbnd _ (bget_mem hbl)) h0 hl
    obtain ⟨lv, hrun, hlv⟩ := hbs b hbl
    obtain ⟨hwf, hm⟩ := env_ok hpre hv hat (Host.addrOf (k + DropFields.callRet lv)).toBitVec
    refine walk_cases hp hrun hwf (fun lf hlf => ?_) hpc hm fun lf hlf st' ⟨hm', hcd, hst⟩ => ?_
    · cases hs : lf.stop with
      | call l j =>
        obtain ⟨-, -, ph', v', st0, nz, -, hso⟩ := leafOk_spec (hlv lf hlf)
        simp only [Stop.RetOk, Env.ofMachine_ret]
        rw [(stopOk_call hso hs).2.2.1]
      | _ => simp only [Stop.RetOk]
    · obtain ⟨-, hww, ph', v', st0, nz, hadv, hso⟩ := leafOk_spec (hlv lf hlf)
      obtain ⟨hnz, hz⟩ := adv_spec hv (rd_at hpre hoff hat 8)
        (fun r c p hc => ld_cur hpre hoff hv hat hc (.inl rfl)) hcd hadv
      cases hs : lf.stop with
      | «at» j =>
        obtain ⟨hnz0, hsp, ht⟩ := stopOk_at hso hs
        rw [hs] at hst
        obtain ⟨hst0, hi0, hil, hup, hprog⟩ := hz hnz0
        obtain ⟨b', hb'l, hfwd, hj, hph, hv', hr, -⟩ := tgtOk_spec ht
        have hat' : At sh m (bget bs b') (ix i st0) st'.data :=
          at_cut hpre hoff hv hat hm' hww hsp hr (tr_val h0 hst0) (by rw [hph, hv']; exact hup)
        have h0' : (bget bs b').ph = .pre → ix i st0 = 0 := fun h => hi0 (hph ▸ h)
        have hl' : (bget bs b').ph = .loop → ix i st0 < nOf sh m := fun h => hil (hph ▸ h)
        have hle := lin2_le (valid_of (hbnd _ (bget_mem hb'l)) h0' hl')
        rcases hprog with hlt | ⟨rfl, rfl, rfl⟩
        · rw [← hph, ← hv'] at hlt
          exact ihN (sh.pre.length + 2 + nOf sh m * (sh.evs.length + 1) -
            lin2 sh m (bget bs b').ph (bget bs b').v (ix i st0)) (by omega) _ b' (ix i st0) rfl rfl hb'l h0' hl' st'
            (by rw [hj]; exact hst) hat'
        · have hbb := hfwd (by simp)
          exact ihK (bs.length - b') (by omega) b' i (by rw [hph, hv']; exact hN) rfl hb'l h0' hl' st'
            (by rw [hj]; exact hst) hat'
      | call l j =>
        obtain ⟨hnz1, hl', hj', hpost, hsp, hrdi, ht⟩ := stopOk_call hso hs
        obtain ⟨-, -, -, r, c, p, hcur, hc⟩ := hnz hnz1
        obtain ⟨b', hb'l, -, hj, hph, hv', hr, hcs⟩ := tgtOk_spec ht
        rw [hs, hl', hj'] at hst
        have hdi : lf.S.reg .rdi = some (.load r p 8) := by
          rcases rdiOk_spec hrdi hcur with h1 | ⟨h1, -⟩
          · exact h1
          · exact absurd h1 hpost
        have h0' : (bget bs b').ph = .pre → i = 0 := fun h => h0 (hph ▸ h)
        have hl'' : (bget bs b').ph = .loop → i < nOf sh m := fun h => hl (hph ▸ h)
        have hle := lin2_le (valid_of (hbnd _ (bget_mem hb'l)) h0' hl'')
        refine at_call hfree hpre hoff hv hat hm' hst hww hsp hcur hpost hdi hc hph hv' hr
          (tr_val h0 (fun _ => rfl)) (hcs rfl) fun st2 hpc2 hat2 => ?_
        have hlt : lin2 sh m (bget bs b).ph (bget bs b).v i < lin2 sh m (bget bs b').ph (bget bs b').v i := by
          rw [hph, hv', lin2_succ]; omega
        exact ihN (sh.pre.length + 2 + nOf sh m * (sh.evs.length + 1) -
          lin2 sh m (bget bs b').ph (bget bs b').v i) (by omega) _ b' i rfl rfl hb'l h0' hl'' st2
          (by rw [hj, hj']; exact hpc2) hat2
      | ret a =>
        obtain ⟨hnz0, ha, hsp, hex, hfin⟩ := stopOk_ret hso hs
        obtain ⟨-, -, -, hup, -⟩ := hz hnz0
        rw [hs, ha] at hst
        exact .done _ (ret_exit hpre hoff hv hat hm' hww hsp hst hex
          (by rw [blocks, ← lin_final (i := ix i st0) hfin, hup]))
      | out l =>
        obtain ⟨hnz1, hl', hfin, hsp, hrdi, hex⟩ := stopOk_out hso hs
        obtain ⟨-, -, -, r, c, p, hcur, hc⟩ := hnz hnz1
        rw [hs, hl'] at hst
        have hdi : reg st'.data .rdi = cP (sh := sh) m (bget bs b).ph i p := by
          rcases rdiOk_spec hrdi hcur with h1 | ⟨hpost, s, h1, h2⟩
          · exact (hm'.regs .rdi _ h1).trans (ld_cur hpre hoff hv hat hcur (.inr rfl))
          · have hlp : ((bget bs b).ph == .loop) = false := by rw [hpost]; decide
            refine (hm'.regs .rdi _ h1).trans ?_
            rw [rd_at hpre hoff hat 8 s ptrA (by rw [hlp]; exact h2)]
            obtain ⟨-, -, l', ho⟩ := curV_some (hpost ▸ hcur)
            simp only [vl, Aff.val, ptrA, ptrOf, ho, cP, cB, hpost, reduceCtorEq, ↓reduceIte, wOf, Aff.o_mul,
              Aff.z_mul, Aff.z_add, Aff.add_z]
        exact tail_exit hfree hpre hoff hv hat hm' hww hsp hst hcur hdi hc hex
          (by rw [blocks, ← lin_final (i := i) hfin])
      | stuck _ => exact (stopOk_stuck hso hs).elim
  -- The entry.
  obtain ⟨hwf0, hm0⟩ := entry_env hpre
  have hrd0 : ∀ s a, rd sh ((B0 sh).ph == .loop) (B0 sh).rv 8 s = some a →
      s.eval (Env.ofMachine m (R sh m .pre 0) (fun _ => 0) 0) = vl sh m 0 a :=
    rd_eval (Env.base_eq rfl) (fun h => absurd h (by simp [B0])) (fun p hp => src0_ok m p hp)
      (fun o ho => load_eq (r := 0) rfl hpre.sMap ho) (out_ok hoff) 8
  have hld0 : ∀ r c p, curV sh (B0 sh).ph (B0 sh).v = some (r, c, p) →
      (Sym.load r c 8).eval (Env.ofMachine m (R sh m .pre 0) (fun _ => 0) 0) =
        word m.dmem (cB sh m (B0 sh).ph 0 + BitVec.ofNat 64 c) := by
    intro r c p hc
    obtain ⟨hr, -⟩ := curV_some hc
    have hb := (cur_off hoff hc).1
    simp only [B0, reduceCtorEq, ↓reduceIte] at hr hb
    subst hr
    simp only [cB, B0, reduceCtorEq, ↓reduceIte]
    exact load_eq (r := 0) rfl hpre.sMap hb
  have htr : ∀ st0 : Bool, trOf (B0 sh) st0 = Aff.at0 := fun _ => funext fun a => by simp [trOf, B0]
  refine walk_cases hp hrun0 hwf0 (fun lf hlf => ?_) rfl hm0 fun lf hlf st ⟨hm', hcd, hst⟩ => ?_
  · obtain ⟨-, ph', v', st0, -, hes⟩ := entryOk_spec (he0 lf hlf)
    rcases entryStop_other hes with ⟨j, hs⟩ | ⟨a, hs⟩ <;> simp only [hs, Stop.RetOk]
  · obtain ⟨hreg, ph', v', st0, hadv, hes⟩ := entryOk_spec (he0 lf hlf)
    obtain ⟨-, hz⟩ := adv_spec (B := B0 sh) (i := 0) ⟨Nat.zero_le _, rfl⟩ hrd0 hld0 hcd hadv
    obtain ⟨hst0, -, hil, hup, -⟩ := hz rfl
    obtain rfl : st0 = false := hst0 rfl
    rcases entryStop_other hes with ⟨j, hs⟩ | ⟨a, hs⟩
    · obtain ⟨hww, hsp, hsa, ht⟩ := entryStop_at hes hs
      obtain ⟨b', hb'l, -, hj, hph, hv', hr, -⟩ := tgtOk_spec ht
      rw [hs] at hst
      rw [htr] at hr
      have hat := entry_at hpre hoff hm' hwf0 hreg hww hsp hsa (B' := bget bs b') hr (by rw [hph, hv']; exact hup)
      exact main _ _ b' 0 rfl rfl hb'l (fun _ => rfl) (fun h => hil (hph ▸ h)) st (by rw [hj]; exact hst) hat
    · obtain ⟨hmem, ha, hsp, hpop, hfin⟩ := entryStop_ret hes hs
      rw [hs, ha] at hst
      exact .done _ (entry_ret hpre hm' hwf0 hmem hsp hst hpop (by rw [blocks, ← lin_final (i := 0) hfin]; exact hup))

end
end

end X86.Pilot.DropLoop
