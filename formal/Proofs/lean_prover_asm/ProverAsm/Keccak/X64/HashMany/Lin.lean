module

public import Elf.X64.Sym.Cfg.At2

/-!
# The bounds checks of a group's loops, refuted by linear forms

The loops over a group's blocks and its tail check, word by word, that each slice of the four
inputs is in bounds (`ja`/`jb` to a panic). Their counters are linear in the inputs' length `L` and
one more value `X` (the block loop's `136 b`, the tail's whole blocks' bytes), with `X + m ≤ L` for
a margin `m` and `4 L < 2 ^ 64`. `linS atom` maps a value of the counters to its linear form
`a L + c X + d` (`Lin`), the values `atom` knows the forms of, when each step stays in `[0, 4 L]`,
so that the 64-bit arithmetic does not wrap; `refutes` checks that a leaf's last condition (a
panic's) is false for every such `L` and `X`. `allOf_refute`: a walk's leaves, all refuted but the
last.
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- A linear form `a L + c X + d` in the inputs' length `L` and a value `X`. -/
structure Lin where
  a : Int
  c : Int
  d : Int

/-- The form's value. -/
def Lin.val (f : Lin) (L b : Nat) : Int := f.a * L + f.c * b + f.d

/-- Nonnegative wherever `X + m ≤ L`: with `L = X + m + t`, its coefficients in `t`, `X` and `1`
are. -/
def Lin.nonneg (m : Nat) (f : Lin) : Bool := 0 ≤ f.a && 0 ≤ f.a + f.c && 0 ≤ m * f.a + f.d

/-- `g - f`. -/
def Lin.sub (g f : Lin) : Lin := ⟨g.a - f.a, g.c - f.c, g.d - f.d⟩

/-- In `[0, 4 L]` wherever `X + m ≤ L`. -/
def Lin.ok (m : Nat) (f : Lin) : Bool := f.nonneg m && (Lin.sub ⟨4, 0, 0⟩ f).nonneg m

/-- The block loop's counters (`X = 136 b`): `len` (ghost 3), the inputs' offsets (51 to 53, 58),
the bytes left (54 to 57). -/
def blockAtom : Sym → Option Lin
  | .var 3 => some ⟨1, 0, 0⟩
  | .var 51 => some ⟨1, 1, 0⟩
  | .var 52 => some ⟨3, 1, 0⟩
  | .var 53 => some ⟨2, 1, 0⟩
  | .var 54 => some ⟨4, -1, 0⟩
  | .var 55 => some ⟨3, -1, 0⟩
  | .var 56 => some ⟨2, -1, 0⟩
  | .var 57 => some ⟨1, -1, 0⟩
  | .var 58 => some ⟨0, 1, 0⟩
  | _ => none

section
variable (atom : Sym → Option Lin) (m : Nat)

/-- A form, kept when it is in range. -/
def Lin.keep (f : Lin) : Option Lin := if f.ok m then some f else none

/-- The form of a 64-bit addition, subtraction or product by a literal, from its operands'. -/
def linBin : BinOp → Width → Sym → Option Lin → Option Lin → Option Lin
  | .add, .W64, _, some f, some g => Lin.keep m ⟨f.a + g.a, f.c + g.c, f.d + g.d⟩
  | .sub, .W64, _, some f, some g => Lin.keep m (Lin.sub f g)
  | .mul, .W64, .lit n, some f, _ =>
    if n < 2 ^ 64 then Lin.keep m ⟨f.a * n, f.c * n, f.d * n⟩ else none
  | _, _, _, _, _ => none

/-- The linear form of a value of the counters: `atom`'s, else of its operands', each step in
range. -/
def linS : Sym → Option Lin
  | .lit n => Lin.keep m ⟨0, 0, n⟩
  | .bin op w x y => match atom (.bin op w x y) with
    | some f => Lin.keep m f
    | none => linBin m op w y (linS x) (linS y)
  | s => (atom s).bind (Lin.keep m)

/-- `x ≥ y` for every `L` and `X`. -/
def geS (x y : Sym) : Bool :=
  match linS atom m x, linS atom m y with
  | some f, some g => (Lin.sub f g).nonneg m
  | _, _ => false

/-- A condition that is false for every `L` and `X`: `x < y` with `x ≥ y`, or `x > y` with
`y ≥ x`. -/
def refCond : SBool × Bool → Bool
  | (.cmp .ult .W64 x y, true) => geS atom m x y
  | (.and (.not (.cmp .ult .W64 x y)) (.not (.cmp .eq .W64 x' y')), true) =>
    x == x' && y == y' && geS atom m y x
  | _ => false

/-- A leaf whose last condition is refuted. -/
def refutes (lf : Leaf) : Bool :=
  match lf.conds with
  | c :: _ => refCond atom m c
  | [] => false

end

theorem Lin.nonneg_spec {m : Nat} {f : Lin} (h : f.nonneg m = true) {L X : Nat} (hX : X + m ≤ L) :
    0 ≤ f.val L X := by
  simp only [Lin.nonneg, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ha, hc⟩, hd⟩ := h
  have h1 : f.a * ((X : Int) + m) ≤ f.a * L := Int.mul_le_mul_of_nonneg_left (by omega) ha
  have e1 : f.a * ((X : Int) + m) = f.a * X + m * f.a := by
    rw [Int.mul_add, Int.mul_comm f.a (m : Int)]
  have h2 : 0 ≤ (f.a + f.c) * (X : Int) := Int.mul_nonneg hc (by omega)
  have e2 : (f.a + f.c) * (X : Int) = f.a * X + f.c * X := Int.add_mul _ _ _
  unfold Lin.val
  omega

theorem Lin.ok_spec {m : Nat} {f : Lin} (h : f.ok m = true) {L X : Nat} (hX : X + m ≤ L) :
    0 ≤ f.val L X ∧ f.val L X ≤ 4 * L := by
  simp only [Lin.ok, Bool.and_eq_true] at h
  have h1 := Lin.nonneg_spec h.1 hX
  have h2 := Lin.nonneg_spec h.2 hX
  simp only [Lin.val, Lin.sub] at h1 h2 ⊢
  rw [Int.sub_mul, Int.sub_mul, Int.zero_mul] at h2
  omega

theorem Lin.keep_spec {m : Nat} {f g : Lin} (h : f.keep m = some g) : f.ok m = true ∧ g = f := by
  unfold Lin.keep at h
  split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · cases h

section
variable [Kraken.Labels] {env : Env} {atom : Sym → Option Lin} {m L X : Nat}

omit [Kraken.Labels] in
theorem linBin_spec {op : BinOp} {w : Width} {y : Sym} {fx fy : Option Lin} {f : Lin}
    (h : linBin m op w y fx fy = some f) {U V : BitVec 64}
    (hx : ∀ f, fx = some f → (U.toNat : Int) = f.val L X)
    (hy : ∀ f, fy = some f → (V.toNat : Int) = f.val L X) (hyl : ∀ n, y = .lit n → V = BitVec.ofNat 64 n)
    (hb : X + m ≤ L) (h4 : 4 * L < 2 ^ 64) :
    ((op.apply w U V).toNat : Int) = f.val L X ∧ 0 ≤ f.val L X ∧ f.val L X ≤ 4 * L := by
  unfold linBin at h
  split at h
  · rename_i f1 g1
    obtain ⟨hok, rfl⟩ := Lin.keep_spec h
    have hr := Lin.ok_spec hok hb
    have ex := hx f1 rfl
    have ey := hy g1 rfl
    refine ⟨?_, hr⟩
    simp only [Lin.val] at hr ex ey ⊢
    rw [Int.add_mul, Int.add_mul] at hr ⊢
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rename_i f1 g1
    obtain ⟨hok, rfl⟩ := Lin.keep_spec h
    have hr := Lin.ok_spec hok hb
    have ex := hx f1 rfl
    have ey := hy g1 rfl
    refine ⟨?_, hr⟩
    simp only [Lin.val, Lin.sub] at hr ex ey ⊢
    rw [Int.sub_mul, Int.sub_mul] at hr ⊢
    have hxl := U.isLt
    have hyl := V.isLt
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub]
    rw [show 2 ^ 64 - V.toNat + U.toNat = (U.toNat - V.toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rename_i n f1
    split at h
    · rename_i hn
      obtain ⟨hok, rfl⟩ := Lin.keep_spec h
      have hr := Lin.ok_spec hok hb
      have ex := hx f1 rfl
      refine ⟨?_, hr⟩
      have e : Lin.val ⟨f1.a * n, f1.c * n, f1.d * n⟩ L X = f1.val L X * n := by
        simp only [Lin.val, Int.add_mul, Int.mul_assoc, Int.mul_comm (n : Int)]
      rw [e] at hr ⊢
      rw [← ex] at hr ⊢
      rw [hyl n rfl]
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hn]
      rw [Nat.mod_eq_of_lt (by omega)]
      push_cast
      rfl
    · cases h
  · cases h

/-- The forms `atom` gives hold. -/
abbrev AtomOk (atom : Sym → Option Lin) (env : Env) (L X : Nat) : Prop :=
  ∀ s f, atom s = some f → ((s.eval env).toNat : Int) = f.val L X

/-- **A counter's value is its form**, given `atom`'s and `X + m ≤ L`, `4 L < 2 ^ 64`. -/
theorem linS_spec (hv : AtomOk atom env L X) (hb : X + m ≤ L) (h4 : 4 * L < 2 ^ 64) :
    ∀ {s : Sym} {f : Lin}, linS atom m s = some f → ((s.eval env).toNat : Int) = f.val L X ∧
      0 ≤ f.val L X ∧ f.val L X ≤ 4 * L
  | .lit n, f, h => by
    simp only [linS] at h
    obtain ⟨hok, rfl⟩ := Lin.keep_spec h
    have hr := Lin.ok_spec hok hb
    simp only [Lin.val] at hr ⊢
    refine ⟨?_, hr⟩
    simp only [Sym.eval, BitVec.toNat_ofNat]
    omega
  | .bin op w x y, f, h => by
    simp only [linS] at h
    split at h
    · rename_i f0 h0
      obtain ⟨hok, rfl⟩ := Lin.keep_spec h
      exact ⟨hv _ _ h0, Lin.ok_spec hok hb⟩
    · show ((op.apply w (x.eval env) (y.eval env)).toNat : Int) = _ ∧ _
      exact linBin_spec h (fun f hf => (linS_spec hv hb h4 hf).1)
        (fun f hf => (linS_spec hv hb h4 hf).1) (fun n hn => by subst hn; rfl) hb h4
  | .var _, f, h | .reg _, f, h | .ptr _ _, f, h | .label _, f, h | .load _ _ _, f, h
  | .loadx _ _ _ _, f, h | .retAddr, f, h | .vreg _ _, f, h | .un _ _ _, f, h
  | .tern _ _ _ _ _, f, h | .ite _ _ _, f, h => by
    simp only [linS, Option.bind_eq_some_iff] at h
    obtain ⟨f0, h0, hk⟩ := h
    obtain ⟨hok, rfl⟩ := Lin.keep_spec hk
    exact ⟨hv _ _ h0, Lin.ok_spec hok hb⟩

theorem geS_spec (hv : AtomOk atom env L X) (hb : X + m ≤ L) (h4 : 4 * L < 2 ^ 64) {x y : Sym}
    (h : geS atom m x y = true) : (y.eval env).toNat ≤ (x.eval env).toNat := by
  unfold geS at h
  split at h
  · rename_i f g hf hg
    have ex := (linS_spec hv hb h4 hf).1
    have ey := (linS_spec hv hb h4 hg).1
    have := Lin.nonneg_spec h hb
    simp only [Lin.val, Lin.sub] at this ex ey
    rw [Int.sub_mul, Int.sub_mul] at this
    omega
  · cases h

/-- **A refuted condition is false.** -/
theorem refCond_spec (hv : AtomOk atom env L X) (hb : X + m ≤ L) (h4 : 4 * L < 2 ^ 64)
    {c : SBool × Bool} (h : refCond atom m c = true) : c.1.eval env ≠ c.2 := by
  unfold refCond at h
  split at h
  · rename_i x y
    have := geS_spec hv hb h4 h
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, ne_eq, decide_eq_true_eq]
    omega
  · rename_i x y x' y'
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    have := geS_spec hv hb h4 h
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, ne_eq, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, beq_eq_false_iff_ne]
    intro ⟨h1, h2⟩
    exact h2 (BitVec.eq_of_toNat_eq (by omega))
  · cases h

/-- A refuted leaf's conditions do not hold. -/
theorem not_condsOk (hv : AtomOk atom env L X) (hb : X + m ≤ L) (h4 : 4 * L < 2 ^ 64) {lf : Leaf}
    (hr : refutes atom m lf = true) : ¬CondsOk env lf.conds := by
  unfold refutes at hr
  split at hr
  · rename_i c _ he
    rw [he]
    exact fun hc => refCond_spec hv hb h4 hr hc.1
  · cases hr

end

/-- **A walk's leaves, all refuted but the last**: the walk's claim at the last leaf, its state `S`
and its stop `stop`, is its claim. -/
theorem allOf_refute [Host] {env : Env} {atom : Sym → Option Lin} {m L X : Nat}
    (hv : AtomOk atom env L X) (hb : X + m ≤ L) (h4 : 4 * L < 2 ^ 64) {k : Nat}
    {tr : MachineState → (MachineState → Prop) → Prop} {R : MachineState → Prop} {S : SState}
    {stop : Stop} :
    ∀ {lv : List Leaf}, lv.getLast?.map (fun lf => (lf.S, lf.stop)) = some (S, stop) →
      lv.dropLast.all (refutes atom m) = true →
      (∀ st', Match env S st'.data → stop.Ok env k st' → Eventually tr R st') →
      AllOf (fun lf => ∀ st', lf.Holds env k st' → Eventually tr R st') lv
  | [], h, _, _ => by cases h
  | [x], h, _, hl => by
    simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun st' hh => hl st' hh.1 hh.2.2, trivial⟩
  | x :: y :: l, h, hr, hl => by
    simp only [List.dropLast_cons_cons, List.all_cons, Bool.and_eq_true] at hr
    exact ⟨fun st' hh => absurd hh.2.1 (not_condsOk hv hb h4 hr.1),
      allOf_refute hv hb h4 (lv := y :: l) (by rwa [List.getLast?_cons_cons] at h) hr.2 hl⟩

/-- A refuted leaf's claim holds. -/
theorem refuted_leaf [Host] {env : Env} {atom : Sym → Option Lin} {m L X : Nat}
    (hv : AtomOk atom env L X) (hb : X + m ≤ L) (h4 : 4 * L < 2 ^ 64) {k : Nat}
    {tr : MachineState → (MachineState → Prop) → Prop} {R : MachineState → Prop}
    {lf : Leaf} (hr : refutes atom m lf = true) :
    ∀ st', lf.Holds env k st' → Eventually tr R st' :=
  fun _ hh => absurd hh.2.1 (not_condsOk hv hb h4 hr)

/-- A stop that is not a call. -/
def noCall : Stop → Bool
  | .call _ _ => false
  | .callAt _ _ => false
  | _ => true

/-- **No leaf a call**: the walk's return addresses hold. -/
theorem allOf_retOk [Host] {env : Env} {k : Nat} :
    ∀ {lv : List Leaf}, lv.all (fun lf => noCall lf.stop) = true →
      AllOf (fun lf => lf.stop.RetOk env k) lv
  | [], _ => trivial
  | x :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    refine ⟨?_, allOf_retOk h.2⟩
    have h1 := h.1
    cases hs : x.stop <;> simp_all [noCall, Stop.RetOk]

end

end ProverAsm.Keccak.X64.HashMany
