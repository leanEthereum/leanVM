module

public import Elf.X64.Sym.Cfg.At2

/-!
# The bounds checks of a group's block loop, refuted by linear forms

The loop over a group's blocks checks, word by word, that each slice of the four inputs is in
bounds (`ja`/`jb` to a panic). Its counters are linear in the inputs' length `L` and the block `b`,
with `136 (b + 1) ≤ L` and `4 L < 2 ^ 64`. `linS` maps a value of the counters to its linear form
`a L + c b + d` (`Lin`) when each step stays in `[0, 4 L]`, so that the 64-bit arithmetic does not
wrap; `refutes` checks that a leaf's last condition (a panic's) is false for every such `L` and
`b`. `allOf_refute`: a walk's leaves, all refuted but the last.
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- A linear form `a L + c b + d` in the inputs' length `L` and the block `b`. -/
structure Lin where
  a : Int
  c : Int
  d : Int

/-- The form's value. -/
def Lin.val (f : Lin) (L b : Nat) : Int := f.a * L + f.c * b + f.d

/-- Nonnegative wherever `136 (b + 1) ≤ L`: with `L = 136 b + 136 + t`, its coefficients in `t`,
`b` and `1` are. -/
def Lin.nonneg (f : Lin) : Bool := 0 ≤ f.a && 0 ≤ 136 * f.a + f.c && 0 ≤ 136 * f.a + f.d

/-- `g - f`. -/
def Lin.sub (g f : Lin) : Lin := ⟨g.a - f.a, g.c - f.c, g.d - f.d⟩

/-- In `[0, 4 L]` wherever `136 (b + 1) ≤ L`. -/
def Lin.ok (f : Lin) : Bool := f.nonneg && (Lin.sub ⟨4, 0, 0⟩ f).nonneg

/-- The forms of the loop's counters: `len` (ghost 3), the block (50), the inputs' offsets (51 to
53, 58), the bytes left (54 to 57). -/
def vlin : Nat → Option Lin
  | 3 => some ⟨1, 0, 0⟩
  | 50 => some ⟨0, 1, 0⟩
  | 51 => some ⟨1, 136, 0⟩
  | 52 => some ⟨3, 136, 0⟩
  | 53 => some ⟨2, 136, 0⟩
  | 54 => some ⟨4, -136, 0⟩
  | 55 => some ⟨3, -136, 0⟩
  | 56 => some ⟨2, -136, 0⟩
  | 57 => some ⟨1, -136, 0⟩
  | 58 => some ⟨0, 136, 0⟩
  | _ => none

/-- A form, kept when it is in range. -/
def Lin.keep (f : Lin) : Option Lin := if f.ok then some f else none

/-- The form of a 64-bit addition, subtraction or product by a literal, from its operands'. -/
def linBin : BinOp → Width → Sym → Option Lin → Option Lin → Option Lin
  | .add, .W64, _, some f, some g => Lin.keep ⟨f.a + g.a, f.c + g.c, f.d + g.d⟩
  | .sub, .W64, _, some f, some g => Lin.keep (Lin.sub f g)
  | .mul, .W64, .lit n, some f, _ => if n < 2 ^ 64 then Lin.keep ⟨f.a * n, f.c * n, f.d * n⟩ else none
  | _, _, _, _, _ => none

/-- The linear form of a value of the counters, each step in range. -/
def linS : Sym → Option Lin
  | .var j => (vlin j).bind Lin.keep
  | .lit n => Lin.keep ⟨0, 0, n⟩
  | .bin op w x y => linBin op w y (linS x) (linS y)
  | _ => none

/-- `x ≥ y` for every `L` and `b`. -/
def geS (x y : Sym) : Bool :=
  match linS x, linS y with
  | some f, some g => (Lin.sub f g).nonneg
  | _, _ => false

/-- A condition that is false for every `L` and `b`: `x < y` with `x ≥ y`, or `x > y` with
`y ≥ x`. -/
def refCond : SBool × Bool → Bool
  | (.cmp .ult .W64 x y, true) => geS x y
  | (.and (.not (.cmp .ult .W64 x y)) (.not (.cmp .eq .W64 x' y')), true) =>
    x == x' && y == y' && geS y x
  | _ => false

/-- A leaf whose last condition is refuted. -/
def refutes (lf : Leaf) : Bool :=
  match lf.conds with
  | c :: _ => refCond c
  | [] => false

theorem Lin.nonneg_spec {f : Lin} (h : f.nonneg = true) {L b : Nat} (hb : 136 * (b + 1) ≤ L) :
    0 ≤ f.val L b := by
  simp only [Lin.nonneg, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ha, hc⟩, hd⟩ := h
  have h1 : f.a * (136 * (b : Int) + 136) ≤ f.a * L :=
    Int.mul_le_mul_of_nonneg_left (by omega) ha
  have e1 : f.a * (136 * (b : Int) + 136) = 136 * (f.a * b) + 136 * f.a := by
    rw [Int.mul_add, Int.mul_left_comm, Int.mul_comm f.a 136]
  have h2 : 0 ≤ (136 * f.a + f.c) * (b : Int) := Int.mul_nonneg hc (by omega)
  have e2 : (136 * f.a + f.c) * (b : Int) = 136 * (f.a * b) + f.c * b := by
    rw [Int.add_mul, Int.mul_assoc]
  unfold Lin.val
  omega

theorem Lin.ok_spec {f : Lin} (h : f.ok = true) {L b : Nat} (hb : 136 * (b + 1) ≤ L) :
    0 ≤ f.val L b ∧ f.val L b ≤ 4 * L := by
  simp only [Lin.ok, Bool.and_eq_true] at h
  have h1 := Lin.nonneg_spec h.1 hb
  have h2 := Lin.nonneg_spec h.2 hb
  simp only [Lin.val, Lin.sub] at h1 h2 ⊢
  rw [Int.sub_mul, Int.sub_mul, Int.zero_mul] at h2
  omega

theorem Lin.keep_spec {f g : Lin} (h : f.keep = some g) : f.ok = true ∧ g = f := by
  unfold Lin.keep at h
  split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · cases h

section
variable [Kraken.Labels] {env : Env} {L b : Nat}

omit [Kraken.Labels] in
theorem linBin_spec {op : BinOp} {w : Width} {y : Sym} {fx fy : Option Lin} {f : Lin}
    (h : linBin op w y fx fy = some f) {X Y : BitVec 64}
    (hx : ∀ f, fx = some f → (X.toNat : Int) = f.val L b)
    (hy : ∀ f, fy = some f → (Y.toNat : Int) = f.val L b) (hyl : ∀ n, y = .lit n → Y = BitVec.ofNat 64 n)
    (hb : 136 * (b + 1) ≤ L) (h4 : 4 * L < 2 ^ 64) :
    ((op.apply w X Y).toNat : Int) = f.val L b ∧ 0 ≤ f.val L b ∧ f.val L b ≤ 4 * L := by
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
    have hxl := X.isLt
    have hyl := Y.isLt
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub]
    rw [show 2 ^ 64 - Y.toNat + X.toNat = (X.toNat - Y.toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rename_i n f1
    split at h
    · rename_i hn
      obtain ⟨hok, rfl⟩ := Lin.keep_spec h
      have hr := Lin.ok_spec hok hb
      have ex := hx f1 rfl
      refine ⟨?_, hr⟩
      have e : Lin.val ⟨f1.a * n, f1.c * n, f1.d * n⟩ L b = f1.val L b * n := by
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

/-- **A counter's value is its form**, given the counters' and `136 (b + 1) ≤ L`, `4 L < 2 ^ 64`. -/
theorem linS_spec (hv : ∀ j f, vlin j = some f → ((env.vars j).toNat : Int) = f.val L b)
    (hb : 136 * (b + 1) ≤ L) (h4 : 4 * L < 2 ^ 64) :
    ∀ {s : Sym} {f : Lin}, linS s = some f → ((s.eval env).toNat : Int) = f.val L b ∧
      0 ≤ f.val L b ∧ f.val L b ≤ 4 * L
  | .var j, f, h => by
    simp only [linS, Option.bind_eq_some_iff] at h
    obtain ⟨f0, h0, hk⟩ := h
    obtain ⟨hok, rfl⟩ := Lin.keep_spec hk
    exact ⟨hv j _ h0, Lin.ok_spec hok hb⟩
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
    show ((op.apply w (x.eval env) (y.eval env)).toNat : Int) = _ ∧ _
    exact linBin_spec h (fun f hf => (linS_spec hv hb h4 hf).1) (fun f hf => (linS_spec hv hb h4 hf).1)
      (fun n hn => by subst hn; rfl) hb h4
  | .reg _, _, h | .ptr _ _, _, h | .label _, _, h | .load _ _ _, _, h | .loadx _ _ _ _, _, h
  | .retAddr, _, h | .vreg _ _, _, h | .un _ _ _, _, h | .tern _ _ _ _ _, _, h | .ite _ _ _, _, h => by
    simp [linS] at h

theorem geS_spec (hv : ∀ j f, vlin j = some f → ((env.vars j).toNat : Int) = f.val L b)
    (hb : 136 * (b + 1) ≤ L) (h4 : 4 * L < 2 ^ 64) {x y : Sym} (h : geS x y = true) :
    (y.eval env).toNat ≤ (x.eval env).toNat := by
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
theorem refCond_spec (hv : ∀ j f, vlin j = some f → ((env.vars j).toNat : Int) = f.val L b)
    (hb : 136 * (b + 1) ≤ L) (h4 : 4 * L < 2 ^ 64) {c : SBool × Bool} (h : refCond c = true) :
    c.1.eval env ≠ c.2 := by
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
theorem not_condsOk (hv : ∀ j f, vlin j = some f → ((env.vars j).toNat : Int) = f.val L b)
    (hb : 136 * (b + 1) ≤ L) (h4 : 4 * L < 2 ^ 64) {lf : Leaf} (hr : refutes lf = true) :
    ¬CondsOk env lf.conds := by
  unfold refutes at hr
  split at hr
  · rename_i c _ he
    rw [he]
    exact fun hc => refCond_spec hv hb h4 hr hc.1
  · cases hr

end

/-- **A walk's leaves, all refuted but the last**: the walk's claim at the last leaf, its state `S`
and its stop `stop`, is its claim. -/
theorem allOf_refute [Host] {env : Env} {L b : Nat}
    (hv : ∀ j f, vlin j = some f → ((env.vars j).toNat : Int) = f.val L b)
    (hb : 136 * (b + 1) ≤ L) (h4 : 4 * L < 2 ^ 64) {k : Nat} {R : MachineState → Prop}
    {S : SState} {stop : Stop} :
    ∀ {lv : List Leaf}, lv.getLast?.map (fun lf => (lf.S, lf.stop)) = some (S, stop) →
      lv.dropLast.all refutes = true →
      (∀ st', Match env S st'.data → stop.Ok env k st' → Eventually (step1 Host.exe) R st') →
      AllOf (fun lf => ∀ st', lf.Holds env k st' → Eventually (step1 Host.exe) R st') lv
  | [], h, _, _ => by cases h
  | [x], h, _, hl => by
    simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun st' hh => hl st' hh.1 hh.2.2, trivial⟩
  | x :: y :: l, h, hr, hl => by
    simp only [List.dropLast_cons_cons, List.all_cons, Bool.and_eq_true] at hr
    exact ⟨fun st' hh => absurd hh.2.1 (not_condsOk hv hb h4 hr.1),
      allOf_refute hv hb h4 (lv := y :: l) (by rwa [List.getLast?_cons_cons] at h) hr.2 hl⟩

/-- A stop that is not a call. -/
def noCall : Stop → Bool
  | .call _ _ => false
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
