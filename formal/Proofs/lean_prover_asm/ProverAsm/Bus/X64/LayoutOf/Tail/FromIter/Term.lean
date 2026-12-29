module

public import ProverAsm.Bus.X64.LayoutOf.Tail.FromIter.Next
public import ProverAsm.Bus.X64.LayoutOf.Fn.OffWords
import ProverAsm.Bus.X64.LayoutOf.Tail.FromIter.Words
import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.Tail.FromIter.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafCoordFromIter

/-!
# An entry as a coordinate

The code is there twice, so each lemma has the cuts as parameters and one check.

- `ent_step`: the test of the entry's coefficient;
- `parse`: a coefficient that is not zero gives the words 65 to 68 of the coordinate `coordTerm t`. The code's panics
  need a coefficient outside `K` or a monomial of degree above two (`TermOk`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.FromIter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Body (Blk off_off)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.DyingNext (gOf_some gOf_cut sb_not add_eq mul_eq sub_toNat)
open ProverAsm.Model.Layout (coordTerm)
open LeanVM.Parameters (K)
open ProverX64V3Clmul.Bus.LeafCoordFromIter

@[expose] public section

/-- A term that `coord` takes: a coefficient that is not zero is in `K`, its monomial has a degree of at most two. -/
def TermOk (t : Ent) : Prop := t.2 ≠ 0 → t.2.c1 = 0 ∧ t.2.c2 = 0 ∧ t.1.length ≤ 2

/-- **The entry at a cut, with its coefficient loaded.** -/
def En (D : DataMem) (T : List Blk) (t : Ent) (g : Nat → BitVec 64) : Prop :=
  ∃ i, i < 11 ∧ InT T (g 52) 544 ∧ EntAt D T (g 52) i t ∧ (g 55).toNat = 3 * i ∧ (g 56).toNat = t.2.c0.lane.toNat ∧
    (g 57).toNat = t.2.c1.lane.toNat ∧ (g 58).toNat = t.2.c2.lane.toNat

/-- Three times an index, and the places of an entry's words. -/
abbrev m3 : Sym := .bin .add .W64 (.var 53) (.bin .mul .W64 (.var 53) (.lit 2))
abbrev at3 : Sym := .bin .add .W64 (.var 52) (.bin .mul .W64 m3 (.lit 8))
abbrev at1 : Sym := .bin .add .W64 (.var 52) (.bin .mul .W64 (.var 55) (.lit 8))

/-- The coefficient's words together. -/
abbrev or3 : Sym := .bin .or .W64 (.bin .or .W64 (.load 4 8 8) ldS) (.load 4 16 8)

def σN : List (Nat × Sym) := [(55, m3), (56, ldS), (57, .load 4 8 8), (58, .load 4 16 8), (40, dec 40)]
def σL (q : Reg64) : List (Nat × Sym) := [(41, .bin .merge .W8 (.reg q) (.lit 1)), (40, dec 40)]

/-- The check of `ent_step`: from `A` to `N`, or to `L` for a zero. -/
def entCk (A N L : Cut2) (q : Reg64) : Bool :=
  match run code (jumpTable code) cuts (pk A at3 272 24).i (pk A at3 272 24).S with
  | some [⟨[(c0, true)], S0, .at i0⟩, ⟨[(c1, false)], S1, .at i1⟩] =>
    decide (c0 = .not (tz or3) ∧ c1 = c0 ∧ i0 = N.i ∧ i1 = L.i ∧ A.rs.length = 4 ∧ N.rs.length = 4 ∧ L.rs.length = 4) &&
      pkCk 272 A at3 272 24 && rdOk 272 A N at3 272 24 σN S0 && rdOk 272 A L at3 272 24 (σL q) S1
  | _ => false

/-- The degree's word. -/
abbrev ldG : Sym := .load 4 8 8
/-- The rest of the coefficient. -/
abbrev or2 : SBool := .not (tz (.bin .or .W64 (.var 58) (.var 57)))
abbrev g0 : SBool := .cmp .eq .W64 (.bin .and .W64 ldG ldG) (.lit 0)
abbrev g1 : SBool := .not (.cmp .eq .W64 ldG (.lit 1))
abbrev g2 : SBool := .not (.cmp .eq .W64 ldG (.lit 2))
abbrev one1 : SBool := .not (.cmp .eq .W64 (.var 56) (.lit 1))

/-- The words of a constant, of a column, of a scaled column and of a product. -/
def σ0 : List (Nat × Sym) := [(65, ldG), (66, .var 56), (67, .load 0 40 8), (68, .load 0 48 8)]
def σ1 : List (Nat × Sym) := [(65, .lit 1), (66, ldS), (67, .load 0 40 8), (68, .load 0 48 8)]
def σ2 : List (Nat × Sym) := [(65, .lit 2), (66, ldS), (67, .var 56), (68, .load 0 48 8)]
def σ3 : List (Nat × Sym) := [(65, .lit 3), (66, ldS), (67, ldG), (68, .var 56)]

/-- The check of the entry's degree at `M`: `O1`, `O2` and `N` for degree one, two and zero. -/
def degCk (M O1 O2 N : Cut2) : Bool :=
  match run code (jumpTable code) cuts (pk M at1 16 16).i (pk M at1 16 16).S with
  | some [⟨[(a0, true)], _, .call _ r0⟩, ⟨[(b1, true), (b0, false)], S1, .at i1⟩,
      ⟨[(c3, true), (c2, true), (c1, false), (c0, false)], _, .call _ r1⟩,
      ⟨[(d3, false), (d2, true), (d1, false), (d0, false)], S2, .at i2⟩,
      ⟨[(e2, false), (e1, false), (e0, false)], S3, .at i3⟩] =>
    decide (a0 = or2 ∧ (b1 = g0 ∧ b0 = or2) ∧ (c3 = g2 ∧ c2 = g1 ∧ c1 = g0 ∧ c0 = or2) ∧
      (d3 = g2 ∧ d2 = g1 ∧ d1 = g0 ∧ d0 = or2) ∧ e2 = g1 ∧ e1 = g0 ∧ e0 = or2) &&
    decide (r0 = M.ret ∧ r1 = M.ret ∧ i1 = N.i ∧ i2 = O2.i ∧ i3 = O1.i ∧ M.rs.length = 4 ∧ N.rs.length = 4 ∧
      O1.rs.length = 4 ∧ O2.rs.length = 4) &&
      pkCk 272 M at1 16 16 && rdOk 272 M N at1 16 16 σ0 S1 && rdOk 272 M O2 at1 16 16 [(59, ldS)] S2 &&
      rdOk 272 M O1 at1 16 16 [(59, ldS)] S3
  | _ => false

/-- The check of the monomial of degree one. -/
def monCk (O N : Cut2) : Bool :=
  match run code (jumpTable code) cuts (pk O (.var 59) 0 8).i (pk O (.var 59) 0 8).S with
  | some [⟨[(c0, true)], S0, .at i0⟩, ⟨[(c1, false)], S1, .at i1⟩] =>
    decide (c0 = one1 ∧ c1 = one1 ∧ i0 = N.i ∧ i1 = N.i ∧ O.rs.length = 4 ∧ N.rs.length = 4) &&
      pkCk 272 O (.var 59) 0 8 && rdOk 272 O N (.var 59) 0 8 σ2 S0 && rdOk 272 O N (.var 59) 0 8 σ1 S1
  | _ => false

/-- The check of the monomial of degree two. -/
def prdCk (O N : Cut2) : Bool :=
  match run code (jumpTable code) cuts (pk O (.var 59) 0 16).i (pk O (.var 59) 0 16).S with
  | some [⟨[], S0, .at i0⟩] => decide (i0 = N.i ∧ O.rs.length = 4 ∧ N.rs.length = 4) &&
      pkCk 272 O (.var 59) 0 16 && rdOk 272 O N (.var 59) 0 16 σ3 S0
  | _ => false

/-- The check of `parse`. -/
def parCk (M O1 O2 N : Cut2) : Bool := degCk M O1 O2 N && monCk O1 N && prdCk O2 N

/-- The words of a coordinate. -/
def Cw (t : Ent) (g : Nat → BitVec 64) : Prop := ∀ d, WOk (coordTerm t) (g 65) (g 66) (g 67) (g 68) [] d

theorem kE1 : entCk c147 c272 ed .rdi = true := by decide +kernel
theorem kE2 : entCk c338 c414 c349 .rsi = true := by decide +kernel
theorem kP1 : parCk c272 c282 c291 c311 = true := by decide +kernel
theorem kP2 : parCk c414 c424 c433 c453 = true := by decide +kernel

end

public section

theorem at3_eq [Host] {env : Env} {a : BitVec 64} {i : Nat} (h1 : env.vars 52 = a) (h2 : (env.vars 53).toNat = i)
    (hi : i < 11) : at3.eval env = off a (24 * i) ∧ (m3.eval env).toNat = 3 * i := by
  have h3 : env.vars 53 = BitVec.ofNat 64 i := by rw [← h2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e : m3.eval env = BitVec.ofNat 64 (3 * i) := by
    show BinOp.apply .add .W64 (env.vars 53) (BinOp.apply .mul .W64 (env.vars 53) (BitVec.ofNat 64 2)) = _
    rw [add_eq, mul_eq, h3, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, show i + i * 2 = 3 * i by omega]
  refine ⟨?_, by rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]⟩
  show BinOp.apply .add .W64 (env.vars 52) (BinOp.apply .mul .W64 (m3.eval env) (BitVec.ofNat 64 8)) = _
  rw [add_eq, mul_eq, e, h1, ← BitVec.ofNat_mul, show 3 * i * 8 = 24 * i by omega]

theorem at1_eq [Host] {env : Env} {i : Nat} (h2 : (env.vars 55).toNat = 3 * i) :
    at1.eval env = off (env.vars 52) (24 * i) := by
  have h3 : env.vars 55 = BitVec.ofNat 64 (3 * i) := by rw [← h2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  show BinOp.apply .add .W64 (env.vars 52) (BinOp.apply .mul .W64 (env.vars 55) (BitVec.ofNat 64 8)) = _
  rw [add_eq, mul_eq, h3, ← BitVec.ofNat_mul, show 3 * i * 8 = 24 * i by omega]

theorem or_zero [Host] {env : Env} {x y : Sym} {b : Bool} (h : (SBool.not (tz (.bin .or .W64 x y))).eval env = b) :
    ((x.eval env).toNat = 0 ∧ (y.eval env).toNat = 0) ↔ b = false := by
  rw [sb_not] at h
  have h1 := tz_eval (v := .bin .or .W64 x y) (b := !b) (by rw [← h, Bool.not_not])
  have h2 : (Sym.bin .or .W64 x y).eval env = x.eval env ||| y.eval env := by
    simp [Sym.eval, BinOp.apply, low, ext]
  rw [h2, BitVec.toNat_or, Nat.or_eq_zero_iff] at h1
  rw [h1]
  cases b <;> simp

theorem lane_inj {x y : K} (h : x.lane.toNat = y.lane.toNat) : x = y := by
  obtain ⟨a⟩ := x
  obtain ⟨b⟩ := y
  have h : a = b := UInt64.toNat_inj.mp h
  rw [h]

theorem lane_zero {x : K} : x.lane.toNat = 0 ↔ x = 0 :=
  ⟨lane_inj (y := 0), fun h ↦ by rw [h]; rfl⟩

theorem lane_one {x : K} : x.lane.toNat = 1 ↔ x = 1 :=
  ⟨lane_inj (y := 1), fun h ↦ by rw [h]; rfl⟩

theorem e_zero {x : LeanVM.Parameters.E} :
    (x.c0.lane.toNat = 0 ∧ x.c1.lane.toNat = 0 ∧ x.c2.lane.toNat = 0) ↔ x = 0 := by
  rw [lane_zero, lane_zero, lane_zero]
  exact ⟨fun ⟨h0, h1, h2⟩ ↦ by cases x; cases h0; cases h1; cases h2; rfl, fun h ↦ by rw [h]; exact ⟨rfl, rfl, rfl⟩⟩

variable [Host] {z : Pm} {k : Nat} {T : List Blk} {D : DataMem} {bl : List Blk} {Q : DataMem → Prop}
  {A N L M O1 O2 : Cut2} {q : Reg64} {js : List Nat}
  {R : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState} {rem : List Ent} {t : Ent}

/-- **The test of the coefficient.** -/
theorem ent_step (r : Rd z k T D bl Q) (hck : entCk A N L q = true) (hR : Dep js R) (h1 : noG σN js = true)
    (h2 : noG (σL q) js = true) (hA : AtF z k A (fun _ ↦ bl) (fun g d ↦ ((R g ∧ (g 40).toNat = rem.length) ∧
      Nx D T rem g) ∧ Q d) g st) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ t rem', rem = t :: rem' ∧
      ((t.2 = 0 ∧ ∃ g', AtF z k L (fun _ ↦ bl) (fun g d ↦ (R g ∧ (g 40).toNat = rem'.length ∧ Flg g ∧
        Cl D T (g 50) 0 (g 51).toNat rem') ∧ Q d) g' st2) ∨
      (t.2 ≠ 0 ∧ ∃ g', AtF z k N (fun _ ↦ bl) (fun g d ↦ ((R g ∧ (g 40).toNat = rem'.length ∧
        Cl D T (g 50) 0 (g 51).toNat rem') ∧ En D T t g) ∧ Q d) g' st2))) st := by
  unfold entCk at hck
  split at hck
  swap
  · cases hck
  rename_i c0 S0 i0 c1 S1 i1 hw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hck
  obtain ⟨⟨⟨⟨rfl, rfl, rfl, rfl, hl, hlN, hlL⟩, k1⟩, k2⟩, k3⟩ := hck
  obtain ⟨⟨⟨hRg, h40⟩, t, rem', rfl, ⟨hi, hin, he⟩, hc⟩, hQ⟩ := AtO.fact hA
  obtain ⟨p, e1, e2, e3, e4, e5, e6, e7⟩ := he
  obtain ⟨a1, a2⟩ := at3_eq (env := A.envAt k g st.data) (a := g 52) rfl rfl hi
  obtain ⟨g', hA', h60, hne, hU, -⟩ := r.open hA k1 (a := off (g 52) (24 * (g 53).toNat + 272))
    ((congrArg (off · 272) a1).trans (off_off _ _ _)) (by decide) (hin.part (by omega) (by decide))
  have v0 := hU 0 _ (by decide) (by rw [off_off]; exact e5)
  have v8 := hU 8 _ (by decide) (by rw [off_off]; exact e6)
  have v16 := hU 16 _ (by decide) (by rw [off_off]; exact e7)
  have h40' : ((dec 40).eval ((pk A at3 272 24).envAt k g' st.data)).toNat = rem'.length := by
    have : (g' 40).toNat = rem'.length + 1 := (congrArg BitVec.toNat (hne 40 (by decide))).trans h40
    refine (sub_toNat (x := g' 40) (y := BitVec.ofNat 64 1) ?_).trans ?_ <;> rw [this, BitVec.toNat_ofNat] <;> omega
  have hz : ∀ {b}, (SBool.not (tz or3)).eval ((pk A at3 272 24).envAt k g' st.data) = b → (t.2 = 0 ↔ b = false) :=
    fun hb ↦ by
      have h3 := or_zero hb
      have h4 := or_zero (env := (pk A at3 272 24).envAt k g' st.data) (x := .load 4 8 8) (y := ldS) rfl
      rw [← h3, v16, ← e_zero, ← v0, ← v8, ← v16]
      have h5 : ((Sym.bin .or .W64 (.load 4 8 8) ldS).eval ((pk A at3 272 24).envAt k g' st.data)).toNat = 0 ↔
          ((Sym.load 4 8 8).eval ((pk A at3 272 24).envAt k g' st.data)).toNat = 0 ∧
            (ldS.eval ((pk A at3 272 24).envAt k g' st.data)).toNat = 0 := by
        have h2 : (Sym.bin .or .W64 (.load 4 8 8) ldS).eval ((pk A at3 272 24).envAt k g' st.data) =
            (Sym.load 4 8 8).eval ((pk A at3 272 24).envAt k g' st.data) |||
              ldS.eval ((pk A at3 272 24).envAt k g' st.data) := by
          simp [Sym.eval, BinOp.apply, low, ext]
        rw [h2, BitVec.toNat_or, Nat.or_eq_zero_iff]
      rw [h5]
      exact ⟨fun ⟨a, b, c⟩ ↦ ⟨⟨b, a⟩, c⟩, fun ⟨⟨b, a⟩, c⟩ ↦ ⟨a, b, c⟩⟩
  refine At2.walk r.hp hA' (cuts := cuts) (jt := jumpTable code) hw ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have hn : t.2 ≠ 0 := fun h ↦ Bool.noConfusion ((hz hcd.1).mp h)
    refine .done _ ⟨t, rem', rfl, .inr ⟨hn, _, r.leaf (B := N) (G' := fun g ↦ (R g ∧ (g 40).toNat = rem'.length ∧
      Cl D T (g 50) 0 (g 51).toNat rem') ∧ En D T t g) hl hQ hA' h60 hm hpc k2 hlN ?_⟩⟩
    refine ⟨⟨hR.go hRg hne h1, ?_, ?_⟩, ?_⟩
    · rw [gOf_some (j := 40) (v := dec 40) rfl]
      exact h40'
    · rw [gOf_cut (j := 50) rfl, gOf_cut (j := 51) rfl, hne 50 (by decide), hne 51 (by decide)]
      exact hc
    · unfold En
      refine ⟨(g 53).toNat, hi, ?_⟩
      rw [gOf_cut (j := 52) rfl, hne 52 (by decide), gOf_some (j := 55) (v := m3) rfl,
        gOf_some (j := 56) (v := ldS) rfl, gOf_some (j := 57) (v := .load 4 8 8) rfl,
        gOf_some (j := 58) (v := .load 4 16 8) rfl]
      refine ⟨hin, ⟨p, e1, e2, e3, e4, e5, e6, e7⟩, ?_, v0, v8, v16⟩
      exact (at3_eq (env := (pk A at3 272 24).envAt k g' st.data) (a := g' 52) rfl
        (congrArg BitVec.toNat (hne 53 (by decide))) hi).2
  · refine .done _ ⟨t, rem', rfl, .inl ⟨(hz hcd.1).mpr rfl, _, r.leaf (B := L) (G' := fun g ↦ R g ∧
      (g 40).toNat = rem'.length ∧ Flg g ∧ Cl D T (g 50) 0 (g 51).toNat rem') hl hQ hA' h60 hm hpc k3 hlL ?_⟩⟩
    refine ⟨hR.go hRg hne h2, ?_, ?_, ?_⟩
    · rw [gOf_some (j := 40) (v := dec 40) rfl]
      exact h40'
    · unfold Flg
      rw [gOf_some (j := 41) (v := .bin .merge .W8 (.reg q) (.lit 1)) rfl]
      exact flag_one _
    · rw [gOf_cut (j := 50) rfl, gOf_cut (j := 51) rfl, hne 50 (by decide), hne 51 (by decide)]
      exact hc

/-- **The coordinate of an entry.** -/
theorem parse (r : Rd z k T D bl Q) (hck : parCk M O1 O2 N = true) (ht0 : t.2 ≠ 0) (htk : TermOk t) (hR : Dep js R)
    (h1 : ∀ σ ∈ [σ0, σ1, σ2, σ3], noG σ js = true) (h2 : noG [(59, ldS)] js = true)
    (hA : AtF z k M (fun _ ↦ bl) (fun g d ↦ (R g ∧ En D T t g) ∧ Q d) g st) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', AtF z k N (fun _ ↦ bl) (fun g d ↦ (R g ∧ Cw t g) ∧ Q d) g' st2)
      st := by
  simp only [parCk, Bool.and_eq_true] at hck
  obtain ⟨⟨hd, hm1⟩, hm2⟩ := hck
  unfold degCk at hd
  split at hd
  swap
  · cases hd
  rename_i hw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨⟨⟨⟨⟨⟨e1, e2, e3, e4, e5, e6, e7⟩, rfl, rfl, rfl, rfl, rfl, hl, hlN, hl1, hl2⟩, k1⟩, k2⟩, k3⟩, k4⟩ := hd
  obtain ⟨⟨hRg, hen⟩, hQ⟩ := AtO.fact hA
  unfold En at hen
  obtain ⟨i, hi, hin, ⟨p, e8, e9, ek, ep, -, -, -⟩, h55, h56, h57, h58⟩ := hen
  obtain ⟨z1, z2, hdg⟩ := htk ht0
  have h57' : (g 57).toNat = 0 := h57.trans (lane_zero.mpr z1)
  have h58' : (g 58).toNat = 0 := h58.trans (lane_zero.mpr z2)
  obtain ⟨g', hA', h60, hne, hU, -⟩ := r.open hA k1 (a := off (g 52) (24 * i + 16))
    ((congrArg (off · 16) (at1_eq (env := M.envAt k g st.data) h55)).trans (off_off _ _ _)) (by decide)
    (hin.part (by omega) (by decide))
  have v0 := BitVec.eq_of_toNat_eq
    (hU 0 _ (by decide) (by rw [show off (off (g 52) (24 * i + 16)) 0 = _ from BitVec.add_zero _]; exact e8))
  have v8 := hU 8 _ (by decide) (by rw [off_off]; exact e9)
  have h56' : (g' 56).toNat = t.2.c0.lane.toNat := (congrArg BitVec.toNat (hne 56 (by decide))).trans h56
  have x2 : ∀ {b}, or2.eval ((pk M at1 16 16).envAt k g' st.data) = b → b = false := fun hb ↦
    (or_zero hb).mp ⟨(congrArg BitVec.toNat (hne 58 (by decide))).trans h58',
      (congrArg BitVec.toNat (hne 57 (by decide))).trans h57'⟩
  have y0 : ∀ {b}, g0.eval ((pk M at1 16 16).envAt k g' st.data) = b → (t.1.length = 0 ↔ b = true) :=
    fun hb ↦ null_nat hb v8
  have ye : ∀ {n : Nat} {b}, n < 2 ^ 64 → (SBool.not (.cmp .eq .W64 ldG (.lit n))).eval
      ((pk M at1 16 16).envAt k g' st.data) = b → (t.1.length = n ↔ b = false) := fun {n b} hn hb ↦ by
    rw [sb_not, DropForms.c_eq, v8, show (Sym.lit n).eval ((pk M at1 16 16).envAt k g' st.data) = BitVec.ofNat 64 n
      from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at hb
    subst hb
    simp
  have fin : ∀ {n : Nat} {O : Cut2} {st1 : MachineState}, 0 < t.1.length → n = 8 * t.1.length →
      AtF z k O (fun _ ↦ bl) (fun g d ↦ (R g ∧ (g 56).toNat = t.2.c0.lane.toNat ∧ g 59 = p) ∧ Q d)
        (gOf [(59, ldS)] ((pk M at1 16 16).envAt k g' st.data)) st1 → pkCk 272 O (.var 59) 0 n = true →
      ∃ g2, AtF z k (pk O (.var 59) 0 n) (fun _ ↦ bl) (fun _ d ↦ Was bl p n st1.data.dmem d) g2 st1 ∧ g2 60 = p ∧
        Q st1.data.dmem ∧ (∀ σ (C : Cut2) d, noG σ js = true → R (gOf σ (C.envAt k g2 d))) ∧
        (g2 56).toNat = t.2.c0.lane.toNat ∧ ∀ j (h : j < t.1.length),
          ((Sym.load 4 (8 * j) 8).eval ((pk O (.var 59) 0 n).envAt k g2 st1.data)).toNat = t.1[j] := by
    intro n O st1 hl0 hn hB hk
    obtain ⟨⟨hRb, hb56, hb59⟩, hQb⟩ := AtO.fact hB
    obtain ⟨g2, hB', hb60, hne2, hU2, -⟩ := r.open hB hk (a := p) ((BitVec.add_zero _).trans hb59) (by omega)
      (by rw [hn]; exact ep hl0)
    exact ⟨g2, hB', hb60, hQb, fun σ C d hσ ↦ hR.go hRb hne2 hσ, by rw [hne2 56 (by decide)]; exact hb56,
      fun j h ↦ hU2 (8 * j) _ (by omega) (ek j h)⟩
  have go : ∀ {O : Cut2} {S : SState} {st1 : MachineState},
      Match ((pk M at1 16 16).envAt k g' st.data) S st1.data → st1.pc = Host.addrOf (k + O.i) → O.rs.length = 4 →
      rdOk 272 M O at1 16 16 [(59, ldS)] S = true →
      AtF z k O (fun _ ↦ bl) (fun g d ↦ (R g ∧ (g 56).toNat = t.2.c0.lane.toNat ∧ g 59 = p) ∧ Q d)
        (gOf [(59, ldS)] ((pk M at1 16 16).envAt k g' st.data)) st1 := fun {O} _ _ hm hpc hO hk ↦
    r.leaf (B := O) (G' := fun g ↦ R g ∧ (g 56).toNat = t.2.c0.lane.toNat ∧ g 59 = p) hl hQ hA' h60 hm hpc hk hO
      ⟨hR.go hRg hne h2, (congrArg BitVec.toNat (gOf_cut rfl)).trans h56', (gOf_some (v := ldS) rfl).trans v0⟩
  subst e1
  obtain ⟨rfl, rfl⟩ := e2
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e3
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e4
  subst e5 e6 e7
  refine At2.walk r.hp hA' (cuts := cuts) (jt := jumpTable code) hw ⟨rfl, trivial, rfl, trivial, trivial, trivial⟩
    ⟨fun st1 ⟨_, hcd, _⟩ ↦ Bool.noConfusion (x2 hcd.1), fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, fun st1 ⟨_, hcd, _⟩ ↦ ?_,
      fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have hn : t.1 = [] := List.length_eq_zero_iff.mp ((y0 hcd.1).mpr rfl)
    refine .done _ ⟨_, r.leaf (B := N) (G' := fun g ↦ R g ∧ Cw t g) hl hQ hA' h60 hm hpc k2 hlN
      ⟨hR.go hRg hne (h1 σ0 (by simp)), fun d ↦ ?_⟩⟩
    unfold coordTerm
    rw [hn] at v8 ⊢
    exact ⟨(congrArg BitVec.toNat (gOf_some (v := ldG) rfl)).trans v8,
      (congrArg BitVec.toNat (gOf_some (v := .var 56) rfl)).trans h56', rfl⟩
  · have a2 := (ye (by decide) hcd.1).not.mpr (by decide)
    have a1 := (ye (by decide) hcd.2.1).not.mpr (by decide)
    have a0 := (y0 hcd.2.2.1).not.mpr (by decide)
    omega
  · have hn : t.1.length = 2 := (ye (by decide) hcd.1).mpr rfl
    have hB := go hm hpc hl2 k3
    unfold prdCk at hm2
    split at hm2
    swap
    · cases hm2
    rename_i S0 i0 hw2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm2
    obtain ⟨⟨⟨rfl, -, -⟩, j1⟩, j2⟩ := hm2
    obtain ⟨g2, hB', hb60, hQb, hRb, hb56, hld⟩ := fin (by omega) (by omega) hB j1
    refine At2.walk r.hp hB' (cuts := cuts) (jt := jumpTable code) hw2 ⟨trivial, trivial⟩
      ⟨fun st2 ⟨hm, _, hpc⟩ ↦ .done _ ⟨_, r.leaf (B := N) (G' := fun g ↦ R g ∧ Cw t g) hl2 hQb hB' hb60 hm hpc j2 hlN
        ⟨hRb σ3 _ _ (h1 σ3 (by simp)), fun d ↦ ?_⟩⟩, trivial⟩
    obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hn
    have l0 : (ldS.eval ((pk O2 (.var 59) 0 16).envAt k g2 st1.data)).toNat = a :=
      (hld 0 (by omega)).trans (by simp only [hab, List.getElem_cons_zero])
    have l1 : (ldG.eval ((pk O2 (.var 59) 0 16).envAt k g2 st1.data)).toNat = b :=
      (hld 1 (by omega)).trans (by simp only [hab, List.getElem_cons_succ, List.getElem_cons_zero])
    have hc : coordTerm t = .prod a b t.2.c0 := by simp only [coordTerm, hab]
    rw [hc]
    exact ⟨(congrArg BitVec.toNat (gOf_some (v := .lit 3) rfl)).trans (BitVec.toNat_ofNat 3 64),
      (congrArg BitVec.toNat (gOf_some (v := ldS) rfl)).trans l0,
      (congrArg BitVec.toNat (gOf_some (v := ldG) rfl)).trans l1,
      (congrArg BitVec.toNat (gOf_some (v := .var 56) rfl)).trans hb56, rfl⟩
  · have hn : t.1.length = 1 := (ye (by decide) hcd.1).mpr rfl
    have hB := go hm hpc hl1 k4
    unfold monCk at hm1
    split at hm1
    swap
    · cases hm1
    rename_i c0 S0 i0 c1 S1 i1 hw2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm1
    obtain ⟨⟨⟨⟨rfl, rfl, rfl, rfl, -, -⟩, j1⟩, j2⟩, j3⟩ := hm1
    obtain ⟨g2, hB', hb60, hQb, hRb, hb56, hld⟩ := fin (by omega) (by omega) hB j1
    obtain ⟨a, hab⟩ := List.length_eq_one_iff.mp hn
    have l0 : (ldS.eval ((pk O1 (.var 59) 0 8).envAt k g2 st1.data)).toNat = a :=
      (hld 0 (by omega)).trans (by simp only [hab, List.getElem_cons_zero])
    have h1b : ∀ {b}, one1.eval ((pk O1 (.var 59) 0 8).envAt k g2 st1.data) = b → (t.2.c0 = 1 ↔ b = false) :=
      fun hb ↦ by
        rw [sb_not, DyingNext.c_one] at hb
        have hb : (!decide ((g2 56).toNat = 1)) = _ := hb
        rw [← lane_one, ← hb56, ← hb]
        simp
    refine At2.walk r.hp hB' (cuts := cuts) (jt := jumpTable code) hw2 ⟨trivial, trivial, trivial⟩
      ⟨fun st2 ⟨hm, hcd, hpc⟩ ↦ .done _ ⟨_, r.leaf (B := N) (G' := fun g ↦ R g ∧ Cw t g) hl1 hQb hB' hb60 hm
        hpc j2 hlN ⟨hRb σ2 _ _ (h1 σ2 (by simp)), fun d ↦ ?_⟩⟩, fun st2 ⟨hm, hcd, hpc⟩ ↦ .done _ ⟨_, r.leaf (B := N)
          (G' := fun g ↦ R g ∧ Cw t g) hl1 hQb hB' hb60 hm hpc j3 hlN
            ⟨hRb σ1 _ _ (h1 σ1 (by simp)), fun d ↦ ?_⟩⟩, trivial⟩
    · have hc : coordTerm t = .scaled a t.2.c0 := by
        simp only [coordTerm, hab]
        exact ite_eq_right fun h ↦ Bool.noConfusion ((h1b hcd.1).mp h)
      rw [hc]
      exact ⟨(congrArg BitVec.toNat (gOf_some (v := .lit 2) rfl)).trans (BitVec.toNat_ofNat 2 64),
        (congrArg BitVec.toNat (gOf_some (v := ldS) rfl)).trans l0,
        (congrArg BitVec.toNat (gOf_some (v := .var 56) rfl)).trans hb56, rfl⟩
    · have hc : coordTerm t = .col a := by
        simp only [coordTerm, hab]
        exact ite_eq_left ((h1b hcd.1).mpr rfl)
      rw [hc]
      exact ⟨(congrArg BitVec.toNat (gOf_some (v := .lit 1) rfl)).trans (BitVec.toNat_ofNat 1 64),
        (congrArg BitVec.toNat (gOf_some (v := ldS) rfl)).trans l0, rfl⟩

end

#guard_axioms ent_step
#guard_axioms parse

end ProverAsm.Bus.X64.LayoutOf.Tail.FromIter
