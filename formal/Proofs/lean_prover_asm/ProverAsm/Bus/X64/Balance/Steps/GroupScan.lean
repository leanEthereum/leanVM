module

public import ProverAsm.Bus.X64.Balance.Steps.GroupsHead

/-!
# `prove_balance`'s groups: a group's first block

Shape `i`'s group starts with the first block of that shape (`blocks.iter().filter(..)`, directives 1817 to 1835):
from shape `i`'s pair read (1817) the code scans the blocks' array, block `j` at region 7 (1827, `Q1827`); a block of
another shape moves on (1823, `Q1823`), past the last to `malloc(88)` (3965), which stops; the first of the shape
reaches the group's `Vec`'s `malloc(32)` (1835, `Q1835`). The blocks scanned before `j` are none of the shape.
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq mul_eq)

@[expose] public section

/-- **Block `j` against shape `i`** (1827): the groups' context; region 7 (ghost 100) at block `j`, none before it of
the shape; the bytes from it to the end in RAX (31), the end in R12 (33); the shape's `kappa` in RBX (32), its `rows`
in R14 (34). -/
def Q1827 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w i Ln ns p ks j, GCtx L g d w i Ln ns p ks ∧ j < ks.length ∧
    (∀ j' < j, ks.getD j' (0, 0) ≠ (shapesOf ks).getD i (0, 0)) ∧ g 100 = off p (88 * j) ∧
    g 31 = BitVec.ofNat 64 (88 * (ks.length - j)) ∧ g 33 = off p (88 * ks.length) ∧
    g 32 = BitVec.ofNat 64 ((shapesOf ks).getD i (0, 0)).1 ∧ g 34 = BitVec.ofNat 64 ((shapesOf ks).getD i (0, 0)).2

/-- **Block `j` not of the shape** (1823): none up to it; R13 (34) at block `j + 1`, the bytes from `j` in RAX (31),
the end in R12 (33), `kappa` in RBX (32), `rows` in R14 (35). -/
def Q1823 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w i Ln ns p ks j, GCtx L g d w i Ln ns p ks ∧ j < ks.length ∧
    (∀ j' < j + 1, ks.getD j' (0, 0) ≠ (shapesOf ks).getD i (0, 0)) ∧ g 34 = off p (88 * (j + 1)) ∧
    g 31 = BitVec.ofNat 64 (88 * (ks.length - j)) ∧ g 33 = off p (88 * ks.length) ∧
    g 32 = BitVec.ofNat 64 ((shapesOf ks).getD i (0, 0)).1 ∧ g 35 = BitVec.ofNat 64 ((shapesOf ks).getD i (0, 0)).2

/-- **The shape's first block**, `j` (1835): `malloc(32)` (RDI, ghost 32) for the group's `Vec<&LeafBlock>`; block
`j` in R15 (36), the next in R13 (34), the end in R12 (33); `kappa` in RBX (31), `rows` in R14 (35). -/
def Q1835 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w i Ln ns p ks j, GCtx L g d w i Ln ns p ks ∧ j < ks.length ∧
    (∀ j' < j, ks.getD j' (0, 0) ≠ (shapesOf ks).getD i (0, 0)) ∧ ks.getD j (0, 0) = (shapesOf ks).getD i (0, 0) ∧
    g 31 = BitVec.ofNat 64 ((shapesOf ks).getD i (0, 0)).1 ∧ g 32 = BitVec.ofNat 64 32 ∧
    g 33 = off p (88 * ks.length) ∧ g 34 = off p (88 * (j + 1)) ∧
    g 35 = BitVec.ofNat 64 ((shapesOf ks).getD i (0, 0)).2 ∧ g 36 = off p (88 * j)

/-- `imul $88` of a count. -/
theorem mul88 (n : Nat) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 88) = BitVec.ofNat 64 (88 * n) := by
  rw [mul_eq, ← BitVec.ofNat_mul, Nat.mul_comm]

/-- Block `j`'s 88 bytes lie in a block of `L`. -/
theorem blk_region {L L0 : List (BitVec 64 × Nat)} {d : DataMem} {p : BitVec 64} {ks : List (Nat × Nat)}
    (hL : ∀ x ∈ L0, x ∈ L) (hb : Blks L0 d p ks ks.length) {j : Nat} (hj : j < ks.length) :
    ∃ x ∈ L, x.1.toNat ≤ (off p (88 * j)).toNat ∧ (off p (88 * j)).toNat + 88 ≤ x.1.toNat + x.2 := by
  obtain ⟨⟨hnw, -⟩, ⟨x, hx, h1, h2⟩, -⟩ := hb
  unfold NoWrap at hnw
  refine ⟨x, hL x hx, ?_, ?_⟩ <;> rw [off_toNat (by omega)] <;> omega

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- **Shape `i`'s pair read** (1817 to 1827): block 0 against it. -/
theorem e1817_1827 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1817 (BaseB rt S σ0 m0 a c1817 Q1817) g st)
    {lf : Leaf} (hok : leafOk c1817 (.edge c1827 7 (some [(31, .bin .mul .W64 (.var 31) (.lit 88)),
      (32, .load 7 0 8), (33, .bin .add .W64 (.var 1082) (.bin .mul .W64 (.var 31) (.lit 88))), (34, .load 7 8 8),
      (100, .var 1082)]) (some [])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1817.envAt k g st.data) k st') :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1827 (BaseB rt S σ0 m0 a c1827 Q1827)
      (gOf (sigmaOf c1817 c1827 lf.S) (c1817.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrsA : c1817.rs = rsF ++ [(108, 16)] := rfl
  have hrs : c1827.rs = rsF ++ [(100, 88)] := rfl
  have hpos : c1827.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1827.rs.length - 7)).all c1827.born.contains = true := by decide
  have hbd : c1827.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA rfl hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, i, Ln, ns, p, ks, hc, -, h108, h31, h83⟩ := hq
  have hc' := hc.keep (gctx_keep hσ (by decide) (c1817.envAt k g st.data)) hk
  obtain ⟨⟨L0, cap, hL, hblks, -, hwl, -, -, hpr, -, -, -, h82, h83'⟩, hi, -⟩ := hc
  have hlen : 0 < ks.length := Nat.pos_of_ne_zero fun h0 => h83 (by rw [h83', h0]; rfl)
  have hb7 : (c1817.envAt k g st.data).base 7 = off (g 1084) (16 * i) := by
    rw [Env.base_eq (region7 rfl g)]
    exact h108
  obtain ⟨l0, l8⟩ := pair_load (env := c1817.envAt k g st.data) (m := i) (t := 0) (o := 0) (o8 := 8) hpr hb7
    (by omega) rfl rfl
  set g' := gOf (sigmaOf c1817 c1827 lf.S) (c1817.envAt k g st.data) with hg'
  have g100 : g' 100 = off p (88 * 0) := by
    rw [hg', hσ]
    show g 1082 = _
    rw [h82]
    simp [off]
  have g31 : g' 31 = BitVec.ofNat 64 (88 * (ks.length - 0)) := by
    rw [hg', hσ]
    show BinOp.apply .mul .W64 (g 31) (BitVec.ofNat 64 88) = _
    rw [h31, h83', mul88, Nat.sub_zero]
  have g33 : g' 33 = off p (88 * ks.length) := by
    rw [hg', hσ]
    show BinOp.apply .add .W64 (g 1082) (BinOp.apply .mul .W64 (g 31) (BitVec.ofNat 64 88)) = _
    rw [h31, h83', mul88, add_eq, h82]
  refine ⟨fun r b n h7 hb => ?_, fun r r2 _ _ _ _ h7 h72 hne hb hb2 _ =>
      absurd ((only7 rfl h7 hb).trans (only7 rfl h72 hb2).symm) hne, (fun _ hq => by cases hq),
    (fun _ hq => by cases hq), w, i, Ln, ns, p, ks, 0, hc', hlen, fun j' hj' => absurd hj' (Nat.not_lt_zero _),
    g100, g31, g33, by rw [hg', hσ]; exact l0, by rw [hg', hσ]; exact l8⟩
  obtain rfl := only7 rfl h7 hb
  rw [region7 rfl, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  rw [g100]
  exact blk_region (fun x hx => by rw [hL]; simp [hx]) hblks hlen

/-- **Block `j` not of the shape** (1827 to 1823). -/
theorem e1827_1823 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1827 (BaseB rt S σ0 m0 a c1827 Q1827) g st)
    {lf : Leaf} (hok : leafOk c1827 (.edge c1823 7 (some [(34, .ptr 7 88), (35, .var 34)]) (some [])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1827.envAt k g st.data) k st')
    (hc : (c1827.envAt k g st.data).load 7 40 8 ≠ g 32 ∨ (c1827.envAt k g st.data).load 7 48 8 ≠ g 34) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1823 (BaseB rt S σ0 m0 a c1823 Q1823)
      (gOf (sigmaOf c1827 c1823 lf.S) (c1827.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrsA : c1827.rs = rsF ++ [(100, 88)] := rfl
  have hrs : c1823.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c1823.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1823.rs.length - 7)).all c1823.born.contains = true := by decide
  have hbd : c1823.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA rfl hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, i, Ln, ns, p, ks, j, hc0, hj, hnone, h100, h31, h33, h32, h34⟩ := hq
  have hc' := hc0.keep (gctx_keep hσ (by decide) (c1827.envAt k g st.data)) hk
  obtain ⟨⟨L0, cap, hL, hblks, -⟩, -⟩ := hc0
  have hb7 : (c1827.envAt k g st.data).base 7 = off p (88 * j) := by
    rw [Env.base_eq (region7 rfl g)]
    exact h100
  obtain ⟨hk40, hk48⟩ := kr_load (env := c1827.envAt k g st.data) hblks.scan hj hb7
  have hne : ks.getD j (0, 0) ≠ (shapesOf ks).getD i (0, 0) := fun he => by
    rw [hk40, hk48, h32, h34, he] at hc
    simp at hc
  refine ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), w, i, Ln, ns, p, ks, j, hc', hj, fun j' hj' => ?_, ?_,
    by rw [hσ]; exact h31, by rw [hσ]; exact h33, by rw [hσ]; exact h32, by rw [hσ]; exact h34⟩
  · rcases Nat.lt_or_ge j' j with h' | h'
    · exact hnone j' h'
    · obtain rfl : j' = j := by omega
      exact hne
  · rw [hσ]
    show (c1827.envAt k g st.data).base 7 + BitVec.ofInt 64 88 = _
    rw [hb7]
    exact off_add88 p j

/-- **The next block** (1823 to 1827): one more block left. -/
theorem e1823_1827 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1823 (BaseB rt S σ0 m0 a c1823 Q1823) g st)
    {lf : Leaf} (hok : leafOk c1823 (.edge c1827 7 (some [(31, .bin .add .W64 (.lit 18446744073709551528) (.var 31)),
      (34, .var 35), (100, .var 34)]) (some [])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1823.envAt k g st.data) k st')
    (hnz : (Sym.bin .add .W64 (.lit 18446744073709551528) (.var 31)).eval (c1823.envAt k g st.data) ≠
      (Sym.lit 0).eval (c1823.envAt k g st.data)) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1827 (BaseB rt S σ0 m0 a c1827 Q1827)
      (gOf (sigmaOf c1823 c1827 lf.S) (c1823.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrsA : c1823.rs = rsF ++ [] := (List.append_nil _).symm
  have hrs : c1827.rs = rsF ++ [(100, 88)] := rfl
  have hpos : c1827.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1827.rs.length - 7)).all c1827.born.contains = true := by decide
  have hbd : c1827.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA rfl hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, i, Ln, ns, p, ks, j, hc0, hj, hnone, h34, h31, h33, h32, h35⟩ := hq
  have hc' := hc0.keep (gctx_keep hσ (by decide) (c1823.envAt k g st.data)) hk
  obtain ⟨⟨L0, cap, hL, hblks, -⟩, -⟩ := hc0
  have e : BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551528) (g 31) =
      BitVec.ofNat 64 (88 * (ks.length - (j + 1))) := by
    rw [h31]
    exact left_sub88 hj
  have hj1 : j + 1 < ks.length := by
    refine Nat.lt_of_not_le fun hge => hnz ?_
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551528) (g 31) = BitVec.ofNat 64 0
    rw [e, show ks.length - (j + 1) = 0 by omega]
  set g' := gOf (sigmaOf c1823 c1827 lf.S) (c1823.envAt k g st.data) with hg'
  have g100 : g' 100 = off p (88 * (j + 1)) := by rw [hg', hσ]; exact h34
  refine ⟨fun r b n h7 hb => ?_, fun r r2 _ _ _ _ h7 h72 hne hb hb2 _ =>
      absurd ((only7 rfl h7 hb).trans (only7 rfl h72 hb2).symm) hne, (fun _ hq => by cases hq),
    (fun _ hq => by cases hq), w, i, Ln, ns, p, ks, j + 1, hc', hj1, hnone, g100, by rw [hg', hσ]; exact e,
    by rw [hg', hσ]; exact h33, by rw [hg', hσ]; exact h32, by rw [hg', hσ]; exact h35⟩
  obtain rfl := only7 rfl h7 hb
  rw [region7 rfl, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  rw [g100]
  exact blk_region (fun x hx => by rw [hL]; simp [hx]) hblks hj1

/-- **The shape's first block** (1827 to 1835): block `j` of the shape. -/
theorem e1827_1835 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1827 (BaseB rt S σ0 m0 a c1827 Q1827) g st)
    {lf : Leaf} (hok : leafOk c1827 (.edge c1835 7 (some [(31, .var 32), (32, .lit 32), (34, .ptr 7 88),
      (35, .var 34), (36, .ptr 7 0)]) (some [])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1827.envAt k g st.data) k st')
    (he1 : (c1827.envAt k g st.data).load 7 40 8 = g 32) (he2 : (c1827.envAt k g st.data).load 7 48 8 = g 34) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1835 (BaseB rt S σ0 m0 a c1835 Q1835)
      (gOf (sigmaOf c1827 c1835 lf.S) (c1827.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrsA : c1827.rs = rsF ++ [(100, 88)] := rfl
  have hrs : c1835.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c1835.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1835.rs.length - 7)).all c1835.born.contains = true := by decide
  have hbd : c1835.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA rfl hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, i, Ln, ns, p, ks, j, hc0, hj, hnone, h100, -, h33, h32, h34⟩ := hq
  have hc' := hc0.keep (gctx_keep hσ (by decide) (c1827.envAt k g st.data)) hk
  obtain ⟨⟨L0, cap, hL, hblks, -, hwl, -, -, hpr, -⟩, hi, -⟩ := hc0
  have hb7 : (c1827.envAt k g st.data).base 7 = off p (88 * j) := by
    rw [Env.base_eq (region7 rfl g)]
    exact h100
  obtain ⟨hk40, hk48⟩ := kr_load (env := c1827.envAt k g st.data) hblks.scan hj hb7
  have heq : ks.getD j (0, 0) = (shapesOf ks).getD i (0, 0) :=
    pair_eq ⟨(hblks.1.2 j hj).1.1, (hblks.1.2 j hj).2.1⟩ (hpr.lt (by omega))
      (by rw [← hk40, he1, h32]) (by rw [← hk48, he2, h34])
  refine ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), w, i, Ln, ns, p, ks, j, hc', hj, hnone, heq,
    by rw [hσ]; exact h32, by rw [hσ]; rfl, by rw [hσ]; exact h33, ?_, by rw [hσ]; exact h34, ?_⟩
  · rw [hσ]
    show (c1827.envAt k g st.data).base 7 + BitVec.ofInt 64 88 = _
    rw [hb7]
    exact off_add88 p j
  · rw [hσ]
    show (c1827.envAt k g st.data).base 7 + BitVec.ofInt 64 0 = _
    rw [hb7]
    exact BitVec.add_zero _

/-- **Shape `i`'s pair read** (`c1817`): block 0 against it. -/
theorem step_c1817 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1817 (BaseB rt S σ0 m0 a c1817 Q1817) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1827 (BaseB rt S σ0 m0 a c1827 Q1827) g st) st := by
  have hw := w1817_ok
  rw [w1817] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1817 ⟨trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, e1817_1827 h hS hA h1 hl⟩, trivial⟩

/-- **Block `j` against the shape** (`c1827`): not of it (1823), or of it (1835). -/
theorem step_c1827 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1827 (BaseB rt S σ0 m0 a c1827 Q1827) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1823 (BaseB rt S σ0 m0 a c1823 Q1823) g st ∨
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1835 (BaseB rt S σ0 m0 a c1835 Q1835) g st) st := by
  have hw := w1827_ok
  rw [w1827] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2, h3⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1827 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, .inl (e1827_1823 h hS hA h1 hl (.inl (c_ne_t hl.2.1.1)))⟩,
     fun st' hl => .done _ ⟨_, .inl (e1827_1823 h hS hA h2 hl (.inr (c_ne_t hl.2.1.1)))⟩,
     fun st' hl => .done _ ⟨_, .inr (e1827_1835 h hS hA h3 hl (c_ne_f hl.2.1.2.1) (c_ne_f hl.2.1.1))⟩, trivial⟩

/-- **Block `j` not of the shape** (`c1823`): the last, to `malloc(88)` (3965), or the next block (1827). -/
theorem step_c1823 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1823 (BaseB rt S σ0 m0 a c1823 Q1823) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c3965 (BaseB rt S σ0 m0 a c3965 Q3965) g st ∨
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1827 (BaseB rt S σ0 m0 a c1827 Q1827) g st) st := by
  have hw := w1823_ok
  rw [w1823] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1823 ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, .inl (e_3965 (A := c1823) h hS (List.append_nil _).symm rfl hA h1 hl)⟩,
     fun st' hl => .done _ ⟨_, .inr (e1823_1827 h hS hA h2 hl (c_eq_f hl.2.1.1))⟩, trivial⟩

end

end

end ProverAsm.Bus.X64.Balance.Steps
