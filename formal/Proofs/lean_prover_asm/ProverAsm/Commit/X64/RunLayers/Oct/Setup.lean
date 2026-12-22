module

public import ProverAsm.Commit.X64.RunLayers.Oct.Radix
public import ProverAsm.Commit.X64.RunLayers.Div
public meta import ProverAsm.Commit.X64.RunLayers.Oct.Cuts
public meta import ProverAsm.Commit.X64.RunLayers.Div
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: from `radix8`'s words to the loop

From `c98` the code reads `radix8`'s three words of the table (ghosts `50` to `52`), takes the
buffer and the source's block, then `chunks_exact_mut`'s divisions: `block_elems` by a slab's words
(`c135` or `c167`), a slab's by `num_ntts` (`c162` or `c181`), each a `div` (`cut_div`) and a walk
on (`c136`, `c168`, `c163`, `c182`). Every other leaf is a panic.

The setup's facts (`PS`): `P98`'s, the source's block or `0` in ghost `46`, `num_ntts`, `eighth`, the
buffer, `radix8`'s words (`WordG`), and `eighth · num_ntts` nonzero.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk w98 := run code (jumpTable code) cuts c98.i c98.S
sym_walk w136 := run code (jumpTable code) cuts c136.i c136.S
sym_walk w168 := run code (jumpTable code) cuts c168.i c168.S
sym_walk w163 := run code (jumpTable code) cuts c163.i c163.S

/-! ## The edges -/

/-- The source's block as `c98`'s leaves compute it. -/
def srcS : Sym := .bin .add .W64 (.load 8 0 8) (.bin .mul .W64 (.var 43) (.lit 8))

/-- The edge from `c98`, the source's block `s`: the numbers the setup keeps. -/
def σ98s (s : Sym) : List (Nat × Sym) :=
  [(46, s), (47, .load 10 0 8), (48, .load 9 0 8), (49, .load 1 32 8), (50, .load 14 0 8),
    (51, .load 15 0 8), (52, .load 15 8 8)]

theorem e98_167n : edgeOkF 18 (σ98s (.lit 0)) c98 c167 14 w98.S1 [(4, 0, 1384)] = true := by
  heavy_decide
theorem e98_135n : edgeOkF 18 (σ98s (.lit 0)) c98 c135 14 w98.S2 [(4, 0, 1384)] = true := by
  heavy_decide
theorem e98_167s : edgeOkF 18 (σ98s srcS) c98 c167 14 w98.S5 [(4, 0, 1384)] = true := by
  heavy_decide
theorem e98_135s : edgeOkF 18 (σ98s srcS) c98 c135 14 w98.S6 [(4, 0, 1384)] = true := by
  heavy_decide
theorem c98_167n : (c98.dirty ++ [(4, 0, 1384)]).all (covered (σ98s (.lit 0)) [] c98 c167) = true := by
  decide
theorem c98_135n : (c98.dirty ++ [(4, 0, 1384)]).all (covered (σ98s (.lit 0)) [] c98 c135) = true := by
  decide
theorem c98_167s : (c98.dirty ++ [(4, 0, 1384)]).all (covered (σ98s srcS) [] c98 c167) = true := by
  decide
theorem c98_135s : (c98.dirty ++ [(4, 0, 1384)]).all (covered (σ98s srcS) [] c98 c135) = true := by
  decide

theorem e135 : edgeOkF 18 [] c135 c136 14 (divS c135 53 54) [] = true := by heavy_decide
theorem e167 : edgeOkF 18 [] c167 c168 14 (divS c167 53 54) [] = true := by heavy_decide
theorem e162 : edgeOkF 18 [] c162 c163 14 (divS c162 55 56) [] = true := by heavy_decide
theorem e181 : edgeOkF 18 [] c181 c182 14 (divS c181 55 56) [] = true := by heavy_decide

theorem e136_181 : edgeOkF 18 [] c136 c181 14 w136.S9 [] = true := by heavy_decide
theorem e136_162 : edgeOkF 18 [] c136 c162 14 w136.S10 [] = true := by heavy_decide
theorem e168_181 : edgeOkF 18 [] c168 c181 14 w168.S8 [] = true := by heavy_decide
theorem e168_162 : edgeOkF 18 [] c168 c162 14 w168.S9 [] = true := by heavy_decide
theorem e163_182 : edgeOkF 18 [] c163 c182 14 w163.S0 [] = true := by heavy_decide

theorem dir135 : ProverX64V3Clmul.Ntt.RunLayersClosure2.code[135]? = some (divDir .W64 .rcx) := by decide
theorem dir167 : ProverX64V3Clmul.Ntt.RunLayersClosure2.code[167]? = some (divDir .W32 .rcx) := by decide
theorem dir162 : ProverX64V3Clmul.Ntt.RunLayersClosure2.code[162]? = some (divDir .W64 .r14) := by decide
theorem dir181 : ProverX64V3Clmul.Ntt.RunLayersClosure2.code[181]? = some (divDir .W32 .r14) := by decide

/-! ## The setup's facts -/

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}

/-- The source's block, or `0`. -/
def srcB (a : OctArgs) : BitVec 64 := (a.src.map fun s ↦ s.1 + BitVec.ofNat 64 (8 * a.start)).getD 0

/-- The word of the table's evaluations `o` words in, at the entry. -/
def evW (a : OctArgs) (m0 : MachineData) (o : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (wordOf m0.dmem (evP a m0 + BitVec.ofNat 64 (8 * o)) 8)

/-- `radix8`'s words of the table: row `i`'s entry `1` (`50`), row `i'`'s entries `1` and `2`
(`51`, `52`), `i = N - layer - 2`, `i' = N - layer - 3`. -/
def WordG (a : OctArgs) (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  g 50 = evW a m0 (rowOff a.N (a.N - a.layer - 2) + 1) ∧
    g 51 = evW a m0 (rowOff a.N (a.N - a.layer - 3) + 1) ∧
    g 52 = evW a m0 (rowOff a.N (a.N - a.layer - 3) + 2)

/-- **The setup's facts**: `P98`'s, the source's block or `0` (`46`), `num_ntts` (`47`), `eighth`
(`48`), the buffer (`49`), `radix8`'s words, and `eighth · num_ntts` nonzero. -/
def PS (S : Nat) (a : OctArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P98 S a m0 g d ∧ g 46 = srcB a ∧ g 47 = BitVec.ofNat 64 a.n ∧ g 48 = BitVec.ofNat 64 a.e ∧
    g 49 = a.bufPtr ∧ WordG a m0 g ∧ 0 < a.e * a.n

/-- At the 32-bit first division: a slab's words below `2 ^ 32`. -/
def P167 (S : Nat) (a : OctArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PS S a m0 g d ∧ a.e * a.n < 2 ^ 32

/-- At the 32-bit second division: `num_ntts` below `2 ^ 32`. -/
def P181 (S : Nat) (a : OctArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PS S a m0 g d ∧ a.n < 2 ^ 32

/-- The cuts' ghosts below `30` kept by an edge. -/
theorem G11_of {g g' : Nat → BitVec 64} (hG : G11 a m0 g) (hlow : ∀ j < 30, g' j = g j) :
    G11 a m0 g' := by
  obtain ⟨⟨g18, g19, g20, g21, g22, g25, g26, g27, g28⟩, g23, g24, g29⟩ := hG
  exact ⟨⟨(hlow 18 (by omega)).trans g18, (hlow 19 (by omega)).trans g19,
    (hlow 20 (by omega)).trans g20, (hlow 21 (by omega)).trans g21, (hlow 22 (by omega)).trans g22,
    (hlow 25 (by omega)).trans g25, (hlow 26 (by omega)).trans g26, (hlow 27 (by omega)).trans g27,
    (hlow 28 (by omega)).trans g28⟩, (hlow 23 (by omega)).trans g23, (hlow 24 (by omega)).trans g24,
    (hlow 29 (by omega)).trans g29⟩

/-- The setup's facts with the ghosts changed only from `53` to `56` and memory changed only where
`OctBase` allows. -/
theorem PS.congr {g g' : Nat → BitVec 64} {d d' : MachineData} (h : PS S a m0 g d)
    (hg : ∀ x, (x < 53 ∨ 56 < x) → g' x = g x) (hd : OctBase S a m0 d') : PS S a m0 g' d' := by
  obtain ⟨⟨⟨⟨⟨⟨-, hG⟩, h40, h33, h34, ⟨r35, r36, r37, r38, r39⟩, h30⟩, h31⟩, h32⟩,
    ⟨h41, h42, h43, h44, h45⟩⟩, h46, h47, h48, h49, ⟨h50, h51, h52⟩, hpos⟩ := h
  have k : ∀ x, x < 53 → g' x = g x := fun x hx => hg x (.inl hx)
  exact ⟨⟨⟨⟨⟨⟨hd, G11_of hG fun j hj => k j (by omega)⟩, (k 40 (by omega)).trans h40,
    (k 33 (by omega)).trans h33, (k 34 (by omega)).trans h34,
    ⟨(k 35 (by omega)).trans r35, (k 36 (by omega)).trans r36, (k 37 (by omega)).trans r37,
      (k 38 (by omega)).trans r38, (k 39 (by omega)).trans r39⟩, (k 30 (by omega)).trans h30⟩,
    (k 31 (by omega)).trans h31⟩, (k 32 (by omega)).trans h32⟩,
    ⟨(k 41 (by omega)).trans h41, (k 42 (by omega)).trans h42, (k 43 (by omega)).trans h43,
      (k 44 (by omega)).trans h44, (k 45 (by omega)).trans h45⟩⟩,
    (k 46 (by omega)).trans h46, (k 47 (by omega)).trans h47, (k 48 (by omega)).trans h48,
    (k 49 (by omega)).trans h49,
    ⟨(k 50 (by omega)).trans h50, (k 51 (by omega)).trans h51, (k 52 (by omega)).trans h52⟩, hpos⟩

/-- The closure's numbers: `block_elems = 8 · eighth · num_ntts`, the block in the buffer. -/
theorem nums (h : OctPre S a m0) :
    a.be = 8 * (a.e * a.n) ∧ a.b * a.be + a.be ≤ a.bufLen ∧ 8 * a.bufLen < 2 ^ 64 ∧ a.b < 2 ^ 64 := by
  obtain ⟨hN, hlN, hlt, -, -, -, -, hb, hl⟩ := pre_nums h
  have hlt' : 2 ^ a.layer ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨by unfold OctArgs.be; rw [Nat.mul_assoc], by rw [Nat.add_mul, Nat.one_mul] at hb; exact hb,
    hl, ?_⟩
  have : a.b ≤ a.sub * a.nb + a.b := Nat.le_add_left _ _
  unfold OctArgs.gb at hlt
  omega

/-- The regions of a cut with `rs14`'s, whatever the ghosts from `30` on. -/
theorem su_R (h : OctPre S a m0) {B : Cut} (hB : B.rs = rs14) {g : Nat → BitVec 64}
    (hf : Fixed m0 48 g) (hG : G11 a m0 g) {g' : Nat → BitVec 64} (hlow : ∀ x < 30, g' x = g x) :
    B.regions g' = R14 a m0 :=
  rs14_R hB ((hlow 17 (by omega)).trans hf.base_eq)
    ((hlow 5 (by omega)).trans ((hf.regs .rdi).trans (pre_parts h).2.2.1)) (G11_of hG hlow)

/-- The aliases of the captures' words, at a cut with `R14`'s regions. -/
theorem cellAl_ok (h : OctPre S a m0) {B : Cut} {g : Nat → BitVec 64} {d : MachineData}
    {ret : BitVec 64} (hR : B.regions g = R14 a m0)
    (hb : SameOutside m0.dmem d.dmem (fun p ↦ InRange a.blk (8 * a.be) p ∨ scratch m0 S p)) :
    ∀ q ∈ cellAl, q.1.eval (B.env g d ret) = (B.env g d ret).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [cellAl, cellAl11, List.mem_cons, List.not_mem_nil, or_false, List.cons_append,
    List.nil_append] at hq
  have hb' : OctBase S a m0 { d with df := false } := ⟨rfl, hb⟩
  have hwe : ∀ (o : Nat) (v : BitVec 64), (a.env + BitVec.ofNat 64 o, v) ∈ a.cells → o + 8 ≤ 72 →
      wordOf d.dmem (a.env + BitVec.ofNat 64 o) 8 = v.toNat := fun o v hv ho =>
    cell_word h hb' (x := (a.env, 72)) (by simp [offs]) ho hv
  have hwg : ∀ (o : Nat) (v : BitVec 64), (a.pGlobal + BitVec.ofNat 64 o, v) ∈ a.cells →
      o + 8 ≤ 16 → wordOf d.dmem (a.pGlobal + BitVec.ofNat 64 o) 8 = v.toNat := fun o v hv ho =>
    cell_word h hb' (x := (a.pGlobal, 16)) (by simp [offs]) ho hv
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  iterate 6 exact alias_load hR rfl rfl (hwe _ _ (by simp [OctArgs.cells]) (by omega))
  iterate 2 exact alias_load hR rfl rfl (hwg _ _ (by simp [OctArgs.cells]) (by omega))
  exact alias_load hR rfl rfl (hwe 0 _ (by rw [BitVec.add_zero]; simp [OctArgs.cells]) (by omega))

/-- **A setup `div`**, from `A` to `B` (both with `R14`'s regions and the captures' aliases):
quotient and remainder in ghosts `i` and `j` from `53` to `56`. -/
theorem su_div (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {A B : Cut2} {wd : Width}
    (hwd : wd = .W32 ∨ wd = .W64) {r : Reg64} {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 48 (Out 1384 S m0) NoH A Q g st)
    (hG : G11 a m0 g) (hb : OctBase S a m0 st.data)
    (hBR : B.rs = rs14) (hBal : B.aliases = cellAl) (hBbd : B.bounds = bnds)
    (hdir : ProverX64V3Clmul.Ntt.RunLayersClosure2.code[A.i]? = some (divDir wd r)) {i j : Nat} (hij : 53 ≤ i ∧ 53 ≤ j ∧ i ≠ j)
    (hfree : A.S.freeOf (pij i j) = true) (hbase : A.rs.all (fun q => !pij i j q.1) = true)
    (hBi : B.i = A.i + 1) (hedge : edgeOkF 18 [] A B 14 (divS A i j) [] = true)
    (hrdx : low wd (NativeRustcX64.reg st.data .rdx) = 0) (hr : low wd (NativeRustcX64.reg st.data r) ≠ 0)
    (hcov : A.dirty.all (covered [] [] A B) = true)
    (hPv : ∀ g', (∀ x, pij i j x = false → g' x = g x) → Q g' st.data)
    (hQ : ∀ (g' : Nat → BitVec 64) (d' : MachineData), OctBase S a m0 d' →
      (∀ x, pij i j x = false → g' x = g x) → Q' g' d') :
    Eventually (step1 Host.exe) (fun st => ∃ g', At2 k m0 48 (Out 1384 S m0) NoH B Q' g' st) st := by
  have hR' : ∀ g' : Nat → BitVec 64, (∀ x, pij i j x = false → g' x = g x) →
      B.regions g' = R14 a m0 := fun g' hg' =>
    su_R h (B := B.toCut) hBR hA.fixed hG fun x hx => hg' x (by
        show (x == i || x == j) = false
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
        omega)
  exact cut_div hp h hS hwd hA hb rfl rfl hR'
    (fun g' hg' d' hso => by rw [hBal]; exact cellAl_ok h (hR' g' hg') hso) hBbd (by rw [hBR]; decide)
    hdir (by omega) hfree hbase hBi hedge hrdx hr hcov hPv hQ

/-- A slab's words and `num_ntts`, at a setup cut: RCX and R14. -/
theorem slab_vals {A : Cut2} {g : Nat → BitVec 64} {st : MachineState}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 k m0 48 (Out 1384 S m0) NoH A P g st)
    (hrcx : A.S.reg .rcx = some slabS) (hr14 : A.S.reg .r14 = some nnS)
    (h47 : g 47 = BitVec.ofNat 64 a.n) (h48 : g 48 = BitVec.ofNat 64 a.e) :
    NativeRustcX64.reg st.data .rcx = BitVec.ofNat 64 (a.e * a.n) ∧
      NativeRustcX64.reg st.data .r14 = BitVec.ofNat 64 a.n := by
  constructor
  · rw [NativeRustcX64.reg, hA.m.regs .rcx slabS hrcx]
    show BinOp.apply .mul .W64 (g 47) (g 48) = _
    rw [mul64, h47, h48, ← BitVec.ofNat_mul, Nat.mul_comm]
  · rw [NativeRustcX64.reg, hA.m.regs .r14 nnS hr14]
    exact h47

/-- **The first division, 64-bit.** -/
theorem c135_step (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out 1384 S m0) NoH c135 (PS S a m0) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 48 (Out 1384 S m0) NoH c136 (PS S a m0) g st) st := by
  obtain ⟨⟨⟨⟨⟨⟨hb0, hG⟩, -⟩, -⟩, -⟩, -⟩, -, h47, h48, -, -, hpos⟩ := hA.p
  obtain ⟨hbe, hbl, h8l, -⟩ := nums h
  obtain ⟨hrcx, -⟩ := slab_vals hA rfl rfl h47 h48
  exact su_div hp h hS (Or.inr rfl) hA hG hb0 rfl rfl rfl dir135 (by decide) (by decide) (by decide)
    rfl e135 (rdx_zero hA rfl _) (by rw [hrcx]; exact low64_ne hpos (by omega)) (by decide)
    (fun g' hg' => hA.p.congr (pij_low (lo := 53) (hi := 56) (by omega) (by omega) hg') hb0)
    fun g' d' hd hg' => hA.p.congr (pij_low (lo := 53) (hi := 56) (by omega) (by omega) hg') hd

/-- **The first division, 32-bit.** -/
theorem c167_step (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out 1384 S m0) NoH c167 (P167 S a m0) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 48 (Out 1384 S m0) NoH c168 (PS S a m0) g st) st := by
  obtain ⟨⟨⟨⟨⟨⟨⟨hb0, hG⟩, -⟩, -⟩, -⟩, -⟩, -, h47, h48, -, -, hpos⟩, h32⟩ := hA.p
  obtain ⟨hrcx, -⟩ := slab_vals hA rfl rfl h47 h48
  exact su_div hp h hS (Or.inl rfl) hA hG hb0 rfl rfl rfl dir167 (by decide) (by decide) (by decide)
    rfl e167 (rdx_zero hA rfl _) (by rw [hrcx]; exact low32_ne hpos h32) (by decide)
    (fun g' hg' => ⟨hA.p.1.congr (pij_low (lo := 53) (hi := 56) (by omega) (by omega) hg') hb0, h32⟩)
    fun g' d' hd hg' => hA.p.1.congr (pij_low (lo := 53) (hi := 56) (by omega) (by omega) hg') hd

/-- **The second division, 64-bit.** -/
theorem c162_step (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out 1384 S m0) NoH c162 (PS S a m0) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 48 (Out 1384 S m0) NoH c163 (PS S a m0) g st) st := by
  obtain ⟨⟨⟨⟨⟨⟨hb0, hG⟩, -⟩, -⟩, -⟩, -⟩, -, h47, h48, -, -, hpos⟩ := hA.p
  have hnw : a.n < 2 ^ 64 := (pre_nums h).2.2.2.2.2.2.1
  obtain ⟨-, hr14⟩ := slab_vals hA rfl rfl h47 h48
  exact su_div hp h hS (Or.inr rfl) hA hG hb0 rfl rfl rfl dir162 (by decide) (by decide) (by decide)
    rfl e162 (rdx_zero hA rfl _) (by rw [hr14]; exact low64_ne (Nat.pos_of_mul_pos_left hpos) hnw)
    (by decide)
    (fun g' hg' => hA.p.congr (pij_low (lo := 53) (hi := 56) (by omega) (by omega) hg') hb0)
    fun g' d' hd hg' => hA.p.congr (pij_low (lo := 53) (hi := 56) (by omega) (by omega) hg') hd

/-- **The second division, 32-bit.** -/
theorem c181_step (hp : Placed code k) (h : OctPre S a m0) (hS : 1600 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out 1384 S m0) NoH c181 (P181 S a m0) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 48 (Out 1384 S m0) NoH c182 (PS S a m0) g st) st := by
  obtain ⟨⟨⟨⟨⟨⟨⟨hb0, hG⟩, -⟩, -⟩, -⟩, -⟩, -, h47, h48, -, -, hpos⟩, h32⟩ := hA.p
  obtain ⟨-, hr14⟩ := slab_vals hA rfl rfl h47 h48
  exact su_div hp h hS (Or.inl rfl) hA hG hb0 rfl rfl rfl dir181 (by decide) (by decide) (by decide)
    rfl e181 (rdx_zero hA rfl _) (by rw [hr14]; exact low32_ne (Nat.pos_of_mul_pos_left hpos) h32)
    (by decide)
    (fun g' hg' => ⟨hA.p.1.congr (pij_low (lo := 53) (hi := 56) (by omega) (by omega) hg') hb0, h32⟩)
    fun g' d' hd hg' => hA.p.1.congr (pij_low (lo := 53) (hi := 56) (by omega) (by omega) hg') hd

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
