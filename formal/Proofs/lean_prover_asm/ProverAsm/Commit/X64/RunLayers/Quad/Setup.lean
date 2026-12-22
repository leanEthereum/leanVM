module

public import ProverAsm.Commit.X64.RunLayers.Quad.Inv
public import ProverAsm.Commit.X64.RunLayers.Div
public import ProverAsm.Commit.X64.RunLayers.Quad.Stop
public import ProverAsm.Commit.X64.RunLayers.Lone.MulKit
public meta import ProverAsm.Commit.X64.RunLayers.Quad.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure3

/-!
# The radix-4 closure: from the twiddles to the loop

From `c36` the code takes the block and the source's block, then `chunks_exact_mut`'s divisions:
`block_elems` by a slab's words (`c78` or `c102`), a slab's by `num_ntts` (`c97` or `c116`), each a
`div` (`div_step`) and a walk on (`c79`, `c103`, `c98`, `c117`). From `c117` the loop's head `c193`,
group `0` next, or with `quarter = 0` the return's block `c1431`. Every other leaf is a panic.

The setup's facts (`PS`): the twiddles (`TwG`), the source's block or `0` in ghost `35` (`srcB`),
and `quarter · num_ntts` nonzero.
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit
open ProverAsm.Commit.X64.RunLayers.Lone (add64 sub64 mul64 and64 shr64 eq64 word_write)
open ProverX64V3Clmul.Ntt ProverX64V3Clmul.Ntt.RunLayersClosure3

set_option Elab.async false

@[expose] public section

sym_walk w36 := run code (jumpTable code) cuts c36.i c36.S
sym_walk w79 := run code (jumpTable code) cuts c79.i c79.S
sym_walk w103 := run code (jumpTable code) cuts c103.i c103.S
sym_walk w98 := run code (jumpTable code) cuts c98.i c98.S
sym_walk w117 := run code (jumpTable code) cuts c117.i c117.S

/-! ## The edges -/

/-- The source's block as `c36`'s leaves compute it. -/
def srcS : Sym :=
  .bin .add .W64 (.load 8 0 8) (.bin .mul .W64 (.bin .mul .W64 (.var 4) (.load 7 0 8)) (.lit 8))

/-- The block's first row, as `c117`'s leaves compute it, and the slab's bytes. -/
def blkS : Sym := .bin .add .W64 (.var 57) (.bin .mul .W64 (.bin .mul .W64 (.var 4) beS) (.lit 8))
def slab8 : Sym := .bin .mul .W64 slabS (.lit 8)

/-- `x` plus `s` slabs. -/
def plusSlabs (x : Sym) : Nat → Sym
  | 0 => x
  | s + 1 => .bin .add .W64 (plusSlabs x s) slab8

/-- `chunks_exact`'s counter, as `c117`'s leaves compute it. -/
def cntS : Sym := .bin .sub .W64 slabS (.var 39)

/-- The edge into the loop's head. -/
def σ193 : List (Nat × Sym) :=
  [(40, cntS), (41, .lit 0), (42, plusSlabs blkS 0), (43, plusSlabs blkS 1), (44, plusSlabs blkS 2),
    (45, plusSlabs blkS 3), (46, .var 35), (50, cntS), (51, cntS), (52, cntS), (53, cntS)]

/-- The edge from `c36`, the source's block `s`: the numbers the setup keeps. -/
def σ36 (s : Sym) : List (Nat × Sym) :=
  [(35, s), (54, .load 7 0 8), (55, .load 9 0 8), (56, .load 10 0 8), (57, .load 1 32 8)]

theorem c36_102n : (c36.dirty ++ [(4, 0, 680)]).all (covered (σ36 (.lit 0)) [] c36 c102) = true := by
  decide
theorem c36_78n : (c36.dirty ++ [(4, 0, 680)]).all (covered (σ36 (.lit 0)) [] c36 c78) = true := by
  decide
theorem c36_102s : (c36.dirty ++ [(4, 0, 680)]).all (covered (σ36 srcS) [] c36 c102) = true := by
  decide
theorem c36_78s : (c36.dirty ++ [(4, 0, 680)]).all (covered (σ36 srcS) [] c36 c78) = true := by
  decide
theorem e36_102n : edgeOkF 18 (σ36 (.lit 0)) c36 c102 13 w36.S3 [(4, 0, 680)] = true := by heavy_decide
theorem e36_78n : edgeOkF 18 (σ36 (.lit 0)) c36 c78 13 w36.S4 [(4, 0, 680)] = true := by heavy_decide
theorem e36_102s : edgeOkF 18 (σ36 srcS) c36 c102 13 w36.S7 [(4, 0, 680)] = true := by heavy_decide
theorem e36_78s : edgeOkF 18 (σ36 srcS) c36 c78 13 w36.S8 [(4, 0, 680)] = true := by heavy_decide
theorem e79_116 : edgeOkF 18 [] c79 c116 13 w79.S5 [] = true := by heavy_decide
theorem e79_97 : edgeOkF 18 [] c79 c97 13 w79.S6 [] = true := by heavy_decide
theorem e103_116 : edgeOkF 18 [] c103 c116 13 w103.S4 [] = true := by heavy_decide
theorem e103_97 : edgeOkF 18 [] c103 c97 13 w103.S5 [] = true := by heavy_decide
theorem e98_117 : edgeOkF 18 [] c98 c117 13 w98.S0 [] = true := by heavy_decide
theorem c98_117 : (c98.dirty ++ []).all (covered [] [] c98 c117) = true := by decide
theorem c79_97 : (c79.dirty ++ []).all (covered [] [] c79 c97) = true := by decide
theorem c79_116 : (c79.dirty ++ []).all (covered [] [] c79 c116) = true := by decide
theorem c103_97 : (c103.dirty ++ []).all (covered [] [] c103 c97) = true := by decide
theorem c103_116 : (c103.dirty ++ []).all (covered [] [] c103 c116) = true := by decide
theorem c117_193 : (c117.dirty ++ [(4, 0, 680)]).all (covered σ193 [] c117 c193) = true := by decide
theorem c117_1431 : (c117.dirty ++ [(4, 0, 680)]).all (covered [] [] c117 c1431) = true := by decide
/-- The source's rows the loop's head finds in the frame, written by `c117`'s leaf with a source. -/
theorem w117_src : ∀ s, 1 ≤ s → s < 4 → ∀ u < 8,
    findWrite 4 (584 + 8 * s + u) w117.S2.mem = some (plusSlabs (.var 35) s, u) := by decide
theorem e117_1431n : edgeOkF 18 [] c117 c1431 13 w117.S0 [(4, 0, 680)] = true := by heavy_decide
theorem e117_193n : edgeOkF 18 σ193 c117 c193 13 w117.S1 [(4, 0, 680)] = true := by heavy_decide
theorem e117_193s : edgeOkF 18 σ193 c117 c193 13 w117.S2 [(4, 0, 680)] = true := by heavy_decide
theorem e117_1431s : edgeOkF 18 [] c117 c1431 13 w117.S3 [(4, 0, 680)] = true := by heavy_decide

theorem dir78 : RunLayersClosure3.code[78]? = some (divDir .W64 .rcx) := by decide
theorem dir102 : RunLayersClosure3.code[102]? = some (divDir .W32 .rcx) := by decide
theorem dir97 : RunLayersClosure3.code[97]? = some (divDir .W64 .r14) := by decide
theorem dir116 : RunLayersClosure3.code[116]? = some (divDir .W32 .r14) := by decide

/-- The state after a `div` at `A`: RAX and RDX the ghosts `i` and `j`, the flags unknown. -/
def divS (A : Cut2) (i j : Nat) : SState :=
  ((A.S.setReg .rax (some (.var i))).setReg .rdx (some (.var j))).setFlags unknownFlags

theorem e78 : edgeOkF 18 [] c78 c79 13 (divS c78 36 37) [] = true := by heavy_decide
theorem e102 : edgeOkF 18 [] c102 c103 13 (divS c102 36 37) [] = true := by heavy_decide
theorem e97 : edgeOkF 18 [] c97 c98 13 (divS c97 38 39) [] = true := by heavy_decide
theorem e116 : edgeOkF 18 [] c116 c117 13 (divS c116 38 39) [] = true := by heavy_decide

/-! ## The setup's facts -/

section
variable [Host] {k S : Nat} {a : QuadArgs} {m0 : MachineData}

/-- The source's block, or `0`. -/
def srcB (a : QuadArgs) : BitVec 64 := (a.src.map fun s ↦ s.1 + BitVec.ofNat 64 (8 * a.start)).getD 0

/-- **The setup's facts**: the twiddles, the source's block or `0` (`35`), `block_elems` (`54`),
`quarter` (`55`), `num_ntts` (`56`), the buffer (`57`), and `quarter · num_ntts` nonzero. -/
def PS (S : Nat) (a : QuadArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P11 S a m0 g d ∧ TwG a g ∧ g 35 = srcB a ∧ g 54 = BitVec.ofNat 64 a.be ∧
    g 55 = BitVec.ofNat 64 a.q ∧ g 56 = BitVec.ofNat 64 a.n ∧ g 57 = a.bufPtr ∧ 0 < a.q * a.n

/-- At the 32-bit first division: a slab's words below `2 ^ 32`. -/
def P102 (S : Nat) (a : QuadArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PS S a m0 g d ∧ a.q * a.n < 2 ^ 32

/-- At the 32-bit second division: `num_ntts` below `2 ^ 32`. -/
def P116 (S : Nat) (a : QuadArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PS S a m0 g d ∧ a.n < 2 ^ 32

/-- The cuts' ghosts below `29` kept by an edge. -/
theorem G11_of {g g' : Nat → BitVec 64} (hG : G11 a m0 g) (hlow : ∀ j < 29, g' j = g j) :
    G11 a m0 g' := by
  obtain ⟨⟨g18, g19, g20, g21, g22, g25, g26, g27, g28⟩, g23, g24⟩ := hG
  exact ⟨⟨(hlow 18 (by omega)).trans g18, (hlow 19 (by omega)).trans g19,
    (hlow 20 (by omega)).trans g20, (hlow 21 (by omega)).trans g21, (hlow 22 (by omega)).trans g22,
    (hlow 25 (by omega)).trans g25, (hlow 26 (by omega)).trans g26, (hlow 27 (by omega)).trans g27,
    (hlow 28 (by omega)).trans g28⟩, (hlow 23 (by omega)).trans g23, (hlow 24 (by omega)).trans g24⟩

/-- The aliases of the captures' words, at a cut whose first regions are `R13`'s. -/
theorem cellAl_ok (h : QuadPre S a m0) {B : Cut} {g : Nat → BitVec 64} {d : MachineData}
    {ret : BitVec 64} {X : List (BitVec 64 × Nat)} (hR : B.regions g = R13 a m0 ++ X)
    (hb : SameOutside m0.dmem d.dmem (fun p ↦ InRange a.blk (8 * a.be) p ∨ scratch m0 S p)) :
    ∀ q ∈ cellAl, q.1.eval (B.env g d ret) = (B.env g d ret).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [cellAl, cellAl11, List.mem_cons, List.not_mem_nil, or_false, List.cons_append,
    List.nil_append] at hq
  have hwe : ∀ (o : Nat) (v : BitVec 64), (a.env + BitVec.ofNat 64 o, v) ∈ a.cells → o + 8 ≤ 72 →
      wordOf d.dmem (a.env + BitVec.ofNat 64 o) 8 = v.toNat := fun o v hv ho =>
    cell_word h (d := { d with df := false }) ⟨rfl, hb⟩ (x := (a.env, 72)) (by simp [offs]) ho hv
  have hwg : ∀ (o : Nat) (v : BitVec 64), (a.pGlobal + BitVec.ofNat 64 o, v) ∈ a.cells →
      o + 8 ≤ 16 → wordOf d.dmem (a.pGlobal + BitVec.ofNat 64 o) 8 = v.toNat := fun o v hv ho =>
    cell_word h (d := { d with df := false }) ⟨rfl, hb⟩ (x := (a.pGlobal, 16)) (by simp [offs]) ho hv
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  iterate 6 exact alias_load hR rfl rfl (hwe _ _ (by simp [QuadArgs.cells]) (by omega))
  iterate 2 exact alias_load hR rfl rfl (hwg _ _ (by simp [QuadArgs.cells]) (by omega))

/-- **A leaf into a setup cut** `B` (`R13`'s regions, the captures' aliases) from a cut with
`R13`'s regions: the leaf writes only the frames. -/
theorem to_su (h : QuadPre S a m0) (hS : 800 ≤ S) {A B : Cut2}
    {P Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out 680 S m0) NoH A P g st) (hR : A.regions g = R13 a m0)
    (hb : QuadBase S a m0 st.data) (hG : G11 a m0 g) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOkF 18 σ A B 13 Sy lim = true)
    (hl : ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 48) ∨ (q.1 = 4 ∧ q.2.2 ≤ 680))
    (hcov : (A.dirty ++ lim).all (covered σ [] A B) = true) (hBrs : B.rs = rs13)
    (hBal : B.aliases = cellAl) (hBbd : B.bounds = bnds)
    (hlow : ∀ j < 29, gOf σ (A.envAt k g st.data) j = g j)
    (hQ : QuadBase S a m0 st'.data → G11 a m0 (gOf σ (A.envAt k g st.data)) →
      Q (gOf σ (A.envAt k g st.data)) st'.data) :
    ∃ g', At2 k m0 48 (Out 680 S m0) NoH B Q g' st' := by
  have hw : writesWithin Sy lim = true := by
    simp only [edgeOkF, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hb' := base_step hb rfl rfl hA.wf hm hw fun x hx => .inr (scr_of_inLim h hS
    (by show (A.regions g)[0]? = _; rw [hR]; rfl) (.inl (by show (A.regions g)[4]? = _; rw [hR]; rfl))
    hl hx)
  have hG' := G11_of hG hlow
  have hR' : B.regions (gOf σ (A.envAt k g st.data)) = R13 a m0 :=
    rs13_R hBrs ((hlow 17 (by omega)).trans hA.fixed.base_eq)
      ((hlow 5 (by omega)).trans ((hA.fixed.regs .rdi).trans (pre_parts h).2.2.1)) hG'
  exact ⟨_, hA.nextF hm hpc hok (fresh2_none (by rw [hBrs]; decide))
    (by rw [hBal]; exact cellAl_ok h (X := []) (by rw [hR', List.append_nil]) hb'.2)
    (by rw [hBbd]; exact bnds_ok h hS (base_of hR' 4) (base_of hR' 3))
    (fun x hx => hx.elim (fun hx => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov hx))
      fun hx => hx.elim)
    (hQ hb' hG')⟩

/-- **A leaf at a panic block** of a cut with `R13`'s regions, RSP 8 into the frame. -/
theorem su_stop (hp : Placed code k) {Out' : BitVec 64 → Prop}
    {H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 Out' H' A P g st) (hR : (A.regions g)[4]? = some (fBase 680 m0, 680)) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) {i ret : Nat} {cs : List (SBool × Bool)}
    {S' : SState} {l : Label}
    (hw : run code (jumpTable code) [] i (pcut i ret).S = some [⟨cs, S', .call l ret⟩])
    (hl : l ∈ stopEntries) (hpc : st'.pc = Host.addrOf (k + i))
    (hrsp : Sy.reg .rsp = some (.ptr 4 8)) : Eventually (step1 Host.exe) AtStop st' :=
  At2.stop hA hm hp hw hl hpc hrsp hR (by decide) (by decide)

/-- No source when its pointer is zero. -/
theorem src_none (h : QuadPre S a m0) (hw : (a.src.map (·.1)).getD 0 = 0) : a.src = none := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hs⟩ := h
  revert hs hw
  cases a.src with
  | none => intros; rfl
  | some q => intro hw hs; exact absurd hw hs.1

/-- The source's facts, when there is one. -/
theorem src_some (h : QuadPre S a m0) {p : BitVec 64} {len : Nat} (hs : a.src = some (p, len)) :
    p ≠ 0 ∧ NoWrap p (8 * len) ∧ len = a.bufLen ∧
      Mapped m0.dmem (p + BitVec.ofNat 64 (8 * a.start)) (8 * a.be) ∧
      OffStackL m0 S (p + BitVec.ofNat 64 (8 * a.start)) (8 * a.be) ∧
      Apart (p + BitVec.ofNat 64 (8 * a.start)) (8 * a.be) a.blk (8 * a.be) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hm⟩ := h
  rw [hs] at hm
  exact hm

/-- The closure's numbers: `block_elems = 4 · quarter · num_ntts`, the block in the buffer. -/
theorem nums (h : QuadPre S a m0) :
    a.be = 4 * (a.q * a.n) ∧ a.b * a.be + a.be ≤ a.bufLen ∧ 8 * a.bufLen < 2 ^ 64 ∧ a.b < 2 ^ 64 := by
  obtain ⟨hN, hlN, hlt, -, -, -, -, hb, hl⟩ := pre_nums h
  have hlt' : 2 ^ a.layer ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨by unfold QuadArgs.be; rw [Nat.mul_assoc], by rw [Nat.add_mul, Nat.one_mul] at hb; exact hb,
    hl, ?_⟩
  have : a.b ≤ a.sub * a.nb + a.b := Nat.le_add_left _ _
  unfold QuadArgs.gb at hlt
  omega

omit [Host] in
/-- A word is zero, in numbers. -/
theorem ofNat_eq_zero {x : Nat} (hx : x < 2 ^ 64) (h : (BitVec.ofNat 64 x == 0#64) = true) : x = 0 := by
  have := congrArg BitVec.toNat (beq_iff_eq.mp h)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at this
  exact this

omit [Host] in
theorem or64 (x y : BitVec 64) : BinOp.apply .or .W64 x y = x ||| y := by
  simp [BinOp.apply, low, ext]

omit [Host] in
/-- `(x ||| y) >>> 32 = 0`: `y` below `2 ^ 32`. -/
theorem lt32_of_or (x y : BitVec 64) (h : ((x ||| y) >>> 32 == 0#64) = true) : y.toNat < 2 ^ 32 := by
  have h0 := congrArg BitVec.toNat (beq_iff_eq.mp h)
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, Nat.shiftRight_eq_div_pow] at h0
  have : y.toNat ≤ x.toNat ||| y.toNat := Nat.right_le_or
  simp only [BitVec.toNat_ofNat, Nat.zero_mod] at h0
  have := (Nat.div_eq_zero_iff_lt (by decide)).mp h0
  omega

/-- The words of the captures the setup reads, at a cut with `R13`'s regions. -/
theorem vals (h : QuadPre S a m0) {B : Cut} {g : Nat → BitVec 64} {d : MachineData}
    {ret : BitVec 64} (hR : B.regions g = R13 a m0) (hb : QuadBase S a m0 d) :
    (Sym.load 7 0 8).eval (B.env g d ret) = BitVec.ofNat 64 a.be ∧
    (Sym.load 9 0 8).eval (B.env g d ret) = BitVec.ofNat 64 a.q ∧
    (Sym.load 10 0 8).eval (B.env g d ret) = BitVec.ofNat 64 a.n ∧
    (Sym.load 8 0 8).eval (B.env g d ret) = (a.src.map (·.1)).getD 0 ∧
    (Sym.load 1 32 8).eval (B.env g d ret) = a.bufPtr := by
  have h0 : ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x := fun x => by simp
  exact ⟨load_cell h hR hb (x := (a.pBe, 8)) (by simp [offs]) rfl (by omega)
      (by rw [h0]; simp [QuadArgs.cells]),
    load_cell h hR hb (x := (a.pQ, 8)) (by simp [offs]) rfl (by omega) (by rw [h0]; simp [QuadArgs.cells]),
    load_cell h hR hb (x := (a.pN, 8)) (by simp [offs]) rfl (by omega) (by rw [h0]; simp [QuadArgs.cells]),
    load_cell h hR hb (x := (a.pSrc, 16)) (by simp [offs]) rfl (by omega)
      (by rw [h0]; simp [QuadArgs.cells]),
    load_cell h hR hb (x := (a.env, 72)) (by simp [offs]) rfl (by omega) (by simp [QuadArgs.cells])⟩

omit [Host] in
/-- A word nonzero, in numbers. -/
theorem pos_of_ne {x : Nat} (h : (BitVec.ofNat 64 x == 0#64) = false) : 0 < x :=
  Nat.pos_of_ne_zero fun h0 => by rw [h0] at h; exact absurd h (by decide)

omit [Host] in
/-- A word below `2 ^ 32`, from the code's test. -/
theorem lt32 {x : BitVec 64} {y : Nat} (hy : y < 2 ^ 64)
    (h : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 x (BitVec.ofNat 64 y))
      (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true) : y < 2 ^ 32 := by
  rw [eq64, shr64 _ _ (by decide), or64] at h
  have := lt32_of_or _ _ h
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy] at this

/-- The cuts `c36`'s walk reaches. -/
def After36 (k S : Nat) (a : QuadArgs) (m0 : MachineData) (st : MachineState) : Prop :=
  AtStop st ∨ (∃ g, At2 k m0 48 (Out 680 S m0) NoH c78 (PS S a m0) g st) ∨
    (∃ g, At2 k m0 48 (Out 680 S m0) NoH c102 (P102 S a m0) g st)

set_option maxHeartbeats 1000000 in
/-- **From `c36`**: the block and the source's block, to the first division. -/
theorem c36_step (hp : Placed code k) (h : QuadPre S a m0) (hS : 800 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out 680 S m0) NoH c36 (P36 S a m0) g st) :
    Eventually (step1 Host.exe) (After36 k S a m0) st := by
  obtain ⟨⟨⟨⟨hb0, hG⟩, -, -, -, h29⟩, h30⟩, h31⟩ := hA.p
  obtain ⟨-, -, hrdi, -, -, -, -, -, -⟩ := pre_parts h
  have hR := rs13_R (B := c36.toCut) rfl hA.fixed.base_eq ((hA.fixed.regs .rdi).trans hrdi) hG
  obtain ⟨hbe, hbl, h8l, hbw⟩ := nums h
  have hqw : a.q * a.n < 2 ^ 59 := by omega
  let E := c36.envAt k g st.data
  have V := vals (B := c36.toCut) (ret := (Host.addrOf (k + c36.ret)).toBitVec) h hR hb0
  have V7 : (Sym.load 7 0 8).eval E = BitVec.ofNat 64 a.be := V.1
  have V9 : (Sym.load 9 0 8).eval E = BitVec.ofNat 64 a.q := V.2.1
  have V10 : (Sym.load 10 0 8).eval E = BitVec.ofNat 64 a.n := V.2.2.1
  have V8 : (Sym.load 8 0 8).eval E = (a.src.map (·.1)).getD 0 := V.2.2.2.1
  have V32 : (Sym.load 1 32 8).eval E = a.bufPtr := V.2.2.2.2
  have h4 := g4_eq h hA.fixed
  have hstop : ∀ {i ret : Nat} {cs : List (SBool × Bool)} {S' : SState} {l : Label},
      run code (jumpTable code) [] i (pcut i ret).S = some [⟨cs, S', .call l ret⟩] →
      l ∈ stopEntries → ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      st'.pc = Host.addrOf (k + i) → Sy.reg .rsp = some (.ptr 4 8) →
      Eventually (step1 Host.exe) (After36 k S a m0) st' := fun hw hl _ _ hm hpc hrsp =>
    (su_stop hp hA (by rw [hR]; rfl) hm hw hl hpc hrsp).mono fun _ h => .inl h
  have eslab : BinOp.apply .mul .W64 ((Sym.load 10 0 8).eval E) ((Sym.load 9 0 8).eval E) =
      BitVec.ofNat 64 (a.q * a.n) := by
    rw [mul64, V10, V9, ← BitVec.ofNat_mul, Nat.mul_comm]
  have hqn : CmpOp.apply .eq .W64 (BinOp.apply .and .W64
      (BinOp.apply .mul .W64 ((Sym.load 10 0 8).eval E) ((Sym.load 9 0 8).eval E))
      (BinOp.apply .mul .W64 ((Sym.load 10 0 8).eval E) ((Sym.load 9 0 8).eval E)))
      (BitVec.ofNat 64 0) = false → 0 < a.q * a.n := fun hc => by
    rw [eslab, eq64, and64, BitVec.and_self] at hc
    exact pos_of_ne hc
  have h32 : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64
      ((Sym.load 7 0 8).eval E)
      (BinOp.apply .mul .W64 ((Sym.load 10 0 8).eval E) ((Sym.load 9 0 8).eval E)))
      (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true → a.q * a.n < 2 ^ 32 := fun hc => by
    rw [eslab] at hc
    exact lt32 (by omega) hc
  have hsrc0 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 8 0 8).eval E)
      ((Sym.load 8 0 8).eval E)) (BitVec.ofNat 64 0) = true → a.src = none := fun hc => by
    rw [eq64, and64, V8, BitVec.and_self] at hc
    exact src_none h (beq_iff_eq.mp hc)
  have hsrc1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 8 0 8).eval E)
      ((Sym.load 8 0 8).eval E)) (BitVec.ofNat 64 0) = false → srcS.eval E = srcB a := fun hc => by
    rw [eq64, and64, V8, BitVec.and_self] at hc
    obtain ⟨p, len, hs⟩ : ∃ p len, a.src = some (p, len) := by
      cases hq : a.src with
      | none => rw [hq] at hc; exact absurd hc (by decide)
      | some q => exact ⟨q.1, q.2, rfl⟩
    show BinOp.apply .add .W64 ((Sym.load 8 0 8).eval E) (BinOp.apply .mul .W64
      (BinOp.apply .mul .W64 (g 4) ((Sym.load 7 0 8).eval E)) (BitVec.ofNat 64 8)) = _
    rw [add64, mul64, mul64, V8, V7, h4, srcB, hs, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul,
      QuadArgs.start, Nat.mul_comm _ 8]
    rfl
  have hPS : ∀ (s : Sym) (d' : MachineData), QuadBase S a m0 d' → G11 a m0 (gOf (σ36 s) E) →
      s.eval E = srcB a → 0 < a.q * a.n → PS S a m0 (gOf (σ36 s) E) d' :=
    fun s d' hb' hG' hs hpos => ⟨⟨hb', hG'⟩, ⟨h29, h30, h31⟩, hs, V7, V9, V10, V32, hpos⟩
  have hlow : ∀ s : Sym, ∀ j < 29, gOf (σ36 s) E j = g j := fun s j hj =>
    gOf_below hj (by simp [σ36])
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w36
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => hstop wP1496 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP1496 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP1500 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, _, hpc⟩ => hstop wP1505 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP1500 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no source, 32 bits
    obtain ⟨c0, c1, c2, -⟩ := hc
    have hs := hsrc0 c2
    exact .done _ (.inr (.inr (to_su h hS hA hR hb0 hG hm hpc e36_102n (by decide) c36_102n rfl rfl rfl
      (hlow _) fun hb' hG' => ⟨hPS _ _ hb' hG' (by rw [srcB, hs]; rfl) (hqn c1), h32 c0⟩)))
  · -- no source, 64 bits
    obtain ⟨-, c1, c2, -⟩ := hc
    have hs := hsrc0 c2
    exact .done _ (.inr (.inl (to_su h hS hA hR hb0 hG hm hpc e36_78n (by decide) c36_78n rfl rfl rfl
      (hlow _) fun hb' hG' => hPS _ _ hb' hG' (by rw [srcB, hs]; rfl) (hqn c1))))
  · -- a source, 32 bits
    obtain ⟨c0, c1, -, c3, -⟩ := hc
    exact .done _ (.inr (.inr (to_su h hS hA hR hb0 hG hm hpc e36_102s (by decide) c36_102s rfl rfl rfl
      (hlow _) fun hb' hG' => ⟨hPS _ _ hb' hG' (hsrc1 c3) (hqn c1), h32 c0⟩)))
  · -- a source, 64 bits
    obtain ⟨-, c1, -, c3, -⟩ := hc
    exact .done _ (.inr (.inl (to_su h hS hA hR hb0 hG hm hpc e36_78s (by decide) c36_78s rfl rfl rfl
      (hlow _) fun hb' hG' => hPS _ _ hb' hG' (hsrc1 c3) (hqn c1))))

/-- The setup's facts with the ghosts changed only from `36` to `39` and memory changed only where
`QuadBase` allows. -/
theorem PS.congr {g g' : Nat → BitVec 64} {d d' : MachineData} (h : PS S a m0 g d)
    (hg : ∀ x, (x < 36 ∨ 39 < x) → g' x = g x) (hd : QuadBase S a m0 d') : PS S a m0 g' d' := by
  obtain ⟨⟨-, hG⟩, ⟨h29, h30, h31⟩, h35, h54, h55, h56, h57, hqn⟩ := h
  exact ⟨⟨hd, G11_of hG fun j hj => hg j (.inl (by omega))⟩,
    ⟨(hg 29 (by omega)).trans h29, (hg 30 (by omega)).trans h30, (hg 31 (by omega)).trans h31⟩,
    (hg 35 (by omega)).trans h35, (hg 54 (by omega)).trans h54, (hg 55 (by omega)).trans h55,
    (hg 56 (by omega)).trans h56, (hg 57 (by omega)).trans h57, hqn⟩

omit [Host] in
theorem low64_ne {v : Nat} (h0 : 0 < v) (hv : v < 2 ^ 64) : low .W64 (BitVec.ofNat 64 v) ≠ 0 := by
  intro h
  have := congrArg BitVec.toNat h
  simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hv] at this
  simp at this
  omega

omit [Host] in
theorem low32_ne {v : Nat} (h0 : 0 < v) (hv : v < 2 ^ 32) : low .W32 (BitVec.ofNat 64 v) ≠ 0 := by
  intro h
  have := congrArg BitVec.toNat h
  simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (by omega : v < 2 ^ 64), Nat.mod_eq_of_lt hv] at this
  simp at this
  omega

omit [Host] in
theorem low_zero (w : Width) : low w (0 : BitVec 64) = 0 := by
  simp [low]

/-- **A setup `div`**, from `A` to `B` (both with `R13`'s regions and the captures' aliases):
quotient and remainder in ghosts `i` and `j` from `36` to `39`. -/
theorem su_div (hp : Placed code k) (h : QuadPre S a m0) (hS : 800 ≤ S) {A B : Cut2} {wd : Width}
    (hwd : wd = .W32 ∨ wd = .W64) {r : Reg64} {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 48 (Out 680 S m0) NoH A Q g st)
    (hG : G11 a m0 g) (hb : QuadBase S a m0 st.data)
    (hBR : B.rs = rs13) (hBal : B.aliases = cellAl) (hBbd : B.bounds = bnds)
    (hdir : RunLayersClosure3.code[A.i]? = some (divDir wd r)) {i j : Nat} (hij : 36 ≤ i ∧ 36 ≤ j ∧ i ≠ j)
    (hfree : A.S.freeOf (pij i j) = true) (hbase : A.rs.all (fun q => !pij i j q.1) = true)
    (hBi : B.i = A.i + 1) (hedge : edgeOkF 18 [] A B 13 (divS A i j) [] = true)
    (hrdx : low wd (NativeRustcX64.reg st.data .rdx) = 0) (hr : low wd (NativeRustcX64.reg st.data r) ≠ 0)
    (hcov : A.dirty.all (covered [] [] A B) = true)
    (hPv : ∀ g', (∀ x, pij i j x = false → g' x = g x) → Q g' st.data)
    (hQ : ∀ (g' : Nat → BitVec 64) (d' : MachineData), QuadBase S a m0 d' →
      (∀ x, pij i j x = false → g' x = g x) → Q' g' d') :
    Eventually (step1 Host.exe) (fun st => ∃ g', At2 k m0 48 (Out 680 S m0) NoH B Q' g' st) st := by
  obtain ⟨-, -, hrdi, -, -, -, -, -, -⟩ := pre_parts h
  have hR' : ∀ g' : Nat → BitVec 64, (∀ x, pij i j x = false → g' x = g x) →
      B.regions g' = R13 a m0 := fun g' hg' => by
    have hlow : ∀ x < 29, g' x = g x := fun x hx => hg' x (by show (x == i || x == j) = false; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; omega)
    exact rs13_R hBR ((hlow 17 (by omega)).trans hA.fixed.base_eq)
      ((hlow 5 (by omega)).trans ((hA.fixed.regs .rdi).trans hrdi)) (G11_of hG hlow)
  refine div_step hwd hp hA hdir (by omega) hfree hbase (fun _ => rfl) hPv hBi hedge hrdx hr
    (fun _ _ => fresh2_none (by rw [hBR]; decide))
    (fun g' hg' d' _ hsame => by
      rw [hBal]
      exact cellAl_ok h (X := []) (by rw [hR' g' hg', List.append_nil]) fun x hx => (hsame x).trans (hb.2 x hx))
    (fun g' hg' d' => by rw [hBbd]; exact bnds_ok h hS (base_of (hR' g' hg') 4) (base_of (hR' g' hg') 3))
    hcov (fun _ _ h => h) fun d' hsame hdf => hQ _ _ ⟨hdf.trans hb.1, fun x hx => (hsame x).trans (hb.2 x hx)⟩
      fun x hx => gDiv_eq x hx

/-- A slab's words and `num_ntts`, at a setup cut: RCX and R14. -/
theorem slab_vals {A : Cut2} {g : Nat → BitVec 64} {st : MachineState}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 k m0 48 (Out 680 S m0) NoH A P g st)
    (hrcx : A.S.reg .rcx = some slabS) (hr14 : A.S.reg .r14 = some nS)
    (h55 : g 55 = BitVec.ofNat 64 a.q) (h56 : g 56 = BitVec.ofNat 64 a.n) :
    NativeRustcX64.reg st.data .rcx = BitVec.ofNat 64 (a.q * a.n) ∧
      NativeRustcX64.reg st.data .r14 = BitVec.ofNat 64 a.n := by
  constructor
  · rw [NativeRustcX64.reg, hA.m.regs .rcx slabS hrcx]
    show BinOp.apply .mul .W64 (g 56) (g 55) = _
    rw [mul64, h56, h55, ← BitVec.ofNat_mul, Nat.mul_comm]
  · rw [NativeRustcX64.reg, hA.m.regs .r14 nS hr14]
    exact h56

/-- RDX zero at a division's cut. -/
theorem rdx_zero {A : Cut2} {g : Nat → BitVec 64} {st : MachineState}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : At2 k m0 48 (Out 680 S m0) NoH A P g st)
    (h : A.S.reg .rdx = some (.lit 0)) (w : Width) : low w (NativeRustcX64.reg st.data .rdx) = 0 := by
  rw [NativeRustcX64.reg, hA.m.regs .rdx _ h]
  exact low_zero w

omit [Host] in
/-- The ghosts kept by a division into ghosts `36` to `39`. -/
theorem pij_low {g g' : Nat → BitVec 64} {i j : Nat} (hi : 36 ≤ i ∧ i ≤ 39) (hj : 36 ≤ j ∧ j ≤ 39)
    (hg : ∀ x, pij i j x = false → g' x = g x) : ∀ x, (x < 36 ∨ 39 < x) → g' x = g x :=
  fun x hx => hg x (by show (x == i || x == j) = false; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; omega)

/-- **The first division, 64-bit.** -/
theorem c78_step (hp : Placed code k) (h : QuadPre S a m0) (hS : 800 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out 680 S m0) NoH c78 (PS S a m0) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 48 (Out 680 S m0) NoH c79 (PS S a m0) g st) st := by
  obtain ⟨⟨hb0, hG⟩, -, -, -, h55, h56, -, hqn⟩ := hA.p
  obtain ⟨hbe, hbl, h8l, -⟩ := nums h
  obtain ⟨hrcx, -⟩ := slab_vals hA rfl rfl h55 h56
  exact su_div hp h hS (Or.inr rfl) hA hG hb0 rfl rfl rfl dir78 (by decide) (by decide) (by decide)
    rfl e78 (rdx_zero hA rfl _) (by rw [hrcx]; exact low64_ne hqn (by omega)) (by decide)
    (fun g' hg' => hA.p.congr (pij_low (by omega) (by omega) hg') hb0)
    fun g' d' hd hg' => hA.p.congr (pij_low (by omega) (by omega) hg') hd

/-- **The first division, 32-bit.** -/
theorem c102_step (hp : Placed code k) (h : QuadPre S a m0) (hS : 800 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out 680 S m0) NoH c102 (P102 S a m0) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 48 (Out 680 S m0) NoH c103 (PS S a m0) g st) st := by
  obtain ⟨⟨⟨hb0, hG⟩, -, -, -, h55, h56, -, hqn⟩, h32⟩ := hA.p
  obtain ⟨hrcx, -⟩ := slab_vals hA rfl rfl h55 h56
  exact su_div hp h hS (Or.inl rfl) hA hG hb0 rfl rfl rfl dir102 (by decide) (by decide) (by decide)
    rfl e102 (rdx_zero hA rfl _) (by rw [hrcx]; exact low32_ne hqn h32) (by decide)
    (fun g' hg' => ⟨hA.p.1.congr (pij_low (by omega) (by omega) hg') hb0, h32⟩)
    fun g' d' hd hg' => hA.p.1.congr (pij_low (by omega) (by omega) hg') hd

/-- **The second division, 64-bit.** -/
theorem c97_step (hp : Placed code k) (h : QuadPre S a m0) (hS : 800 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out 680 S m0) NoH c97 (PS S a m0) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 48 (Out 680 S m0) NoH c98 (PS S a m0) g st) st := by
  obtain ⟨⟨hb0, hG⟩, -, -, -, h55, h56, -, hqn⟩ := hA.p
  have hnw : a.n < 2 ^ 64 := (pre_nums h).2.2.2.2.2.2.1
  obtain ⟨-, hr14⟩ := slab_vals hA rfl rfl h55 h56
  exact su_div hp h hS (Or.inr rfl) hA hG hb0 rfl rfl rfl dir97 (by decide) (by decide) (by decide)
    rfl e97 (rdx_zero hA rfl _) (by rw [hr14]; exact low64_ne (Nat.pos_of_mul_pos_left hqn) hnw)
    (by decide)
    (fun g' hg' => hA.p.congr (pij_low (by omega) (by omega) hg') hb0)
    fun g' d' hd hg' => hA.p.congr (pij_low (by omega) (by omega) hg') hd

/-- **The second division, 32-bit.** -/
theorem c116_step (hp : Placed code k) (h : QuadPre S a m0) (hS : 800 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out 680 S m0) NoH c116 (P116 S a m0) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 48 (Out 680 S m0) NoH c117 (PS S a m0) g st) st := by
  obtain ⟨⟨⟨hb0, hG⟩, -, -, -, h55, h56, -, hqn⟩, h32⟩ := hA.p
  obtain ⟨-, hr14⟩ := slab_vals hA rfl rfl h55 h56
  exact su_div hp h hS (Or.inl rfl) hA hG hb0 rfl rfl rfl dir116 (by decide) (by decide) (by decide)
    rfl e116 (rdx_zero hA rfl _) (by rw [hr14]; exact low32_ne (Nat.pos_of_mul_pos_left hqn) h32)
    (by decide)
    (fun g' hg' => ⟨hA.p.1.congr (pij_low (by omega) (by omega) hg') hb0, h32⟩)
    fun g' d' hd hg' => hA.p.1.congr (pij_low (by omega) (by omega) hg') hd

/-- The cuts `c79`'s and `c103`'s walks reach. -/
def After79 (k S : Nat) (a : QuadArgs) (m0 : MachineData) (st : MachineState) : Prop :=
  AtStop st ∨ (∃ g, At2 k m0 48 (Out 680 S m0) NoH c97 (PS S a m0) g st) ∨
    (∃ g, At2 k m0 48 (Out 680 S m0) NoH c116 (P116 S a m0) g st)

omit [Host] in
/-- `num_ntts` below `2 ^ 32`, from the code's test of it and a slab's words. -/
theorem n32 {g : Nat → BitVec 64} (h56 : g 56 = BitVec.ofNat 64 a.n) (hnw : a.n < 2 ^ 64)
    (hc : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64
      (BinOp.apply .mul .W64 (g 56) (g 55)) (g 56)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true) :
    a.n < 2 ^ 32 := by
  rw [h56] at hc
  exact lt32 hnw hc

set_option maxHeartbeats 1000000 in
/-- **After the first division, 64-bit**: to the second. -/
theorem c79_step (hp : Placed code k) (h : QuadPre S a m0) (hS : 800 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out 680 S m0) NoH c79 (PS S a m0) g st) :
    Eventually (step1 Host.exe) (After79 k S a m0) st := by
  obtain ⟨⟨hb0, hG⟩, -, -, -, -, h56, -, -⟩ := hA.p
  obtain ⟨-, -, hrdi, -, -, -, -, -, -⟩ := pre_parts h
  have hR := rs13_R (B := c79.toCut) rfl hA.fixed.base_eq ((hA.fixed.regs .rdi).trans hrdi) hG
  have hnw : a.n < 2 ^ 64 := (pre_nums h).2.2.2.2.2.2.1
  have hstop : ∀ {i ret : Nat} {cs : List (SBool × Bool)} {S' : SState} {l : Label},
      run code (jumpTable code) [] i (pcut i ret).S = some [⟨cs, S', .call l ret⟩] →
      l ∈ stopEntries → ∀ {Sy : SState} {st' : MachineState}, Match (c79.envAt k g st.data) Sy st'.data →
      st'.pc = Host.addrOf (k + i) → Sy.reg .rsp = some (.ptr 4 8) →
      Eventually (step1 Host.exe) (After79 k S a m0) st' := fun hw hl _ _ hm hpc hrsp =>
    (su_stop hp hA (by rw [hR]; rfl) hm hw hl hpc hrsp).mono fun _ h => .inl h
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w79
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => hstop wP1486 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP109 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP1486 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP1486 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP1486 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP1486 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · obtain ⟨c0, -⟩ := hc
    exact .done _ (.inr (.inr (to_su h hS hA hR hb0 hG hm hpc e79_116 (by decide) c79_116 rfl rfl rfl
      (fun _ _ => rfl) fun hb' _ => ⟨hA.p.congr (fun _ _ => rfl) hb', n32 h56 hnw c0⟩)))
  · exact .done _ (.inr (.inl (to_su h hS hA hR hb0 hG hm hpc e79_97 (by decide) c79_97 rfl rfl rfl
      (fun _ _ => rfl) fun hb' _ => hA.p.congr (fun _ _ => rfl) hb')))

set_option maxHeartbeats 1000000 in
/-- **After the first division, 32-bit**: to the second. -/
theorem c103_step (hp : Placed code k) (h : QuadPre S a m0) (hS : 800 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out 680 S m0) NoH c103 (PS S a m0) g st) :
    Eventually (step1 Host.exe) (After79 k S a m0) st := by
  obtain ⟨⟨hb0, hG⟩, -, -, -, -, h56, -, -⟩ := hA.p
  obtain ⟨-, -, hrdi, -, -, -, -, -, -⟩ := pre_parts h
  have hR := rs13_R (B := c103.toCut) rfl hA.fixed.base_eq ((hA.fixed.regs .rdi).trans hrdi) hG
  have hnw : a.n < 2 ^ 64 := (pre_nums h).2.2.2.2.2.2.1
  have hstop : ∀ {i ret : Nat} {cs : List (SBool × Bool)} {S' : SState} {l : Label},
      run code (jumpTable code) [] i (pcut i ret).S = some [⟨cs, S', .call l ret⟩] →
      l ∈ stopEntries → ∀ {Sy : SState} {st' : MachineState}, Match (c103.envAt k g st.data) Sy st'.data →
      st'.pc = Host.addrOf (k + i) → Sy.reg .rsp = some (.ptr 4 8) →
      Eventually (step1 Host.exe) (After79 k S a m0) st' := fun hw hl _ _ hm hpc hrsp =>
    (su_stop hp hA (by rw [hR]; rfl) hm hw hl hpc hrsp).mono fun _ h => .inl h
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w103
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => hstop wP1486 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP1486 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP1486 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP1486 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_,
    fun st' ⟨hm, _, hpc⟩ => hstop wP1486 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP109 (by simp [stopEntries]) hm hpc (by decide), trivial⟩
  · obtain ⟨c0, -⟩ := hc
    exact .done _ (.inr (.inr (to_su h hS hA hR hb0 hG hm hpc e103_116 (by decide) c103_116 rfl rfl
      rfl (fun _ _ => rfl) fun hb' _ => ⟨hA.p.congr (fun _ _ => rfl) hb', n32 h56 hnw c0⟩)))
  · exact .done _ (.inr (.inl (to_su h hS hA hR hb0 hG hm hpc e103_97 (by decide) c103_97 rfl rfl rfl
      (fun _ _ => rfl) fun hb' _ => hA.p.congr (fun _ _ => rfl) hb')))

/-- **After the second division, 64-bit**: on to `c117`. -/
theorem c98_step (hp : Placed code k) (h : QuadPre S a m0) (hS : 800 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out 680 S m0) NoH c98 (PS S a m0) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 48 (Out 680 S m0) NoH c117 (PS S a m0) g st) st := by
  obtain ⟨⟨hb0, hG⟩, -⟩ := hA.p
  obtain ⟨-, -, hrdi, -, -, -, -, -, -⟩ := pre_parts h
  have hR := rs13_R (B := c98.toCut) rfl hA.fixed.base_eq ((hA.fixed.regs .rdi).trans hrdi) hG
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w98 ⟨trivial, trivial⟩ ?_
  exact ⟨fun st' ⟨hm, _, hpc⟩ => .done _ (to_su h hS hA hR hb0 hG hm hpc e98_117 (by decide) c98_117
    rfl rfl rfl (fun _ _ => rfl) fun hb' _ => hA.p.congr (fun _ _ => rfl) hb'), trivial⟩

/-! ## To the loop -/

/-- At the loop's head from the setup: group `0` next. -/
def P193S (S : Nat) (a : QuadArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  QL S a m0 g d ∧ 0 < a.q ∧ GrpG a m0 g d 0

/-- At the return's block from the setup: no group. -/
def P1431S (S : Nat) (a : QuadArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  P11 S a m0 g d ∧ a.q = 0

/-- The source's block is not `0`. -/
theorem srcB_ne (h : QuadPre S a m0) {p : BitVec 64} {len : Nat} (hs : a.src = some (p, len))
    (hqn : 0 < a.q * a.n) : srcB a ≠ 0 := by
  obtain ⟨hp0, hnw, hlen, -⟩ := src_some h hs
  obtain ⟨hbe, hbl, h8l, -⟩ := nums h
  unfold NoWrap at hnw
  have hst : 8 * a.start + 8 ≤ 8 * len := by unfold QuadArgs.start; omega
  have hp' : 0 < p.toNat := by
    rcases Nat.eq_zero_or_pos p.toNat with h0 | h0
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) hp0
    · exact h0
  intro h0
  have := congrArg BitVec.toNat h0
  rw [srcB, hs] at this
  simp only [Option.map_some, Option.getD_some] at this
  rw [toNat_add_ofNat _ _ (by omega)] at this
  simp at this
  omega

/-- `x` plus `s` slabs, in words. -/
theorem eval_plus {E : Env} (hs8 : slab8.eval E = BitVec.ofNat 64 (8 * (a.q * a.n))) (x : Sym) :
    ∀ s, (plusSlabs x s).eval E = x.eval E + BitVec.ofNat 64 (8 * (s * (a.q * a.n)))
  | 0 => by simp [plusSlabs]
  | s + 1 => by
    show BinOp.apply .add .W64 ((plusSlabs x s).eval E) (slab8.eval E) = _
    rw [add64, eval_plus hs8 x s, hs8, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 8 * (s * (a.q * a.n)) + 8 * (a.q * a.n) = 8 * ((s + 1) * (a.q * a.n)) by
        rw [Nat.add_mul, Nat.one_mul]; omega]

omit [Host] in
theorem qrow_zero (a : QuadArgs) (s : Nat) :
    qrow a s 0 = a.blk + BitVec.ofNat 64 (8 * (s * (a.q * a.n))) := by
  rw [qrow, Nat.add_zero, Nat.mul_assoc]

omit [Host] in
theorem srow_zero (a : QuadArgs) (p : BitVec 64) (s : Nat) :
    srow a p s 0 = p + BitVec.ofNat 64 (8 * a.start) + BitVec.ofNat 64 (8 * (s * (a.q * a.n))) := by
  rw [srow, Nat.add_zero, Nat.mul_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

/-- The cuts `c117`'s walk reaches. -/
def After117 (k S : Nat) (a : QuadArgs) (m0 : MachineData) (st : MachineState) : Prop :=
  (∃ g, At2 k m0 48 (Out 680 S m0) NoH c193 (P193S S a m0) g st) ∨
    (∃ g, At2 k m0 48 (Out 680 S m0) NoH c1431 (P1431S S a m0) g st)

set_option maxHeartbeats 1000000 in
/-- **After the second division**: the rows of group `0`, to the loop's head, or with no group to
the return's block. -/
theorem c117_step (hp : Placed code k) (h : QuadPre S a m0) (hS : 800 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out 680 S m0) NoH c117 (PS S a m0) g st) :
    Eventually (step1 Host.exe) (After117 k S a m0) st := by
  obtain ⟨⟨hb0, hG⟩, ⟨h29, h30, h31⟩, h35, h54, h55, h56, h57, hqn⟩ := hA.p
  obtain ⟨-, -, hrdi, -, -, -, -, -, -⟩ := pre_parts h
  have hR := rs13_R (B := c117.toCut) rfl hA.fixed.base_eq ((hA.fixed.regs .rdi).trans hrdi) hG
  obtain ⟨hbe, hbl, h8l, hbw⟩ := nums h
  have hqw : a.q < 2 ^ 64 := (pre_nums h).2.2.2.2.2.1
  let E := c117.envAt k g st.data
  have h4 := g4_eq h hA.fixed
  have hs8 : slab8.eval E = BitVec.ofNat 64 (8 * (a.q * a.n)) := by
    show BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (g 56) (g 55)) (BitVec.ofNat 64 8) = _
    rw [mul64, mul64, h56, h55, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul, Nat.mul_comm, Nat.mul_comm a.n]
  have eblk : blkS.eval E = a.blk := by
    show BinOp.apply .add .W64 (g 57) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (g 4) (g 54))
      (BitVec.ofNat 64 8)) = a.blk
    rw [add64, mul64, mul64, h57, h4, h54, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul, QuadArgs.blk,
      QuadArgs.start, Nat.mul_comm _ 8]
  have hrows : ∀ s, (plusSlabs blkS s).eval E = qrow a s 0 := fun s => by
    rw [eval_plus hs8, eblk, qrow_zero]
  have hlow : ∀ j < 29, gOf σ193 E j = g j := fun j hj => gOf_below hj (by simp [σ193])
  have hn0 : 0 < a.n := Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hqn; omega
  have hq0 : CmpOp.apply .eq .W64 (g 55) (BitVec.ofNat 64 0) = true → a.q = 0 := fun hc => by
    rw [eq64, h55] at hc
    exact ofNat_eq_zero hqw hc
  have hq1 : CmpOp.apply .eq .W64 (g 55) (BitVec.ofNat 64 0) = false → 0 < a.q := fun hc => by
    rw [eq64, h55] at hc
    exact pos_of_ne hc
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w117
    ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · obtain ⟨c0, -⟩ := hc
    exact .done _ (.inr (to_su h hS hA hR hb0 hG hm hpc e117_1431n (by decide) c117_1431 rfl rfl rfl
      (fun _ _ => rfl) fun hb' hG' => ⟨⟨hb', hG'⟩, hq0 c0⟩))
  · -- no source
    obtain ⟨c0, c1, -⟩ := hc
    have c1' : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 35) (g 35)) (BitVec.ofNat 64 0) = true := c1
    rw [eq64, and64, BitVec.and_self, h35] at c1'
    have hs : a.src = none := by
      cases hq : a.src with
      | none => rfl
      | some q => exact absurd (beq_iff_eq.mp c1') (srcB_ne h hq hqn)
    refine .done _ (.inl (to_su h hS hA hR hb0 hG hm hpc e117_193n (by decide) c117_193 rfl rfl rfl
      hlow fun hb' hG' => ⟨⟨⟨hb', hG'⟩, ⟨h29, h30, h31⟩, h55, h56, hn0⟩, hq1 c0, rfl, hrows 0, hrows 1,
        hrows 2, hrows 3,
        ?_⟩))
    rw [hs]
    show g 35 = 0
    rw [h35, srcB, hs]
    rfl
  · -- a source
    obtain ⟨c0, c1, -⟩ := hc
    have c0' : (!CmpOp.apply .eq .W64 (g 55) (BitVec.ofNat 64 0)) = true := c0
    have c1' : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 35) (g 35)) (BitVec.ofNat 64 0) = false := c1
    rw [eq64, and64, BitVec.and_self, h35] at c1'
    obtain ⟨p, len, hs⟩ : ∃ p len, a.src = some (p, len) := by
      cases hq : a.src with
      | none => rw [srcB, hq] at c1'; simp at c1'
      | some q => exact ⟨q.1, q.2, rfl⟩
    have hsB : srcB a = p + BitVec.ofNat 64 (8 * a.start) := by rw [srcB, hs]; rfl
    have hq : 0 < a.q := hq1 (by simpa using c0')
    have hR4 : (c117.envAt k g st.data).regions[4]? = some (fBase 680 m0, 680) := by
      show (c117.regions g)[4]? = _
      rw [hR]
      rfl
    refine .done _ (.inl (to_su h hS hA hR hb0 hG hm hpc e117_193s (by decide) c117_193 rfl rfl rfl
      hlow fun hb' hG' => ⟨⟨⟨hb', hG'⟩, ⟨h29, h30, h31⟩, h55, h56, hn0⟩, hq, rfl, hrows 0, hrows 1,
        hrows 2, hrows 3,
        ?_⟩))
    rw [hs]
    refine ⟨?_, fun s h1 h4 => ?_⟩
    · show g 35 = _
      rw [h35, hsB, srow_zero, Nat.zero_mul, Nat.mul_zero, BitVec.add_zero]
    · rw [word_write hm hR4 (o := 584 + 8 * s) (by omega) (w117_src s h1 h4), eval_plus hs8,
        show (Sym.var 35).eval E = g 35 from rfl, h35, hsB, srow_zero]
  · obtain ⟨c0, -⟩ := hc
    have c0' : (!CmpOp.apply .eq .W64 (g 55) (BitVec.ofNat 64 0)) = false := c0
    exact .done _ (.inr (to_su h hS hA hR hb0 hG hm hpc e117_1431s (by decide) c117_1431 rfl rfl rfl
      (fun _ _ => rfl) fun hb' hG' => ⟨⟨hb', hG'⟩, hq0 (by simpa using c0')⟩))

/-- From the setup on: the closure's ends, the loop's head or the return's block, the block outer
memory and the heap. -/
def AfterSu (k S : Nat) (a : QuadArgs) (m0 : MachineData) (st : MachineState) : Prop :=
  Fin S a m0 st ∨ (∃ g, At2 k m0 48 (OutB S a m0) (HB a) c193 (P193 S a m0) g st) ∨
    (∃ g, At2 k m0 48 (OutB S a m0) (HB a) c1431 (P1431 S a m0) g st)

/-- **Into the loop**: `c193` or `c1431` with the block as at the entry. -/
theorem to_loop (h : QuadPre S a m0) (hS : 800 ≤ S) {st : MachineState} :
    After117 k S a m0 st → AfterSu k S a m0 st := by
  obtain ⟨-, -, hrdi, -, -, -, -, -, -⟩ := pre_parts h
  rintro (⟨g, hA⟩ | ⟨g, hA⟩)
  · exact .inr (.inl ⟨g, At2.toB h hS hA
      (rs13_R (B := c193.toCut) rfl hA.fixed.base_eq ((hA.fixed.regs .rdi).trans hrdi) hA.p.1.1.2) rfl
      fun ⟨hq, hq0, hgrp⟩ hrows => ⟨hq, 0, hq0, hgrp, hrows⟩⟩)
  · exact .inr (.inr ⟨g, At2.toB h hS hA
      (rs13_R (B := c1431.toCut) rfl hA.fixed.base_eq ((hA.fixed.regs .rdi).trans hrdi) hA.p.1.2) rfl
      fun ⟨hP, hq0⟩ _ => ⟨hP, QRows.of_empty (.inl hq0)⟩⟩)

/-- **From `c36` to the loop.** -/
theorem setup_step (hp : Placed code k) (h : QuadPre S a m0) (hS : 800 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out 680 S m0) NoH c36 (P36 S a m0) g st) :
    Eventually (step1 Host.exe) (AfterSu k S a m0) st := by
  have h117 : ∀ {st2 : MachineState}, (∃ g, At2 k m0 48 (Out 680 S m0) NoH c117 (PS S a m0) g st2) →
      Eventually (step1 Host.exe) (AfterSu k S a m0) st2 := fun ⟨_, hA2⟩ =>
    (c117_step hp h hS hA2).mono fun _ h' => to_loop h hS h'
  have h79 : ∀ {st2 : MachineState}, After79 k S a m0 st2 →
      Eventually (step1 Host.exe) (AfterSu k S a m0) st2 := fun h' => match h' with
    | .inl hs => .done _ (.inl (.inr hs))
    | .inr (.inl ⟨_, hA2⟩) => (c97_step hp h hS hA2).bind fun _ ⟨_, hA3⟩ =>
      (c98_step hp h hS hA3).bind fun _ h4 => h117 h4
    | .inr (.inr ⟨_, hA2⟩) => (c116_step hp h hS hA2).bind fun _ h3 => h117 h3
  refine (c36_step hp h hS hA).bind fun _ h1 => ?_
  rcases h1 with hs | ⟨_, hA1⟩ | ⟨_, hA1⟩
  · exact .done _ (.inl (.inr hs))
  · exact (c78_step hp h hS hA1).bind fun _ ⟨_, hA2⟩ => (c79_step hp h hS hA2).bind fun _ h' => h79 h'
  · exact (c102_step hp h hS hA1).bind fun _ ⟨_, hA2⟩ => (c103_step hp h hS hA2).bind fun _ h' => h79 h'

end

end

end ProverAsm.Commit.X64.RunLayers.Quad
