module

public import ProverAsm.Commit.X64.RunLayers.Quad.Twiddle
public meta import ProverAsm.Commit.X64.RunLayers.Quad.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure3

/-!
# The radix-4 closure: its three twiddles

The walks from `c11`, `c24` and `c30` each end in a call to `twiddle` (`tw_call`): with the block's
index `gb` (`gbS`, in R14 from `c24` on), `twiddle(layer, gb)` to `c24`, `twiddle(layer + 1, 2 gb)`
to `c30`, `twiddle(layer + 1, 2 gb + 1)` to `c36`.
-/

namespace ProverAsm.Commit.X64.RunLayers.Quad

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Commit.X64 (twiddleLabel TwiddlePre TwiddlePost TwiddleSpec OffStack nttRegions twiddleStack twiddleTables
  layersShuffleBytes reduceShuffleBytes)
open ProverAsm.Statement (TableAt TablesAt tableAlign)
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit
open ProverX64V3Clmul.Ntt.RunLayersClosure3

set_option Elab.async false

@[expose] public section

sym_walk w11 := run code (jumpTable code) cuts c11.i c11.S
sym_walk w24 := run code (jumpTable code) cuts c24.i c24.S
sym_walk w30 := run code (jumpTable code) cuts c30.i c30.S

section
variable [Host] {k S : Nat} {a : QuadArgs} {m0 : MachineData}

/-- At `c24`: `self`, the block's index and `&layer` in ghosts `32` to `34`, the first twiddle in `29`. -/
def P24 (S : Nat) (a : QuadArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P11 S a m0 g d ∧ g 32 = a.self ∧ g 33 = BitVec.ofNat 64 a.gb ∧ g 34 = a.pLayer ∧
    g 29 = (twiddleOf a.N a.layer a.gb).lane.toBitVec

/-- At `c30`: the second in ghost `30`. -/
def P30 (S : Nat) (a : QuadArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P24 S a m0 g d ∧ g 30 = (twiddleOf a.N (a.layer + 1) (2 * a.gb)).lane.toBitVec

/-- At `c36`: the third in ghost `31`. -/
def P36 (S : Nat) (a : QuadArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P30 S a m0 g d ∧ g 31 = (twiddleOf a.N (a.layer + 1) (2 * a.gb + 1)).lane.toBitVec

/-- The edge to `c24`: `self`, the block's index and `&layer`, before the call. -/
def σ24 : List (Nat × Sym) := [(32, .load 1 8 8), (33, gbS), (34, .load 1 16 8)]

omit [Host] in
theorem e11 : callOk2 σ24 [(.rax, 29)] [] c11 c24 13 w11.S0 [(4, 0, 680)] [] [] = true := by
  decide +kernel
omit [Host] in
theorem e24 : callOk2 [] [(.rax, 30)] [] c24 c30 13 w24.S0 [(4, 0, 680)] [] [] = true := by
  decide +kernel
omit [Host] in
theorem e30 : callOk2 [] [(.rax, 31)] [] c30 c36 13 w30.S0 [(4, 0, 680)] [] [] = true := by
  decide +kernel
omit [Host] in
theorem c11c : (c11.dirty ++ [(4, 0, 680)] ++ []).all (covered σ24 (exOf [(.rax, 29)] []) c11 c24) =
    true := by decide
omit [Host] in
theorem c24c : (c24.dirty ++ [(4, 0, 680)] ++ []).all (covered [] (exOf [(.rax, 30)] []) c24 c30) =
    true := by decide
omit [Host] in
theorem c30c : (c30.dirty ++ [(4, 0, 680)] ++ []).all (covered [] (exOf [(.rax, 31)] []) c30 c36) =
    true := by decide

omit [Host] in
/-- The leaves' registers at the calls. -/
theorem w_regs : w11.S0.reg .rsp = some (.ptr 4 0) ∧ w11.S0.reg .rdi = some (.load 1 8 8) ∧
    w11.S0.reg .rsi = some (.load 5 0 8) ∧ w11.S0.reg .rdx = some gbS ∧
    w24.S0.reg .rsp = some (.ptr 4 0) ∧ w24.S0.reg .rdi = some (.var 32) ∧
    w24.S0.reg .rsi = some (.bin .add .W64 (.load 5 0 8) (.lit 1)) ∧
    w24.S0.reg .rdx = some (.bin .add .W64 (.var 33) (.var 33)) ∧
    w30.S0.reg .rsp = some (.ptr 4 0) ∧ w30.S0.reg .rdi = some (.var 32) ∧
    w30.S0.reg .rsi = some (.bin .add .W64 (.load 5 0 8) (.lit 1)) ∧
    w30.S0.reg .rdx = some (.bin .add .W64 (.bin .mul .W64 (.var 33) (.lit 2)) (.lit 1)) := by
  decide

/-- The values the calls read, at a cut with `R13`'s regions whose ghost `4` is `b`: `self`,
`layer`, the block's index. -/
theorem call_vals (h : QuadPre S a m0) {B : Cut2} {g : Nat → BitVec 64} {d : MachineData}
    (hR : B.regions g = R13 a m0) (hb : QuadBase S a m0 d)
    (h4 : g 4 = BitVec.ofNat 64 a.b) :
    (Sym.load 1 8 8).eval (B.envAt k g d) = a.self ∧
      (Sym.load 5 0 8).eval (B.envAt k g d) = BitVec.ofNat 64 a.layer ∧
      gbS.eval (B.envAt k g d) = BitVec.ofNat 64 a.gb ∧ a.gb < 2 ^ a.layer ∧ a.layer + 1 < a.N ∧
      a.N ≤ 63 := by
  obtain ⟨hN, hlN, hblk, hwsub, hwnb, -, -, -, -⟩ := pre_nums h
  have hlt' : 2 ^ a.layer ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  have hsrc0 : ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x := fun x => by simp
  have hlt : 2 ^ a.layer ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨load_cell h hR hb (x := (a.env, 72)) (by simp [offs]) rfl (by omega) (by simp [QuadArgs.cells]),
    load_cell h hR hb (x := (a.pLayer, 8)) (by simp [offs]) rfl (by omega)
      (by rw [hsrc0]; simp [QuadArgs.cells]), ?_, hblk, hlN, hN⟩
  have vsub : (Sym.load 11 0 8).eval (B.envAt k g d) = BitVec.ofNat 64 a.sub :=
    load_cell h hR hb (x := (a.pSub, 8)) (by simp [offs]) rfl (by omega) (by rw [hsrc0]; simp [QuadArgs.cells])
  have vnb : (Sym.load 12 0 8).eval (B.envAt k g d) = BitVec.ofNat 64 a.nb :=
    load_cell h hR hb (x := (a.pNb, 8)) (by simp [offs]) rfl (by omega) (by rw [hsrc0]; simp [QuadArgs.cells])
  show BinOp.apply .add .W64 (g 4) (BinOp.apply .mul .W64 ((Sym.load 12 0 8).eval (B.envAt k g d))
    ((Sym.load 11 0 8).eval (B.envAt k g d))) = _
  rw [vnb, vsub, h4]
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq]
  apply BitVec.eq_of_toNat_eq
  have hg : a.sub * a.nb + a.b < 2 ^ 64 := by
    have : a.sub * a.nb + a.b < 2 ^ a.layer := hblk
    omega
  rw [blockIdx _ _ _ hg (by omega) hwnb hwsub, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt hg).symm

/-- Ghost `4` is `b`, at any cut. -/
theorem g4_eq (h : QuadPre S a m0) {fsz : Nat} {g : Nat → BitVec 64} (hf : Fixed m0 fsz g) :
    g 4 = BitVec.ofNat 64 a.b := by
  obtain ⟨-, -, -, hrsi, -⟩ := pre_parts h
  rw [show (4 : Nat) = Reg64.rsi.idx from rfl, hf.regs]
  exact BitVec.eq_of_toNat_eq (by
    rw [← hrsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (NativeRustcX64.reg m0 .rsi).isLt])

omit [Host] in
/-- `x + x`, `2x` and `2x + 1` of a word below `2 ^ 62`, in numbers. -/
theorem dbl_vals {x : Nat} (hx : x < 2 ^ 62) :
    (BinOp.apply .add .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 x)).toNat = 2 * x ∧
      (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 2))
        (BitVec.ofNat 64 1)).toNat = 2 * x + 1 := by
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq]
  constructor
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (show 2 < 2 ^ 64 by decide),
      Nat.mod_eq_of_lt (show 1 < 2 ^ 64 by decide), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega

omit [Host] in
/-- `layer + 1`, read from `layer`'s word, in numbers. -/
theorem layer1 {x : BitVec 64} {L : Nat} (hx : x = BitVec.ofNat 64 L) (hL : L + 1 < 2 ^ 64) :
    (BinOp.apply .add .W64 x (BitVec.ofNat 64 1)).toNat = L + 1 := by
  rw [hx]
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq]
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL]

set_option maxHeartbeats 1000000 in
/-- **The first call to `twiddle`**, from `c11` to `c24`. -/
theorem c11_step (hp : Placed code k) (htw : TwiddleSpec) (h : QuadPre S a m0) (hS : 800 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out 680 S m0) NoH c11 (P11 S a m0) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 48 (Out 680 S m0) NoH c24 (P24 S a m0) g st)
      st := by
  obtain ⟨-, -, hrdi, -, -, -, -, -, -⟩ := pre_parts h
  obtain ⟨hb0, hG⟩ := hA.p
  have hR := rs13_R (B := c11.toCut) rfl hA.fixed.base_eq ((hA.fixed.regs .rdi).trans hrdi) hG
  obtain ⟨vself, vlayer, vgb, hgb, hlN, hN⟩ := call_vals (k := k) h hR hb0 (g4_eq h hA.fixed)
  have hwl : a.layer < 2 ^ 64 := by omega
  obtain ⟨rrsp, rrdi, rrsi, rrdx, -⟩ := w_regs
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w11 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have v34 : (Sym.load 1 16 8).eval (c11.envAt k g st.data) = a.pLayer :=
    load_cell h hR hb0 (r := 1) (x := (a.env, 72)) (by simp [offs]) rfl (by omega) (by simp [QuadArgs.cells])
  refine tw_call (B := c24) htw h hS hA hb0 hG rfl hm hpc rfl rfl rfl (j := 29) (by omega) (by decide) e11
    c11c v34 (by decide) rrsp (by rw [NativeRustcX64.reg, hm.regs _ _ rrdi]; exact vself)
    (by rw [NativeRustcX64.reg, hm.regs _ _ rrsi]; rw [vlayer]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwl])
    (by
      rw [NativeRustcX64.reg, hm.regs _ _ rrdx]; rw [vgb]
      rw [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hgb (Nat.pow_le_pow_right (by decide) (by omega)))])
    (by omega) hgb fun d2 g2 hb2 hG2 hne h29 =>
      ⟨⟨hb2, hG2⟩, (hne 32 (by decide)).trans vself, (hne 33 (by decide)).trans vgb,
        (hne 34 (by decide)).trans v34, h29⟩

set_option maxHeartbeats 1000000 in
/-- **The second call to `twiddle`**, from `c24` to `c30`. -/
theorem c24_step (hp : Placed code k) (htw : TwiddleSpec) (h : QuadPre S a m0) (hS : 800 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out 680 S m0) NoH c24 (P24 S a m0) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 48 (Out 680 S m0) NoH c30 (P30 S a m0) g st)
      st := by
  obtain ⟨-, -, hrdi, -, -, -, -, -, -⟩ := pre_parts h
  obtain ⟨⟨hb0, hG⟩, h32, h33, h34, h29⟩ := hA.p
  have hR := rs13_R (B := c24.toCut) rfl hA.fixed.base_eq ((hA.fixed.regs .rdi).trans hrdi) hG
  obtain ⟨-, vlayer, -, hgb, hlN, hN⟩ := call_vals (k := k) h hR hb0 (g4_eq h hA.fixed)
  have hlt : 2 ^ a.layer ≤ 2 ^ 61 := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨-, -, -, -, rrsp, rrdi, rrsi, rrdx, -⟩ := w_regs
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w24 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine tw_call (B := c30) htw h hS hA hb0 hG rfl hm hpc rfl rfl rfl (j := 30) (by omega) (by decide) e24 c24c h34 (by decide)
    rrsp (by rw [NativeRustcX64.reg, hm.regs _ _ rrdi]; exact h32) (L := a.layer + 1)
    (by rw [NativeRustcX64.reg, hm.regs _ _ rrsi]; exact layer1 vlayer (by omega))
    (by
      rw [NativeRustcX64.reg, hm.regs _ _ rrdx]
      show (BinOp.apply .add .W64 (g 33) (g 33)).toNat = _
      rw [h33]
      exact (dbl_vals (by omega)).1)
    hlN (by rw [Nat.pow_succ]; omega) fun d2 g2 hb2 hG2 hne h30 =>
      ⟨⟨⟨hb2, hG2⟩, (hne 32 (by decide)).trans h32, (hne 33 (by decide)).trans h33,
        (hne 34 (by decide)).trans h34, (hne 29 (by decide)).trans h29⟩, h30⟩

set_option maxHeartbeats 1000000 in
/-- **The third call to `twiddle`**, from `c30` to `c36`. -/
theorem c30_step (hp : Placed code k) (htw : TwiddleSpec) (h : QuadPre S a m0) (hS : 800 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out 680 S m0) NoH c30 (P30 S a m0) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 48 (Out 680 S m0) NoH c36 (P36 S a m0) g st)
      st := by
  obtain ⟨-, -, hrdi, -, -, -, -, -, -⟩ := pre_parts h
  obtain ⟨⟨⟨hb0, hG⟩, h32, h33, h34, h29⟩, h30⟩ := hA.p
  have hR := rs13_R (B := c30.toCut) rfl hA.fixed.base_eq ((hA.fixed.regs .rdi).trans hrdi) hG
  obtain ⟨-, vlayer, -, hgb, hlN, hN⟩ := call_vals (k := k) h hR hb0 (g4_eq h hA.fixed)
  have hlt : 2 ^ a.layer ≤ 2 ^ 61 := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨-, -, -, -, -, -, -, -, rrsp, rrdi, rrsi, rrdx⟩ := w_regs
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w30 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine tw_call (B := c36) htw h hS hA hb0 hG rfl hm hpc rfl rfl rfl (j := 31) (by omega) (by decide) e30 c30c h34 (by decide)
    rrsp (by rw [NativeRustcX64.reg, hm.regs _ _ rrdi]; exact h32) (L := a.layer + 1)
    (by rw [NativeRustcX64.reg, hm.regs _ _ rrsi]; exact layer1 vlayer (by omega))
    (by
      rw [NativeRustcX64.reg, hm.regs _ _ rrdx]
      show (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (g 33) (BitVec.ofNat 64 2))
        (BitVec.ofNat 64 1)).toNat = _
      rw [h33]
      exact (dbl_vals (by omega)).2)
    hlN (by rw [Nat.pow_succ]; omega) fun d2 g2 hb2 hG2 hne h31 =>
      ⟨⟨⟨⟨hb2, hG2⟩, (hne 32 (by decide)).trans h32, (hne 33 (by decide)).trans h33,
        (hne 34 (by decide)).trans h34, (hne 29 (by decide)).trans h29⟩, (hne 30 (by decide)).trans h30⟩,
        h31⟩

end

end

end ProverAsm.Commit.X64.RunLayers.Quad
