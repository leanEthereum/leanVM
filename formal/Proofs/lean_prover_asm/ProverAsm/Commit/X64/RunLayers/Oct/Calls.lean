module

public import ProverAsm.Commit.X64.RunLayers.Oct.Twiddle
public import ProverAsm.Commit.X64.RunLayers.Oct.Stop
public import ProverAsm.Heavy
public import ProverAsm.Commit.X64.RunLayers.Lone.AddKit
public import NativeRustcX64.Hasher.Bytes
public meta import ProverAsm.Commit.X64.RunLayers.Oct.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2

/-!
# The radix-8 closure: its three twiddles

The walks from `c11`, `c66` and `c71` each end in a call to `twiddle` (`tw_call`): with the block's
index `gb` (`gbS`, in R14 from `c66` on), `twiddle(layer, gb)` to `c66`, `twiddle(layer + 1, 2 gb)`
to `c71`, `twiddle(layer + 2, 4 gb)` to `c78`.

Before the first call the code also computes where `radix8`'s two rows of the table's evaluations
start, rows `i = N - layer - 2` and `i' = N - layer - 3` at `i · N - i (i - 1) / 2` (`rowOff`), and
their lengths `N - i` and `N - i'`; `RowG` keeps them, as numbers, for the reads after the calls.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Commit.X64 (twiddleLabel TwiddlePre TwiddlePost TwiddleSpec OffStack nttRegions twiddleStack twiddleTables
  layersShuffleBytes reduceShuffleBytes)
open ProverAsm.Statement (TableAt TablesAt tableAlign)
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit
open ProverX64V3Clmul.Ntt.RunLayersClosure2

set_option Elab.async false

@[expose] public section

sym_walk w11 := run code (jumpTable code) cuts c11.i c11.S
sym_walk w66 := run code (jumpTable code) cuts c66.i c66.S
sym_walk w71 := run code (jumpTable code) cuts c71.i c71.S

/-! ## The rows `radix8` reads -/

/-- Row `x`'s first word in the evaluations of `standard(n)`: the rows before it, `n - j` words
each. -/
def rowOff (n x : Nat) : Nat := x * n - x * (x - 1) / 2

/-- `iS`, `i'S` and `rowOffS` on words. -/
def iB (n l : BitVec 64) : BitVec 64 :=
  BinOp.apply .add .W64 (BinOp.apply .sub .W64 n l) (BitVec.ofNat 64 18446744073709551614)
def i'B (n l : BitVec 64) : BitVec 64 :=
  BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551613) (BinOp.apply .sub .W64 n l)
def rowOffB (x n : BitVec 64) : BitVec 64 :=
  BinOp.apply .sub .W64 (BinOp.apply .mul .W64 x n)
    (BinOp.apply .shr .W64 (BinOp.apply .mul .W64
      (if !(CmpOp.apply .ult .W64 x (BitVec.ofNat 64 1)) then BinOp.apply .sub .W64 x (BitVec.ofNat 64 1)
        else BitVec.ofNat 64 0) x) (BitVec.ofNat 64 1))

theorem eval_rowOff_i [Kraken.Labels] (E : Env) :
    (rowOffS iS).eval E = rowOffB (iB (nS.eval E) (layS.eval E)) (nS.eval E) := rfl
theorem eval_rowOff_i' [Kraken.Labels] (E : Env) :
    (rowOffS i'S).eval E = rowOffB (i'B (nS.eval E) (layS.eval E)) (nS.eval E) := rfl
theorem eval_len_i [Kraken.Labels] (E : Env) :
    (Sym.bin .sub .W64 nS iS).eval E = BinOp.apply .sub .W64 (nS.eval E) (iB (nS.eval E) (layS.eval E)) :=
  rfl
theorem eval_len_i' [Kraken.Labels] (E : Env) :
    (Sym.bin .sub .W64 nS i'S).eval E =
      BinOp.apply .sub .W64 (nS.eval E) (i'B (nS.eval E) (layS.eval E)) := rfl

/-- **The rows' words, as numbers**, for every table `standard(n)` with `layer + 3 ≤ n ≤ 63`. -/
theorem row_vals : ∀ n < 64, ∀ l < 64, l + 3 ≤ n →
    rowOffB (iB (BitVec.ofNat 64 n) (BitVec.ofNat 64 l)) (BitVec.ofNat 64 n) =
        BitVec.ofNat 64 (rowOff n (n - l - 2)) ∧
      rowOffB (i'B (BitVec.ofNat 64 n) (BitVec.ofNat 64 l)) (BitVec.ofNat 64 n) =
        BitVec.ofNat 64 (rowOff n (n - l - 3)) ∧
      BinOp.apply .sub .W64 (BitVec.ofNat 64 n) (iB (BitVec.ofNat 64 n) (BitVec.ofNat 64 l)) =
        BitVec.ofNat 64 (l + 2) ∧
      BinOp.apply .sub .W64 (BitVec.ofNat 64 n) (i'B (BitVec.ofNat 64 n) (BitVec.ofNat 64 l)) =
        BitVec.ofNat 64 (l + 3) := by
  heavy_decide

/-- A `usize` is its word. -/
theorem wordOf_usize {d : DataMem} {p : BitVec 64} {n : Nat} (h : UsizeAt d p n) : wordOf d p 8 = n := by
  have h2 := h.2
  rw [show n.toUInt64 = UInt64.ofBitVec (BitVec.ofNat 64 n) from rfl,
    NativeRustcX64.Hasher.wordBytes_ofBitVec] at h2
  rw [wordOf_byteOf (v := BitVec.ofNat 64 n) fun t ht => by
      have := h2 t (by simp; omega); simpa using this,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1]

section
variable [Host] {k S : Nat} {a : OctArgs} {m0 : MachineData}

/-- The rows' ghosts: row `i`'s and row `i'`'s first words (`35`, `36`), their lengths (`37`,
`38`), the evaluations' pointer (`39`, `self`'s word at `8`). -/
def RowG (a : OctArgs) (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  g 35 = BitVec.ofNat 64 (rowOff a.N (a.N - a.layer - 2)) ∧
    g 36 = BitVec.ofNat 64 (rowOff a.N (a.N - a.layer - 3)) ∧ g 37 = BitVec.ofNat 64 (a.layer + 2) ∧
    g 38 = BitVec.ofNat 64 (a.layer + 3) ∧ g 39 = BitVec.ofNat 64 (wordOf m0.dmem (a.self + 8#64) 8)

/-- At `c66`: `self`, the block's index, `layer` and the rows in ghosts `40`, `33`, `34`, `RowG`;
the first twiddle in `30`. -/
def P66 (S : Nat) (a : OctArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P11 S a m0 g d ∧ g 40 = a.self ∧ g 33 = BitVec.ofNat 64 a.gb ∧ g 34 = BitVec.ofNat 64 a.layer ∧
    RowG a m0 g ∧ g 30 = (twiddleOf a.N a.layer a.gb).lane.toBitVec

/-- At `c71`: the second in ghost `31`. -/
def P71 (S : Nat) (a : OctArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P66 S a m0 g d ∧ g 31 = (twiddleOf a.N (a.layer + 1) (2 * a.gb)).lane.toBitVec

/-- At `c78`: the third in ghost `32`. -/
def P78 (S : Nat) (a : OctArgs) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P71 S a m0 g d ∧ g 32 = (twiddleOf a.N (a.layer + 2) (4 * a.gb)).lane.toBitVec

omit [Host] in
theorem e11 : callOk2 σ66 [(.rax, 30)] [] c11 c66 14 w11.S4 [(4, 0, 1384)] [] [] = true := by
  heavy_decide
omit [Host] in
theorem e66 : callOk2 [] [(.rax, 31)] [] c66 c71 14 w66.S0 [(4, 0, 1384)] [] [] = true := by
  heavy_decide
omit [Host] in
theorem e71 : callOk2 [] [(.rax, 32)] [] c71 c78 14 w71.S0 [(4, 0, 1384)] [] [] = true := by
  heavy_decide
omit [Host] in
theorem c11c : (c11.dirty ++ [(4, 0, 1384)] ++ []).all (covered σ66 (exOf [(.rax, 30)] []) c11 c66) =
    true := by decide
omit [Host] in
theorem c66c : (c66.dirty ++ [(4, 0, 1384)] ++ []).all (covered [] (exOf [(.rax, 31)] []) c66 c71) =
    true := by decide
omit [Host] in
theorem c71c : (c71.dirty ++ [(4, 0, 1384)] ++ []).all (covered [] (exOf [(.rax, 32)] []) c71 c78) =
    true := by decide

omit [Host] in
/-- The leaves' registers at the calls. -/
theorem w_regs : w11.S4.reg .rsp = some (.ptr 4 0) ∧ w11.S4.reg .rdi = some (.load 1 0 8) ∧
    w11.S4.reg .rsi = some (.load 5 0 8) ∧ w11.S4.reg .rdx = some gbS ∧
    w66.S0.reg .rsp = some (.ptr 4 0) ∧ w66.S0.reg .rdi = some (.var 40) ∧
    w66.S0.reg .rsi = some (.bin .add .W64 (.var 34) (.lit 1)) ∧
    w66.S0.reg .rdx = some (.bin .add .W64 (.var 33) (.var 33)) ∧
    w71.S0.reg .rsp = some (.ptr 4 0) ∧ w71.S0.reg .rdi = some (.var 40) ∧
    w71.S0.reg .rsi = some (.bin .add .W64 (.lit 2) (.var 34)) ∧
    w71.S0.reg .rdx = some (.bin .shl .W64 (.var 33) (.lit 2)) := by
  decide

/-- The values the calls read, at a cut with `R14`'s regions whose ghost `4` is `b`: `self`,
`layer`, the block's index, `N`, the evaluations' pointer. -/
theorem call_vals (h : OctPre S a m0) {B : Cut2} {g : Nat → BitVec 64} {d : MachineData}
    (hR : B.regions g = R14 a m0) (hb : OctBase S a m0 d)
    (h4 : g 4 = BitVec.ofNat 64 a.b) :
    (Sym.load 1 0 8).eval (B.envAt k g d) = a.self ∧
      (Sym.load 5 0 8).eval (B.envAt k g d) = BitVec.ofNat 64 a.layer ∧
      gbS.eval (B.envAt k g d) = BitVec.ofNat 64 a.gb ∧
      nS.eval (B.envAt k g d) = BitVec.ofNat 64 a.N ∧
      (Sym.load 13 8 8).eval (B.envAt k g d) = BitVec.ofNat 64 (wordOf m0.dmem (a.self + 8#64) 8) ∧
      a.gb < 2 ^ a.layer ∧ a.layer + 2 < a.N ∧ a.N ≤ 63 := by
  obtain ⟨hN, hlN, hblk, hwsub, hwnb, -, -, -, -⟩ := pre_nums h
  have hgb64 : a.sub * a.nb + a.b < 2 ^ 64 := by
    have : 2 ^ a.layer ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
    unfold OctArgs.gb at hblk; omega
  obtain ⟨hS0, -⟩ := stack_facts h
  have hsrc0 : ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x := fun x => by simp
  have hlt : 2 ^ a.layer ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨ev, tb, hntt, -⟩ := h.2.2.2.2.2.2.2.1
  have hself := offs_ok h (a.self, 48) (by simp [offs])
  have hsame : ∀ o, o + 8 ≤ 48 → wordOf d.dmem (a.self + BitVec.ofNat 64 o) 8 =
      wordOf m0.dmem (a.self + BitVec.ofNat 64 o) 8 := fun o ho =>
    wordOf_congr fun i hi => by rw [addr_add]; exact hself.same hS0 (blk_nw h) hb (by omega)
  have vN : wordOf m0.dmem (a.self + BitVec.ofNat 64 40) 8 = a.N := by
    obtain ⟨-, ⟨-, -, -, h40, -⟩, -⟩ := hntt
    simp only [off, addr_add] at h40
    exact wordOf_usize h40
  refine ⟨load_cell h hR hb (x := (a.env, 72)) (by simp [offs]) rfl (by omega)
      (by rw [hsrc0]; simp [OctArgs.cells]),
    load_cell h hR hb (x := (a.pLayer, 8)) (by simp [offs]) rfl (by omega)
      (by rw [hsrc0]; simp [OctArgs.cells]), ?_, ?_, ?_, hblk, hlN, hN⟩
  · have vsub : (Sym.load 11 0 8).eval (B.envAt k g d) = BitVec.ofNat 64 a.sub :=
      load_cell h hR hb (x := (a.pSub, 8)) (by simp [offs]) rfl (by omega)
        (by rw [hsrc0]; simp [OctArgs.cells])
    have vnb : (Sym.load 12 0 8).eval (B.envAt k g d) = BitVec.ofNat 64 a.nb :=
      load_cell h hR hb (x := (a.pNb, 8)) (by simp [offs]) rfl (by omega)
        (by rw [hsrc0]; simp [OctArgs.cells])
    show BinOp.apply .add .W64 (g 4) (BinOp.apply .mul .W64 ((Sym.load 12 0 8).eval (B.envAt k g d))
      ((Sym.load 11 0 8).eval (B.envAt k g d))) = _
    rw [vnb, vsub, h4]
    simp only [BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq]
    apply BitVec.eq_of_toNat_eq
    rw [blockIdx _ _ _ hgb64 (by omega) hwnb hwsub, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt hgb64).symm
  · have hb13 : (B.envAt k g d).base 13 = a.self := (base_of hR 13).trans rfl
    show (B.envAt k g d).load 13 40 8 = _
    rw [load_eq, hb13]
    show BitVec.ofNat 64 (wordOf d.dmem (a.self + BitVec.ofNat 64 40) 8) = _
    rw [hsame 40 (by omega), vN]
  · have hb13 : (B.envAt k g d).base 13 = a.self := (base_of hR 13).trans rfl
    show (B.envAt k g d).load 13 8 8 = _
    rw [load_eq, hb13]
    show BitVec.ofNat 64 (wordOf d.dmem (a.self + BitVec.ofNat 64 8) 8) = _
    rw [hsame 8 (by omega)]

/-- Ghost `4` is `b`, at any cut. -/
theorem g4_eq (h : OctPre S a m0) {fsz : Nat} {g : Nat → BitVec 64} (hf : Fixed m0 fsz g) :
    g 4 = BitVec.ofNat 64 a.b := by
  obtain ⟨-, -, -, hrsi, -⟩ := pre_parts h
  rw [show (4 : Nat) = Reg64.rsi.idx from rfl, hf.regs]
  exact BitVec.eq_of_toNat_eq (by
    rw [← hrsi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (NativeRustcX64.reg m0 .rsi).isLt])

omit [Host] in
/-- `x + x` and `x << 2` of a word below `2 ^ 61`, in numbers. -/
theorem mul_vals {x : Nat} (hx : x < 2 ^ 61) :
    (BinOp.apply .add .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 x)).toNat = 2 * x ∧
      (BinOp.apply .shl .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 2)).toNat = 4 * x := by
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq]
  constructor
  · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · have hc : shiftCount .W64 (BitVec.ofNat 64 2) = 2 := by decide
    rw [hc, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega)]
    omega

omit [Host] in
/-- `layer + j`, read from `layer`'s ghost, in numbers. -/
theorem layer_add {x : BitVec 64} {L j : Nat} (hx : x = BitVec.ofNat 64 L) (hL : L + j < 2 ^ 64) :
    (BinOp.apply .add .W64 x (BitVec.ofNat 64 j)).toNat = L + j ∧
      (BinOp.apply .add .W64 (BitVec.ofNat 64 j) x).toNat = L + j := by
  rw [hx]
  simp only [BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq]
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hL, Nat.mod_eq_of_lt (by omega)]
  omega

set_option maxHeartbeats 1000000 in
/-- **The first call to `twiddle`**, from `c11` to `c66`. -/
theorem c11_step (hp : Placed code k) (htw : TwiddleSpec) (h : OctPre S a m0) (hS : 1600 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out 1384 S m0) NoH c11 (P11 S a m0) g st) :
    Eventually (step1 Host.exe)
      (fun st => (∃ g, At2 k m0 48 (Out 1384 S m0) NoH c66 (P66 S a m0) g st) ∨ AtStop st) st := by
  obtain ⟨-, -, hrdi, -, -, -, -, -, -⟩ := pre_parts h
  obtain ⟨hb0, hG⟩ := hA.p
  have hR := rs14_R (B := c11.toCut) rfl hA.fixed.base_eq ((hA.fixed.regs .rdi).trans hrdi) hG
  obtain ⟨vself, vlayer, vgb, vN, vev, hgb, hlN, hN⟩ := call_vals (k := k) h hR hb0 (g4_eq h hA.fixed)
  have vlay : layS.eval (c11.envAt k g st.data) = BitVec.ofNat 64 a.layer := vlayer
  have hwl : a.layer < 2 ^ 64 := by omega
  obtain ⟨rows1, rows2, rows3, rows4⟩ := row_vals a.N (by omega) a.layer (by omega) (by omega)
  obtain ⟨rrsp, rrdi, rrsi, rrdx, -⟩ := w_regs
  have hstop : ∀ {i ret : Nat} {cs : List (SBool × Bool)} {S' : SState} {l : Label},
      run code (jumpTable code) [] i (pcut i ret).S = some [⟨cs, S', .call l ret⟩] →
      l ∈ stopEntries → ∀ {Sy : SState} {st' : MachineState}, Match (c11.envAt k g st.data) Sy st'.data →
      st'.pc = Host.addrOf (k + i) → Sy.reg .rsp = some (.ptr 4 8) →
      Eventually (step1 Host.exe) (fun st => (∃ g, At2 k m0 48 (Out 1384 S m0) NoH c66 (P66 S a m0) g st) ∨
        AtStop st) st' := fun hw hl _ _ hm hpc hrsp =>
    (At2.stop hA hm hp hw hl hpc hrsp (b := fBase 1384 m0) (n := 1384) (by rw [hR]; rfl) (by decide)
      (by decide)).mono fun _ h => .inr h
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w11
    ⟨trivial, trivial, trivial, trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => hstop wP3002 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP3002 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP3006 (by simp [stopEntries]) hm hpc (by decide),
    fun st' ⟨hm, _, hpc⟩ => hstop wP3006 (by simp [stopEntries]) hm hpc (by decide),
    fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine Eventually.mono ?_ fun _ h => .inl h
  refine tw_call htw h hS hA hb0 hG rfl hm hpc rfl rfl rfl (j := 30) (by omega) (by decide) e11 c11c
    vself (by decide) rrsp (by rw [NativeRustcX64.reg, hm.regs _ _ rrdi]; exact vself)
    (by rw [NativeRustcX64.reg, hm.regs _ _ rrsi]; rw [vlayer]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwl])
    (by
      rw [NativeRustcX64.reg, hm.regs _ _ rrdx]; rw [vgb]
      rw [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hgb (Nat.pow_le_pow_right (by decide) (by omega)))])
    (by omega) hgb fun d2 g2 hb2 hG2 hne h30 => ⟨⟨hb2, hG2⟩, ?_⟩
  refine ⟨(hne 40 (by decide)).trans vself, (hne 33 (by decide)).trans vgb,
    (hne 34 (by decide)).trans vlayer, ⟨?_, ?_, ?_, ?_, (hne 39 (by decide)).trans vev⟩, h30⟩
  · rw [hne 35 (by decide)]; show (rowOffS iS).eval _ = _; rw [eval_rowOff_i, vN, vlay, rows1]
  · rw [hne 36 (by decide)]; show (rowOffS i'S).eval _ = _; rw [eval_rowOff_i', vN, vlay, rows2]
  · rw [hne 37 (by decide)]; show (Sym.bin .sub .W64 nS iS).eval _ = _; rw [eval_len_i, vN, vlay, rows3]
  · rw [hne 38 (by decide)]; show (Sym.bin .sub .W64 nS i'S).eval _ = _
    rw [eval_len_i', vN, vlay, rows4]

set_option maxHeartbeats 1000000 in
/-- **The second call to `twiddle`**, from `c66` to `c71`. -/
theorem c66_step (hp : Placed code k) (htw : TwiddleSpec) (h : OctPre S a m0) (hS : 1600 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out 1384 S m0) NoH c66 (P66 S a m0) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 48 (Out 1384 S m0) NoH c71 (P71 S a m0) g st)
      st := by
  obtain ⟨-, -, hrdi, -, -, -, -, -, -⟩ := pre_parts h
  obtain ⟨⟨hb0, hG⟩, h40, h33, h34, hrow, h30⟩ := hA.p
  have hR := rs14_R (B := c66.toCut) rfl hA.fixed.base_eq ((hA.fixed.regs .rdi).trans hrdi) hG
  obtain ⟨-, -, -, -, -, hgb, hlN, hN⟩ := call_vals (k := k) h hR hb0 (g4_eq h hA.fixed)
  have hlt : 2 ^ a.layer ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨-, -, -, -, rrsp, rrdi, rrsi, rrdx, -⟩ := w_regs
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w66 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine tw_call htw h hS hA hb0 hG rfl hm hpc rfl rfl rfl (j := 31) (by omega) (by decide) e66 c66c
    h40 (by decide) rrsp (by rw [NativeRustcX64.reg, hm.regs _ _ rrdi]; exact h40) (L := a.layer + 1)
    (by rw [NativeRustcX64.reg, hm.regs _ _ rrsi]; exact (layer_add h34 (by omega)).1)
    (by
      rw [NativeRustcX64.reg, hm.regs _ _ rrdx]
      show (BinOp.apply .add .W64 (g 33) (g 33)).toNat = _
      rw [h33]
      exact (mul_vals (by omega)).1)
    (by omega) (by rw [Nat.pow_succ]; omega) fun d2 g2 hb2 hG2 hne h31 => ⟨⟨⟨hb2, hG2⟩,
      (hne 40 (by decide)).trans h40, (hne 33 (by decide)).trans h33, (hne 34 (by decide)).trans h34,
      ?_, (hne 30 (by decide)).trans h30⟩, h31⟩
  obtain ⟨r35, r36, r37, r38, r39⟩ := hrow
  exact ⟨(hne 35 (by decide)).trans r35, (hne 36 (by decide)).trans r36, (hne 37 (by decide)).trans r37,
    (hne 38 (by decide)).trans r38, (hne 39 (by decide)).trans r39⟩

set_option maxHeartbeats 1000000 in
/-- **The third call to `twiddle`**, from `c71` to `c78`. -/
theorem c71_step (hp : Placed code k) (htw : TwiddleSpec) (h : OctPre S a m0) (hS : 1600 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out 1384 S m0) NoH c71 (P71 S a m0) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 48 (Out 1384 S m0) NoH c78 (P78 S a m0) g st)
      st := by
  obtain ⟨-, -, hrdi, -, -, -, -, -, -⟩ := pre_parts h
  obtain ⟨⟨⟨hb0, hG⟩, h40, h33, h34, hrow, h30⟩, h31⟩ := hA.p
  have hR := rs14_R (B := c71.toCut) rfl hA.fixed.base_eq ((hA.fixed.regs .rdi).trans hrdi) hG
  obtain ⟨-, -, -, -, -, hgb, hlN, hN⟩ := call_vals (k := k) h hR hb0 (g4_eq h hA.fixed)
  have hlt : 2 ^ a.layer ≤ 2 ^ 60 := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨-, -, -, -, -, -, -, -, rrsp, rrdi, rrsi, rrdx⟩ := w_regs
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w71 ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine tw_call htw h hS hA hb0 hG rfl hm hpc rfl rfl rfl (j := 32) (by omega) (by decide) e71 c71c
    h40 (by decide) rrsp (by rw [NativeRustcX64.reg, hm.regs _ _ rrdi]; exact h40) (L := a.layer + 2)
    (by rw [NativeRustcX64.reg, hm.regs _ _ rrsi]; exact (layer_add h34 (by omega)).2)
    (by
      rw [NativeRustcX64.reg, hm.regs _ _ rrdx]
      show (BinOp.apply .shl .W64 (g 33) (BitVec.ofNat 64 2)).toNat = _
      rw [h33]
      exact (mul_vals (by omega)).2)
    (by omega) (by rw [Nat.pow_add]; omega) fun d2 g2 hb2 hG2 hne h32 => ⟨⟨⟨⟨hb2, hG2⟩,
      (hne 40 (by decide)).trans h40, (hne 33 (by decide)).trans h33, (hne 34 (by decide)).trans h34,
      ?_, (hne 30 (by decide)).trans h30⟩, (hne 31 (by decide)).trans h31⟩, h32⟩
  obtain ⟨r35, r36, r37, r38, r39⟩ := hrow
  exact ⟨(hne 35 (by decide)).trans r35, (hne 36 (by decide)).trans r36, (hne 37 (by decide)).trans r37,
    (hne 38 (by decide)).trans r38, (hne 39 (by decide)).trans r39⟩

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
