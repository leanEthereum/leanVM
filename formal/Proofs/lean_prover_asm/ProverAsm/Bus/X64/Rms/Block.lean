module

public import ProverAsm.Bus.X64.Rms.RunStep
public import ProverAsm.Bus.X64.Rms.Blocks
public import ProverAsm.Bus.X64.Rms.Panic
public import ProverAsm.Model.Gkr.Products.EqSum
public import ProverAsm.Bus.X64.ProductsInto.Kernel.Stage
public meta import ProverAsm.Bus.X64.Rms.Blocks
public meta import ProverAsm.Bus.X64.Rms.Body.Defs

/-!
# `round_message_scalar`'s window: a block's pair loop

A block of the open run from `p0` (`RunInv`) ends at `eq.blockEnd stop p0` (ghost 33), its next
block's start in ghost 44, its index in ghost 45 (`BlkW`). At the pair loop's head (`h0`, `QH`) at
pair `p` of the block: the pair in RDX (60), `8 p` in R9 (61), the pair's scalars plus 184 in RBX
(63), and the accumulators the terms `p0 … p` (`AccInv`, `sumAt`).

- `congr` lemmas: the invariants read only the loops' ghosts (`allG`);
- `k142_step`: the blocks' head enters the block's pair loop;
- `h0_step`: the pair loop's head checks the pair's bounds (a panic otherwise) and enters the pair's
  body (`QB`: the pair's scalars and low factor as regions 5 and 6).
-/

namespace ProverAsm.Bus.X64.Rms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.FoldWindow (lab flag)
open ProverAsm.Bus.X64.Coarsen (add64 sub64 and64 eq64 ult64)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk lwk_eq)
open ProverX64V3Clmul.Bus.RoundMessageScalarClosure1 (code)

set_option Elab.async false

@[expose] public section

/-- The loops' ghosts a run's invariant reads. -/
def invG : List Nat := lbG ++ totG ++ runG ++ itG ++ [39, 62]

/-- The loops' ghosts the block's invariants read. -/
def allG : List Nat := lbG ++ totG ++ runG ++ itG ++ blkG

/-- A run's invariant from the block at `p` (`RunInv`), its run `j'`, totals `T` and run's sums `S`
named. -/
structure RunCore (R fullPairs index : Nat) (identity : List (Nat × Nat)) (eq : SplitEq) (values : Array E)
    (m0 : MachineData) (p j' : Nat) (T S : Msg) (g : Nat → BitVec 64) : Prop where
  lb : LB R fullPairs index identity eq m0 g
  rows : g 39 = BitVec.ofNat 64 184 + qA m0
  cnt : (g 62).toNat = values.size
  pe : p < (g 42).toNat
  eW : (g 42).toNat ≤ hi R fullPairs index
  it : (g 42).toNat < hi R fullPairs index →
      ItR identity m0 (advN (g 43) (g 48) (g 37)) (flag (g 49) % 2) (g 38) j' ∧ PastJ identity (g 42).toNat j'
  msg : rmsWindow R fullPairs identity eq values index =
      add4 (add4 T (add4 S (eq.sumFrom (g 42).toNat (termR values) ((g 42).toNat - p) p)))
        (openSum (hi R fullPairs index) (fR eq values) (g 42).toNat (identity.drop j'))

/-- The accumulators' sums: the block's terms `p0 … p`. -/
def sumAt (eq : SplitEq) (values : Array E) (p0 p : Nat) (k : Nat) : E :=
  eq.blockSum (termR values) p0 p (Fin.ofNat 4 k)

/-- The block's words: its end, the next block's start, its index. -/
structure BlkW (eq : SplitEq) (p0 : Nat) (g : Nat → BitVec 64) : Prop where
  bend : (g 33).toNat = eq.blockEnd (g 42).toNat p0
  nxt : (g 44).toNat = (p0 / 2 ^ eq.loBits + 1) * 2 ^ eq.loBits
  blk : (g 45).toNat = p0 / 2 ^ eq.loBits

/-- The pair loop at pair `p` of the block from `p0`. -/
structure BlkInv (R fullPairs index : Nat) (identity : List (Nat × Nat)) (eq : SplitEq) (values : Array E)
    (m0 : MachineData) (p0 p : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  run : RunInv R fullPairs index identity eq values m0 p0 g d
  w : BlkW eq p0 g
  cur : (g 60).toNat = p
  le : p0 ≤ p
  lt : p < (g 33).toNat
  r9 : g 61 = BitVec.ofNat 64 (8 * p)
  rbx : g 63 = g 39 + BitVec.ofNat 64 (192 * p)

/-- **The pair loop's head.** -/
def QH (R fullPairs index : Nat) (identity : List (Nat × Nat)) (eq : SplitEq) (values : Array E)
    (m0 : MachineData) (p0 p : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BlkInv R fullPairs index identity eq values m0 p0 p g d ∧ AccInv Fh0 g (sumAt eq values p0 p)

/-- A pair's arithmetic: its scalars and its low factor. -/
def pairR (eq : SplitEq) (values : Array E) (p : Nat) : Arith RD :=
  arith 5 6 (pairX values p) (eq.lo.getD (p % 2 ^ eq.loBits) 0)

/-- **The pair's body** at a cut with the facts `F`: the pair's scalars (region 5, ghost 20) and
low factor (region 6, ghost 21) in bounds. -/
def QB (R fullPairs index : Nat) (identity : List (Nat × Nat)) (eq : SplitEq) (values : Array E)
    (m0 : MachineData) (p0 p : Nat) (F : List (Nat × Fact RD)) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BlkInv R fullPairs index identity eq values m0 p0 p g d ∧ 8 * p + 8 ≤ values.size ∧
    p % 2 ^ eq.loBits < eq.lo.size ∧ g 20 = qA m0 + BitVec.ofNat 64 (192 * p) ∧
    g 21 = loA m0 + BitVec.ofNat 64 (24 * (p % 2 ^ eq.loBits)) ∧
    FactsHold (pairR eq values p) F g ∧ AccInv Fh0 g (sumAt eq values p0 p)

end

/-! ## The invariants read only the loops' ghosts -/

public section
variable {R fullPairs index : Nat} {identity : List (Nat × Nat)} {eq : SplitEq} {values : Array E}
  {m0 : MachineData} {g g' : Nat → BitVec 64} {d d' : MachineData}

theorem totAt_invG : ∀ q ∈ totAt, q.1 ∈ invG := by decide
theorem runSumAt_invG : ∀ q ∈ runSumAt, q.1 ∈ invG := by decide
theorem invG_allG : ∀ j ∈ invG, j ∈ allG := by decide

theorem LB.congr (h : ∀ j ∈ invG, g' j = g j) (hB : LB R fullPairs index identity eq m0 g) :
    LB R fullPairs index identity eq m0 g' := by
  obtain ⟨a, b, c, e, f, i, l, n, o⟩ := hB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [h 19 (by decide), h 30 (by decide), h 35 (by decide), h 31 (by decide), h 32 (by decide),
      h 40 (by decide), h 46 (by decide), h 41 (by decide), h 47 (by decide)] <;> assumption

theorem QF.congr {M : Msg} (h : ∀ j ∈ invG, g' j = g j) (hQ : QF M g d) : QF M g' d' :=
  fun q hq => by rw [h _ (totAt_invG q hq)]; exact hQ q hq

theorem RS.congr {M : Msg} (h : ∀ j ∈ invG, g' j = g j) (hQ : RS M g) : RS M g' :=
  fun q hq => by rw [h _ (runSumAt_invG q hq)]; exact hQ q hq

theorem RunInv.core {p : Nat} (hR : RunInv R fullPairs index identity eq values m0 p g d) :
    ∃ j' T S, RunCore R fullPairs index identity eq values m0 p j' T S g ∧ QF T g d ∧ RS S g := by
  obtain ⟨hB, rows, cnt, pe, eW, j', T, S, hit, hmsg, hT, hS⟩ := hR
  exact ⟨j', T, S, ⟨hB, rows, cnt, pe, eW, hit, hmsg⟩, hT, hS⟩

theorem RunCore.inv {p j' : Nat} {T S : Msg} (hC : RunCore R fullPairs index identity eq values m0 p j' T S g)
    (hT : QF T g d) (hS : RS S g) : RunInv R fullPairs index identity eq values m0 p g d :=
  ⟨hC.lb, hC.rows, hC.cnt, hC.pe, hC.eW, j', T, S, hC.it, hC.msg, hT, hS⟩

theorem RunCore.congr {p j' : Nat} {T S : Msg} (h : ∀ j ∈ invG, g' j = g j)
    (hC : RunCore R fullPairs index identity eq values m0 p j' T S g) :
    RunCore R fullPairs index identity eq values m0 p j' T S g' := by
  obtain ⟨hB, rows, cnt, pe, eW, hit, hmsg⟩ := hC
  have e42 := h 42 (by decide)
  refine ⟨hB.congr h, by rw [h 39 (by decide)]; exact rows, by rw [h 62 (by decide)]; exact cnt,
    by rw [e42]; exact pe, by rw [e42]; exact eW, ?_, by rw [e42]; exact hmsg⟩
  rw [e42, h 43 (by decide), h 48 (by decide), h 37 (by decide), h 49 (by decide), h 38 (by decide)]
  exact hit

theorem RunInv.congr {p : Nat} (h : ∀ j ∈ invG, g' j = g j)
    (hR : RunInv R fullPairs index identity eq values m0 p g d) :
    RunInv R fullPairs index identity eq values m0 p g' d' :=
  let ⟨_, _, _, hC, hT, hS⟩ := hR.core
  (hC.congr h).inv (hT.congr h) (hS.congr h)

theorem BlkW.congr {p0 : Nat} (h : ∀ j ∈ allG, g' j = g j) (hW : BlkW eq p0 g) : BlkW eq p0 g' := by
  obtain ⟨a, b, c⟩ := hW
  exact ⟨by rw [h 33 (by decide), h 42 (by decide)]; exact a, by rw [h 44 (by decide)]; exact b,
    by rw [h 45 (by decide)]; exact c⟩

end

/-! ## Words -/

public section

/-- An element's limb `m`, as a word of its bytes. -/
theorem es_word {dm : DataMem} {a : BitVec 64} {xs : List E} (h : EsAt dm a xs) {i m : Nat}
    (hi : i < xs.length) (hm : m < 3) : word dm (off a (24 * i + 8 * m)) = lwk m xs[i] := by
  refine ProverAsm.Commit.X64.word_of_bytes fun t ht => ?_
  rw [lwk_eq hm, off, addr_add]
  have hl : 24 * i + 8 * m + t < (xs.flatMap E.toBytes).length := by
    rw [ProverAsm.Bus.X64.ProductsInto.flatMap_length_uniform _ ProverAsm.Bus.X64.ProductsInto.E.toBytes_length]
    omega
  rw [ProverAsm.Bus.X64.ProductsInto.BytesAt.get? h.2 hl, Nat.add_assoc,
    ProverAsm.Bus.X64.ProductsInto.inBytes_getElem? xs hi hm ht]

theorem shl_toNat {x : BitVec 64} {n : Nat} (hn : n < 64) (hx : x.toNat * 2 ^ n < 2 ^ 64) :
    (BinOp.apply .shl .W64 x (BitVec.ofNat 64 n)).toNat = x.toNat * 2 ^ n := by
  simp only [BinOp.apply, low, ext, shiftCount_lit .W64 n hn]
  simp only [BitVec.setWidth_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt hx

theorem shr_toNat {x : BitVec 64} {n : Nat} (hn : n < 64) :
    (BinOp.apply .shr .W64 x (BitVec.ofNat 64 n)).toNat = x.toNat / 2 ^ n := by
  rw [ProverAsm.Bus.X64.ProductsInto.Kernel.shr64 x hn, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- `p & !(-1 << n)`, the code's index into `lo`. -/
theorem idx_toNat (x : BitVec 64) {n : Nat} (hn : n < 64) :
    (BinOp.apply .and .W64 (UnOp.apply .not .W64
      (BinOp.apply .shl .W64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 n))) x).toNat =
      x.toNat % 2 ^ n := by
  have h1 : (BinOp.apply .shl .W64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 n)).toNat =
      2 ^ 64 - 2 ^ n := by
    simp only [BinOp.apply, low, ext, shiftCount_lit .W64 n hn]
    have hp : 2 ^ n ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
    have hp1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    simp only [BitVec.setWidth_eq, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    generalize 2 ^ n = P at hp hp1 ⊢
    omega
  have h2 : (UnOp.apply .not .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 18446744073709551615)
      (BitVec.ofNat 64 n))) = BitVec.ofNat 64 (2 ^ n - 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [UnOp.apply, low, ext, BitVec.setWidth_eq, BitVec.toNat_not, h1]
    have hp : 2 ^ n ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
    have hp1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [BitVec.toNat_ofNat]
    generalize 2 ^ n = P at hp hp1 ⊢
    omega
  rw [h2]
  simp only [BinOp.apply, low, ext, BitVec.setWidth_eq, BitVec.toNat_and, BitVec.toNat_ofNat]
  have hp : 2 ^ n ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.mod_eq_of_lt (by omega), Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]

end

/-! ## The blocks' head -/

public section

theorem fh0_ghost : ∀ k < 4, ∀ c < 3, ∀ w < 2, ∃ j ∈ accG, ghostOf Fh0 (.acc k c w) = some j := by
  decide +kernel

/-- The accumulators zero. -/
theorem accInv_zero {g : Nat → BitVec 64} (h : ∀ j ∈ accG, g j = 0#64) : AccInv Fh0 g fun _ => 0 := by
  intro k hk c hc
  obtain ⟨j0, h0m, e0⟩ := fh0_ghost k hk c hc 0 (by decide)
  obtain ⟨j1, h1m, e1⟩ := fh0_ghost k hk c hc 1 (by decide)
  refine ⟨j0, j1, e0, e1, ?_⟩
  rw [h j0 h0m, h j1 h1m, red_zero, lwk_zero]

/-- The accumulators read only their ghosts. -/
theorem accInv_congr {g g' : Nat → BitVec 64} {S : Nat → E} (h : ∀ j ∈ accG, g' j = g j)
    (hI : AccInv Fh0 g S) : AccInv Fh0 g' S := by
  intro k hk c hc
  obtain ⟨j0, j1, e0, e1, hv⟩ := hI k hk c hc
  obtain ⟨i0, m0, f0⟩ := fh0_ghost k hk c hc 0 (by decide)
  obtain ⟨i1, m1, f1⟩ := fh0_ghost k hk c hc 1 (by decide)
  rw [e0, Option.some.injEq] at f0; rw [e1, Option.some.injEq] at f1
  subst f0; subst f1
  exact ⟨j0, j1, e0, e1, by rw [h j0 m0, h j1 m1]; exact hv⟩

theorem sumAt_self (eq : SplitEq) (values : Array E) (p : Nat) : sumAt eq values p p = fun _ => 0 := by
  funext k; simp [sumAt, SplitEq.blockSum_self]

theorem ofNat_of_toNat {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 64 n := by
  subst h; simp

/-- The next block's start, as the code computes it. -/
theorem nextS_toNat [Kraken.Labels] {env : Env} {p n : Nat} (h60 : (env.vars 60).toNat = p) (hp : p < 2 ^ 56)
    (h41 : env.vars 41 = BitVec.ofNat 64 n) (hn : n < 64) :
    (nextS.eval env).toNat = (p / 2 ^ n + 1) * 2 ^ n := by
  have hP : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hP63 : 2 ^ n ≤ 2 ^ 63 := Nat.pow_le_pow_right (by decide) (by omega)
  have hq := Nat.div_mul_le_self p (2 ^ n)
  have hq1 : p / 2 ^ n ≤ p := Nat.div_le_self _ _
  have hs : (blkS.eval env).toNat = p / 2 ^ n := by
    show (BinOp.apply .shr .W64 (env.vars 60) (env.vars 41)).toNat = _
    rw [h41, shr_toNat hn, h60]
  show (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (blkS.eval env) (BitVec.ofNat 64 1)) (env.vars 41)).toNat = _
  have ha : (BinOp.apply .add .W64 (blkS.eval env) (BitVec.ofNat 64 1)).toNat = p / 2 ^ n + 1 := by
    rw [add64, BitVec.toNat_add, hs]; simp; omega
  rw [h41, shl_toNat hn (by rw [ha, Nat.succ_mul]; omega), ha]

/-- `24 x`, as the code computes it: `(x + 2 x) · 8`. -/
theorem mul24 (x : BitVec 64) :
    BinOp.apply .mul .W64 (BinOp.apply .add .W64 x (BinOp.apply .mul .W64 x (BitVec.ofNat 64 2)))
      (BitVec.ofNat 64 8) = BitVec.ofNat 64 (24 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, BitVec.setWidth_eq, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

/-- The pair's low factor's address, as the code computes it. -/
theorem loAt_val [Kraken.Labels] {env : Env} {lo : BitVec 64} {p n : Nat} (h46 : env.vars 46 = lo)
    (h47 : env.vars 47 = BinOp.apply .shl .W64 (BitVec.ofNat 64 18446744073709551615) (env.vars 41))
    (h41 : env.vars 41 = BitVec.ofNat 64 n) (hn : n < 64) (h60 : (env.vars 60).toNat = p) :
    loAt.eval env = lo + BitVec.ofNat 64 (24 * (p % 2 ^ n)) := by
  have hidx : (idxS.eval env).toNat = p % 2 ^ n := by
    show (BinOp.apply .and .W64 (UnOp.apply .not .W64 (env.vars 47)) (env.vars 60)).toNat = _
    rw [h47, h41, idx_toNat _ hn, h60]
  show BinOp.apply .add .W64 (env.vars 46) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (idxS.eval env)
    (BinOp.apply .mul .W64 (idxS.eval env) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
  rw [add64, h46, mul24, hidx]

end

public section
variable [Host] {k S R fullPairs index : Nat} {identity : List (Nat × Nat)} {eq : SplitEq}
  {values : Array E} {m0 : MachineData}

theorem small_pos (hI : Inp S R fullPairs identity eq values index m0) {p : Nat} (hp : p < hi R fullPairs index) :
    p < 2 ^ 56 := by
  have := hI.pairs; have := hI.size
  simp only [hi] at hp
  omega

/-- **The blocks' head**: the block from the pair `p0` in RDX, its pair loop at `p0`. -/
theorem k142_step (hp : Placed code k) (hI : Inp S R fullPairs identity eq values index m0) (hS : 728 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtR k S m0 k142 (QK R fullPairs index identity eq values m0) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtR k S m0 h0
      (QH R fullPairs index identity eq values m0 (g 60).toNat (g 60).toNat) g' st' ∧ g' 42 = g 42) st := by
  have hR := hA.p.2
  have hB := hR.lb
  have hbits := hI.bits
  have g41 : g 41 = BitVec.ofNat 64 eq.loBits := ofNat_of_toNat hB.bits
  have hp0 := small_pos hI (lt_of_lt_of_le hR.pe hR.eW)
  have hnx := nextS_toNat (env := k142.envAt k g st.data) rfl hp0 g41 hbits
  have hbe : (bendS.eval (k142.envAt k g st.data)).toNat = eq.blockEnd (g 42).toNat (g 60).toNat := by
    rw [show bendS = minS nextS (.var 42) from rfl, minS_toNat, hnx]
    show min _ (g 42).toNat = _
    simp only [SplitEq.blockEnd]; exact Nat.min_comm _ _
  have hlt : (g 60).toNat < eq.blockEnd (g 42).toNat (g 60).toNat := eq.lt_blockEnd hR.pe
  refine At2.walk hp hA (cuts := [h0.i, e715.i]) (jt := jt) w142 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the block empty: excluded
    have c := hc.1
    beta_reduce at c
    change (!CmpOp.apply .ult .W64 (g 60) (bendS.eval (k142.envAt k g st.data))) = true at c
    rw [ult64, hbe] at c
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c
    exact absurd hlt c
  · have hok := e142_180
    have ht := t142_180
    simp only [Bool.and_eq_true] at ht
    obtain ⟨hl, hkp⟩ := ht
    set σ := σE w142.S1 h0 5 33
    set env := k142.envAt k g st.data
    have kv : ∀ j ∈ lbG ++ totG ++ runG ++ itG ++ [39], gOf σ env j = g j :=
      fun j hj => by rw [keeps_eval hkp hj]; rfl
    have lv : ∀ (j : Nat) (T : Sym), (j, T) ∈ [(60, .var 60), (61, .bin .mul .W64 (.var 60) (.lit 8)),
        (62, .var 62), (63, .bin .add .W64 (.var 39) (.bin .shl .W64 (.bin .add .W64 (.var 60)
          (.bin .mul .W64 (.var 60) (.lit 2))) (.lit 6))), (33, bendS), (44, nextS), (45, blkS)] →
        gOf σ env j = T.eval env := fun _ _ h => lkAll_eval hl h
    have hinv : ∀ j ∈ invG, gOf σ env j = g j := fun j hj => by
      have : j ∈ lbG ++ totG ++ runG ++ itG ++ [39] ∨ j = 62 := by
        simp only [invG, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; tauto
      rcases this with h | rfl
      · exact kv j h
      · rw [lv 62 (.var 62) (by simp)]; rfl
    have g42 : gOf σ env 42 = g 42 := kv 42 (by decide)
    have g60 : gOf σ env 60 = g 60 := by rw [lv 60 (.var 60) (by simp)]; rfl
    have e60 : g 60 = BitVec.ofNat 64 (g 60).toNat := ofNat_of_toNat rfl
    refine .done _ ⟨_, rstep (B := h0) hI hS hA rfl rfl (fun q hq => by simpa [k142, mkL, dirtyB] using hq)
      (List.mem_singleton_self _) rfl rfl rfl hm hpc hok (fresh2_none (by decide)) (fun q hq => by cases hq)
      ⟨⟨hR.congr hinv, ⟨?_, ?_, ?_⟩, by rw [g60], le_rfl, ?_, ?_, ?_⟩, ?_⟩, g42⟩
    · rw [lv 33 bendS (by simp), g42, hbe]
    · rw [lv 44 nextS (by simp), hnx]; rfl
    · rw [lv 45 blkS (by simp)]
      show (BinOp.apply .shr .W64 (g 60) (g 41)).toNat = _
      rw [g41, shr_toNat hbits]
    · rw [lv 33 bendS (by simp), hbe]; exact hlt
    · rw [lv 61 (.bin .mul .W64 (.var 60) (.lit 8)) (by simp)]
      show BinOp.apply .mul .W64 (g 60) (BitVec.ofNat 64 8) = _
      rw [mul8, e60]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    · rw [lv 63 (.bin .add .W64 (.var 39) (.bin .shl .W64 (.bin .add .W64 (.var 60)
          (.bin .mul .W64 (.var 60) (.lit 2))) (.lit 6))) (by simp)]
      show BinOp.apply .add .W64 (g 39) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (g 60)
        (BinOp.apply .mul .W64 (g 60) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 6)) = _
      rw [kv 39 (by decide), add64, add64]
      congr 1
      rw [ProverAsm.Bus.X64.ProductsInto.Kernel.shl64 _ (by decide), e60]
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low, ext, BitVec.setWidth_eq, BitVec.toNat_shiftLeft, BitVec.toNat_add,
        BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    · rw [sumAt_self]
      exact accInv_zero fun j hj => by
        rw [lkAll_eval t142_acc (j := j) (T := .lit 0) (List.mem_map.mpr ⟨j, hj, rfl⟩)]; rfl

omit [Host] in
theorem BlkInv.congr {p0 p : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (h : ∀ j ∈ allG ++ [60, 61, 63], g' j = g j)
    (hK : BlkInv R fullPairs index identity eq values m0 p0 p g d) :
    BlkInv R fullPairs index identity eq values m0 p0 p g' d' := by
  have ha : ∀ j ∈ allG, g' j = g j := fun j hj => h j (List.mem_append_left _ hj)
  exact ⟨hK.run.congr fun j hj => ha j (invG_allG j hj), hK.w.congr ha,
    by rw [h 60 (by decide)]; exact hK.cur, hK.le, by rw [ha 33 (by decide)]; exact hK.lt,
    by rw [h 61 (by decide)]; exact hK.r9, by rw [h 63 (by decide), ha 39 (by decide)]; exact hK.rbx⟩

theorem pos_small (hI : Inp S R fullPairs identity eq values index m0) {p0 p : Nat} {g : Nat → BitVec 64}
    {d : MachineData} (hK : BlkInv R fullPairs index identity eq values m0 p0 p g d) : p < 2 ^ 56 :=
  small_pos hI (lt_of_lt_of_le (lt_of_lt_of_le hK.lt (by rw [hK.w.bend]; exact eq.blockEnd_le _ _)) hK.run.eW)

/-- **The pair's aliases**: its scalars at RBX less 184, its low factor at `loAt`. -/
theorem pair_alias (hI : Inp S R fullPairs identity eq values index m0) {c : Cut2}
    (hr : c.rs = loopRs ++ pairRs) (ha : c.aliases = pairAl) {p0 p : Nat} {g : Nat → BitVec 64} {d : MachineData}
    (hK : BlkInv R fullPairs index identity eq values m0 p0 p g d) (h20 : g 20 = qA m0 + BitVec.ofNat 64 (192 * p))
    (h21 : g 21 = loA m0 + BitVec.ofNat 64 (24 * (p % 2 ^ eq.loBits))) (d' : MachineData) :
    ∀ q ∈ c.aliases, q.1.eval (c.envAt k g d') = (c.envAt k g d').base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rw [ha] at hq
  simp only [pairAl, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show g 63 = (c.envAt k g d').base 5 + BitVec.ofInt 64 184
    rw [base_of (j := 20) (n := 192) (by rw [hr]; rfl), h20, hK.rbx, hK.run.rows]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show BitVec.ofInt 64 184 = BitVec.ofNat 64 184 from rfl]
    omega
  · rw [base_of (j := 21) (n := 24) (by rw [hr]; rfl), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, h21]
    exact loAt_val hK.run.lb.loP hK.run.lb.mask (ofNat_of_toNat hK.run.lb.bits) hI.bits hK.cur

/-- Where the pair loop's head goes. -/
@[expose] def Head0 (R fullPairs index : Nat) (identity : List (Nat × Nat)) (eq : SplitEq) (values : Array E)
    (m0 : MachineData) (p0 p : Nat) (g0 : Nat → BitVec 64) (st : MachineState) : Prop :=
  AtStop st ∨ ∃ g, AtR k S m0 b0 (QB R fullPairs index identity eq values m0 p0 p Fb0) g st ∧ g 42 = g0 42

/-- **The pair loop's head**: the pair's bounds checked (a panic otherwise), its body. -/
theorem h0_step (hp : Placed code k) (hI : Inp S R fullPairs identity eq values index m0) (hS : 736 ≤ S)
    {p0 p : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtR k S m0 h0 (QH R fullPairs index identity eq values m0 p0 p) g st) :
    Eventually (step1 Host.exe) (Head0 (k := k) (S := S) R fullPairs index identity eq values m0 p0 p g) st := by
  have hS' : 728 ≤ S := by omega
  obtain ⟨hK, hacc⟩ := hA.p.2
  have hR := hK.run
  have hB := hR.lb
  have hAd : ∀ q ∈ h0.dirty, q = (0, 0, 728) := fun q hq => by simpa [h0, mkL, dirtyB] using hq
  have pnc : ∀ {i r : Nat} {st' : MachineState} {Sy : SState} {σ : List (Nat × Sym)},
      Match (h0.envAt k g st.data) Sy st'.data → st'.pc = Host.addrOf (k + (pnc i r).i) →
      edgeOk2 σ h0 (pnc i r) 4 Sy dirtyB = true → σ.lookup 106 = some (.ptr 0 (-8)) →
      AtR k S m0 (pnc i r) (fun _ _ => True) (gOf σ (h0.envAt k g st.data)) st' :=
    fun hm hpc hok h106 => to_pnc hI hS hA rfl hAd rfl hm hpc hok h106
  refine At2.walk hp hA (cuts := [b0.i, p937.i, p942.i, p948.i]) (jt := jt) w180
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_,
      fun st' ⟨hm, _, hpc⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_, fun st' ⟨hm, _, hpc⟩ => ?_,
      fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact (p942_step hp (pnc hm hpc e180_942 rfl)).mono fun _ h => .inl h
  · exact (p948_step hp (pnc hm hpc e180_948 rfl)).mono fun _ h => .inl h
  · exact (p937_step hp (pnc hm hpc e180_937a rfl)).mono fun _ h => .inl h
  · exact (p937_step hp (pnc hm hpc e180_937b rfl)).mono fun _ h => .inl h
  · exact (p937_step hp (pnc hm hpc e180_937c rfl)).mono fun _ h => .inl h
  · exact (p937_step hp (pnc hm hpc e180_937d rfl)).mono fun _ h => .inl h
  · -- the pair's body
    set env := h0.envAt k g st.data
    have hbits := hI.bits
    have g41 : g 41 = BitVec.ofNat 64 eq.loBits := ofNat_of_toNat hB.bits
    have hidx : (idxS.eval env).toNat = p % 2 ^ eq.loBits := by
      show (BinOp.apply .and .W64 (UnOp.apply .not .W64 (g 47)) (g 60)).toNat = _
      rw [hB.mask, g41, idx_toNat _ hbits, hK.cur]
    have hp56 := pos_small hI hK
    have e61 : (g 61).toNat = 8 * p := by rw [hK.r9, BitVec.toNat_ofNat]; omega
    have c7 := hc.1
    beta_reduce at c7
    change (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 61) (BitVec.ofNat 64 7)) (g 62)) = false at c7
    rw [ult64, add64, BitVec.toNat_add, e61, hR.cnt] at c7
    simp only [Bool.not_eq_false', decide_eq_true_eq, BitVec.toNat_ofNat] at c7
    have hsz : 8 * p + 8 ≤ values.size := by omega
    have ci := hc.2.2.2.2.2.1
    beta_reduce at ci
    change (!CmpOp.apply .ult .W64 (idxS.eval env) (g 32)) = false at ci
    rw [ult64, hidx, hB.loN] at ci
    simp only [Bool.not_eq_false', decide_eq_true_eq] at ci
    have hok := e180_201
    have ht := t180_201
    simp only [Bool.and_eq_true] at ht
    obtain ⟨hl, hkp⟩ := ht
    set σ := σE w180.S5 b0 5 37
    have kv : ∀ j ∈ lbG ++ totG ++ runG ++ itG ++ blkG ++ [60, 61, 63] ++ accG, gOf σ env j = g j :=
      fun j hj => by rw [keeps_eval hkp hj]; rfl
    have hall : ∀ j ∈ allG, gOf σ env j = g j := fun j hj => kv j (by
      simp only [allG, List.mem_append] at hj ⊢; tauto)
    have g20 : gOf σ env 20 = qA m0 + BitVec.ofNat 64 (192 * p) := by
      rw [lkAll_eval hl (j := 20) (T := .bin .sub .W64 (.var 63) (.lit 184)) (by simp)]
      show BinOp.apply .sub .W64 (g 63) (BitVec.ofNat 64 184) = _
      rw [sub64, hK.rbx, hR.rows]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have g21 : gOf σ env 21 = loA m0 + BitVec.ofNat 64 (24 * (p % 2 ^ eq.loBits)) := by
      rw [lkAll_eval hl (j := 21) (T := loAt) (by simp)]
      exact loAt_val hB.loP hB.mask g41 hbits hK.cur
    have hK' : BlkInv R fullPairs index identity eq values m0 p0 p (gOf σ env) st'.data :=
      hK.congr fun j hj => kv j (by simp only [allG, List.mem_append] at hj ⊢; tauto)
    have hdrop : b0.rs.drop 5 = [(20, 192), (21, 24)] := rfl
    have hf := fixed_next (env := env) hA.fixed rfl (edge_low hok)
    have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    refine .done _ (.inr ⟨_, rstep (B := b0) hI hS' hA rfl rfl hAd (List.mem_singleton_self _) rfl rfl rfl hm hpc hok
      (fresh_obj hI hS' hk hf rfl rfl (by decide) (by decide) rfl (by
        rw [hdrop]; intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · refine ⟨?_, by decide⟩
          rw [g20]
          exact obj_sub hI (o := (qA m0, 24 * values.size)) (by simp [objs]) (t := 192 * p) (by simp only; omega)
            (by decide)
        · refine ⟨?_, by decide⟩
          rw [g21]
          exact obj_sub hI (o := (loA m0, 24 * eq.lo.size)) (by simp [objs]) (t := 24 * (p % 2 ^ eq.loBits))
            (by simp only; omega) (by decide)))
      (pair_alias hI rfl rfl hK' g20 g21 _)
      ⟨hK', hsz, ci, g20, g21,
        fun q hq => by
          simp only [Fb0, Fh0, List.mem_map] at hq
          obtain ⟨a, -, rfl⟩ := hq
          trivial,
        accInv_congr (fun j hj => kv j (by simp only [List.mem_append]; exact .inr hj)) hacc⟩,
      hall 42 (by decide)⟩)

end

end ProverAsm.Bus.X64.Rms
