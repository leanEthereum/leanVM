module

public import ProverAsm.Commit.X64.RunLayers.Lone.Add239
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.RunLayers.Lone.Cuts
public meta import ProverAsm.Commit.X64.RunLayers.Lone.AddKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure4

/-!
# The lone-layer closure: the add loop sixteen lanes at a time (`c265`)

Each of `w265`'s five leaves xors the sixteen words of the top row's chunk into the bottom row's,
then: the next sixteen lanes (`c265`); at the row's end the return (the last row pair) or the next
row's head (`c239`); else the rest of the row, four lanes at a time (`c294`, `n mod 16 ≥ 4`) or one
(`c311`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Lone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.RunLayersClosure4 LeanVM.Parameters

set_option Elab.async false

sym_walk w265 := run code (jumpTable code) cuts c265.i c265.S

@[expose] public section

/-- The top row from `n` rounded down to 16 (ghost `40`) on. -/
def top16S : Sym := .bin .add .W64 (.var 38) (.bin .mul .W64 (.var 40) (.lit 8))

/-- The bottom row from `n` rounded down to 16 on. -/
def bot16S : Sym := .bin .add .W64 top16S (.var 39)

def σ265_265 : List (Nat × Sym) := [(70, .bin .sub .W64 (.var 70) (.lit 18446744073709551488)),
  (71, .bin .add .W64 (.lit 18446744073709551600) (.var 71)), (72, .bin .add .W64 (.var 72) (.lit 128)),
  (73, .bin .add .W64 (.var 73) (.lit 128))]
def σ265_239 : List (Nat × Sym) := [(30, .bin .add .W64 (.var 30) (.lit 1)),
  (37, .bin .add .W64 (.var 46) (.var 37)), (38, .bin .add .W64 (.var 46) (.var 38))]
def σ265_311 : List (Nat × Sym) := [(72, top16S), (73, bot16S), (78, top16S), (79, bot16S),
  (80, .bin .sub .W64 (.var 31) (.var 40)), (81, .lit 0)]
def σ265_294 : List (Nat × Sym) := [(72, top16S), (73, bot16S), (74, .lit 0),
  (75, .bin .sub .W64 (.var 41) (.var 40)), (76, top16S), (77, bot16S)]

theorem e265_265 : edgeOkF 18 σ265_265 c265 c265 13 w265.S0 [(14, 0, 128)] = true := by heavy_decide
theorem x265_1 : exitOk 48 c265.toCut w265.S1 (.var 16) [(14, 0, 128)] = true := by heavy_decide
theorem e265_239 : edgeOkF 18 σ265_239 c265 c239 13 w265.S2 [(14, 0, 128)] = true := by heavy_decide
theorem e265_311 : edgeOkF 18 σ265_311 c265 c311 13 w265.S3 [(14, 0, 128)] = true := by heavy_decide
theorem e265_294 : edgeOkF 18 σ265_294 c265 c294 13 w265.S4 [(14, 0, 128)] = true := by heavy_decide
theorem c265_265 : [(0, 0, 48), (4, 0, 296)].all (covered σ265_265 [] c265 c265) = true := by decide
theorem c265_239 : [(0, 0, 48), (4, 0, 296)].all (covered σ265_239 [] c265 c239) = true := by decide
theorem c265_311 : [(0, 0, 48), (4, 0, 296)].all (covered σ265_311 [] c265 c311) = true := by decide
theorem c265_294 : [(0, 0, 48), (4, 0, 296)].all (covered σ265_294 [] c265 c294) = true := by decide
theorem w265_0 : ∀ t < 16, ∀ u < 8, findWrite 14 (8 * t + u) w265.S0.mem = some (xorS t, u) := by
  heavy_decide
theorem w265_1 : ∀ t < 16, ∀ u < 8, findWrite 14 (8 * t + u) w265.S1.mem = some (xorS t, u) := by
  heavy_decide
theorem w265_2 : ∀ t < 16, ∀ u < 8, findWrite 14 (8 * t + u) w265.S2.mem = some (xorS t, u) := by
  heavy_decide
theorem w265_3 : ∀ t < 16, ∀ u < 8, findWrite 14 (8 * t + u) w265.S3.mem = some (xorS t, u) := by
  heavy_decide
theorem w265_4 : ∀ t < 16, ∀ u < 8, findWrite 14 (8 * t + u) w265.S4.mem = some (xorS t, u) := by
  heavy_decide

section
variable [Host] {k S : Nat} {a : LoneArgs} {m0 : MachineData}

omit [Host] in
/-- The top row from `n` rounded down to 16 on. -/
theorem top16_eval [Kraken.Labels] {E : Env} (h40 : E.vars 40 = BitVec.ofNat 64 (16 * (a.n / 16))) :
    top16S.eval E = E.vars 38 + BitVec.ofNat 64 (8 * (16 * (a.n / 16))) := by
  show BinOp.apply .add .W64 (E.vars 38) (BinOp.apply .mul .W64 (E.vars 40) (BitVec.ofNat 64 8)) = _
  rw [add64, mul64, h40, ← BitVec.ofNat_mul, Nat.mul_comm 8]

/-- The cuts `c265`'s walk reaches. -/
def After265 (k S : Nat) (a : LoneArgs) (m0 : MachineData) (st : MachineState) : Prop :=
  Fin S a m0 st ∨ (∃ g, At2 k m0 48 (OutB S a m0) (HB a) c265 (P265 S a m0) g st) ∨
    (∃ g, At2 k m0 48 (OutB S a m0) (HB a) c239 (P239 S a m0) g st) ∨
    (∃ g, At2 k m0 48 (OutB S a m0) (HB a) c294 (P294 S a m0) g st) ∨
    (∃ g, At2 k m0 48 (OutB S a m0) (HB a) c311 (P311 S a m0) g st)

set_option maxHeartbeats 1000000 in
/-- **Sixteen lanes on the add path.** -/
theorem c265_step (hp : Placed code k) (h : LonePre S a m0) (hS : 400 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (OutB S a m0) (HB a) c265 (P265 S a m0) g st) :
    Eventually (step1 Host.exe) (After265 k S a m0) st := by
  obtain ⟨⟨hb0, hG⟩, hadd, htw, j, hj, c, hrow, hc16, hcn, h72, h70, h71, h73, hrows⟩ := hA.p
  have hn16 : 16 * (a.n / 16) ≤ a.n := Nat.mul_div_le _ _
  have hnw : a.n < 2 ^ 64 := (pre_nums h).2.2.2.2.2.2.1
  have hhw : a.half < 2 ^ 64 := (pre_nums h).2.2.2.2.2.1
  have hbnw := blk_nw h
  have hbe := (nums a h).1
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := hA.fixed.base_eq
  have h5 : g 5 = a.env := (hA.fixed.regs .rdi).trans (pre_parts h).2.2.1
  have hRA := R_two (B := c265.toCut) rfl h17 h5 hG
  obtain ⟨e72, e73⟩ := chunk_at hadd hrow h72 h73
  obtain ⟨-, t73, -, -, b73⟩ := place h hj (show c + 16 ≤ a.n by omega) (by decide) e72 e73
  let E := c265.envAt k g st.data
  have h13 : E.regions[13]? = some (a.blk + BitVec.ofNat 64 (8 * (j * a.n + c)), 128) := by
    show (c265.regions g)[13]? = _
    rw [hRA, ← e72]
    rfl
  have h14 : E.regions[14]? = some (a.blk + BitVec.ofNat 64 (8 * ((a.half + j) * a.n + c)), 128) := by
    show (c265.regions g)[14]? = _
    rw [hRA, ← e73]
    rfl
  have hblk : ∀ {l : List (Nat × Nat × Nat)},
      l.all (fun q => q.1 == 14 && decide (q.2.2 ≤ 128)) = true →
      ∀ x, InLim E l x → InRange a.blk (8 * a.be) x := fun hl =>
    inBlk14 h14 (by rw [← e73, t73]; omega) (by rw [← e73]; omega) hbnw hl
  have hlim : ∀ x, InLim E [(14, 0, 128)] x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x :=
    fun x hx => .inl (hblk (by decide) x hx)
  have hchunk : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      (∀ t < 16, ∀ u < 8, findWrite 14 (8 * t + u) Sy.mem = some (xorS t, u)) →
      writesWithin Sy [(14, 0, 128)] = true → Rows a m0.dmem st'.data.dmem j (c + 16) :=
    fun hm hw hl => Rows.chunk hm hA.wf hrows htw hj (by omega) hbnw hbe h13 h14 (by decide) hw hl
  have hcount : ∀ b : Bool, (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64
      (BitVec.ofNat 64 18446744073709551600) (g 71)) (BitVec.ofNat 64 0)) = b →
      (c + 16 = 16 * (a.n / 16) ↔ b = false) := fun b hb => by
    rw [eq64, add64, h71, show (18446744073709551600 : Nat) = 2 ^ 64 - 16 from rfl,
      add_neg_ofNat (by omega) (by omega) (by decide), ofNat_beq (by omega) (by decide)] at hb
    subst hb
    simp only [Bool.not_eq_false', decide_eq_true_eq]
    omega
  have hrow1 : ∀ b : Bool, CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 30) (BitVec.ofNat 64 1))
      (g 32) = b → (j + 1 = a.half ↔ b = true) := fun b hb => by
    rw [eq64, add64, hrow.1, hadd.2.1, ← BitVec.ofNat_add, ofNat_beq (by omega) hhw] at hb
    subst hb
    simp
  have hend : ∀ b : Bool, CmpOp.apply .eq .W64 (g 31) (g 40) = b →
      (a.n = 16 * (a.n / 16) ↔ b = true) := fun b hb => by
    rw [eq64, hadd.1, hadd.2.2.2.1, ofNat_beq hnw (by omega)] at hb
    subst hb
    simp
  have htail : ∀ b : Bool, CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 31) (BitVec.ofNat 64 12))
      (BitVec.ofNat 64 0) = b → (a.n % 16 < 4 ↔ b = true) := fun b hb => by
    rw [hadd.1, eq_and12] at hb
    subst hb
    simp
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w265
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the next sixteen lanes
    have hc32 : c + 32 ≤ 16 * (a.n / 16) := by
      have := (hcount _ hc.1).not.mpr (by simp)
      omega
    have hl : ∀ i < 70, gOf σ265_265 E i = g i := fun i hi => gOf_below hi (by decide)
    have g72' : gOf σ265_265 E 72 = a.blk + BitVec.ofNat 64 (8 * (j * a.n + (c + 16))) := by
      show BinOp.apply .add .W64 (g 72) (BitVec.ofNat 64 128) = _
      rw [add64, e72, addr_add]
      congr 2
    have g73' : gOf σ265_265 E 73 =
        a.blk + BitVec.ofNat 64 (8 * ((a.half + j) * a.n + (c + 16))) := by
      show BinOp.apply .add .W64 (g 73) (BitVec.ofNat 64 128) = _
      rw [add64, e73, addr_add]
      congr 2
    have g70' : gOf σ265_265 E 70 = gOf σ265_265 E 72 + 96#64 := by
      show BinOp.apply .sub .W64 (g 70) (BitVec.ofNat 64 18446744073709551488) =
        BinOp.apply .add .W64 (g 72) (BitVec.ofNat 64 128) + 96#64
      rw [sub64, add64, h70, BitVec.sub_eq_add_neg,
        show -BitVec.ofNat 64 18446744073709551488 = 128#64 from by decide]
      ac_rfl
    obtain ⟨-, -, p1, p2, p3⟩ := place h hj (show c + 16 + 16 ≤ a.n by omega) (by decide) g72' g73'
    refine .done _ (.inr (.inl (to_loop h hS hA hb0 hG hm hpc e265_265 hlim
      (cov_loop (fr := [(0, 0, 48), (4, 0, 296)]) (l := [(14, 0, 128)]) rfl c265_265
        (fun x hx => hblk (by decide) x hx))
      rfl rfl rfl rfl hl p1 p2 p3 ?_ ?_ fun hb' hG' => ?_)))
    · rw [show BitVec.ofInt 64 96 = 96#64 from by decide]
      exact g70'
    · show BinOp.apply .add .W64 (gOf σ265_265 E 70) (gOf σ265_265 E 39) = _
      rw [add64, g70', hl 39 (by omega), show BitVec.ofInt 64 96 = 96#64 from by decide]
      show BinOp.apply .add .W64 (g 72) (BitVec.ofNat 64 128) + 96#64 + g 39 =
        BinOp.apply .add .W64 (g 73) (BitVec.ofNat 64 128) + 96#64
      rw [add64, add64, h73]
      ac_rfl
    · refine ⟨⟨hb', hG'⟩, hadd.of_low hl, htw, j, hj, c + 16, hrow.of_low hl, by omega, by omega,
        ?_, g70', ?_, ?_, hchunk hm w265_0 (writes_of_edgeOkF e265_265)⟩
      · show BinOp.apply .add .W64 (g 72) (BitVec.ofNat 64 128) = gOf σ265_265 E 38 + _
        rw [add64, hl 38 (by omega), h72, addr_add]
        congr 2
      · show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551600) (g 71) = _
        rw [add64, h71, show (18446744073709551600 : Nat) = 2 ^ 64 - 16 from rfl,
          add_neg_ofNat (by omega) (by omega) (by decide), Nat.sub_sub]
      · show BinOp.apply .add .W64 (g 73) (BitVec.ofNat 64 128) =
          BinOp.apply .add .W64 (g 72) (BitVec.ofNat 64 128) + gOf σ265_265 E 39
        rw [add64, add64, h73, hl 39 (by omega)]
        ac_rfl
  · -- the row's end, the last row pair: the return
    have hj1 := (hrow1 _ hc.1).mpr rfl
    have hne := (hend _ hc.2.1).mpr rfl
    have hcl := (hcount _ hc.2.2.1).mpr rfl
    have hr := hchunk hm w265_1 (writes_of_exitOk x265_1)
    rw [show c + 16 = a.n by omega] at hr
    have hr' := hr.next
    rw [hj1] at hr'
    exact .done _ (.inl (ret_fin hA hb0 hm hpc x265_1 hlim hr'))
  · -- the row's end: the next row's head
    have hj1 : j + 1 < a.half := by
      have := (hrow1 _ hc.1).not.mpr (by simp)
      omega
    have hne := (hend _ hc.2.1).mpr rfl
    have hcl := (hcount _ hc.2.2.1).mpr rfl
    have hr := hchunk hm w265_2 (writes_of_edgeOkF e265_239)
    rw [show c + 16 = a.n by omega] at hr
    have hl : ∀ i < 30, gOf σ265_239 E i = g i := fun i hi => gOf_below hi (by decide)
    refine .done _ (.inr (.inr (.inl (to_c239 h hS hA hb0 hG hm hpc e265_239 hlim
      (cov_loop (fr := [(0, 0, 48), (4, 0, 296)]) (l := [(14, 0, 128)]) rfl c265_239
        (fun x hx => hblk (by decide) x hx))
      (fun i hi => hl i (by omega)) fun hb' hG' => ?_))))
    have g38' : gOf σ265_239 E 38 = a.blk + BitVec.ofNat 64 (8 * ((j + 1) * a.n)) := by
      show BinOp.apply .add .W64 (g 46) (g 38) = _
      rw [add64, hadd.2.2.2.2.2.2.2, hrow.2.1, BitVec.add_comm, addr_add]
      congr 2
      rw [Nat.add_mul, Nat.one_mul]
      omega
    refine ⟨⟨hb', hG'⟩, hadd, htw, by omega, j + 1, hj1, ⟨?_, g38', ?_⟩, hr.next⟩
    · show BinOp.apply .add .W64 (g 30) (BitVec.ofNat 64 1) = _
      rw [add64, hrow.1, ← BitVec.ofNat_add]
    · show BinOp.apply .add .W64 (g 46) (g 37) = BinOp.apply .add .W64 (g 46) (g 38) + _
      rw [add64, add64, hrow.2.2]
      ac_rfl
  · -- one lane at a time
    have htl := (htail _ hc.1).mpr rfl
    have hne : a.n ≠ 16 * (a.n / 16) := fun he => by
      have := (hend _ hc.2.1).mp he
      exact absurd this (by simp)
    have hcl := (hcount _ hc.2.2.1).mpr rfl
    have h4 : 4 * (a.n / 4) = 16 * (a.n / 16) := by omega
    have hl : ∀ i < 70, gOf σ265_311 E i = g i := fun i hi => gOf_below hi (by decide)
    have et : top16S.eval E = a.blk + BitVec.ofNat 64 (8 * (j * a.n + (c + 16))) := by
      rw [top16_eval hadd.2.2.2.1, show E.vars 38 = g 38 from rfl, hrow.2.1, addr_add]
      congr 2
      omega
    have eb : bot16S.eval E = a.blk + BitVec.ofNat 64 (8 * ((a.half + j) * a.n + (c + 16))) := by
      show BinOp.apply .add .W64 (top16S.eval E) (g 39) = _
      rw [add64, et, hadd.2.2.1, addr_add]
      congr 2
      rw [Nat.add_mul, Nat.mul_comm a.half a.n]
      ring
    obtain ⟨-, -, p1, p2, p3⟩ := place h hj (show c + 16 + 1 ≤ a.n by omega) (by decide) et eb
    refine .done _ (.inr (.inr (.inr (.inr (to_loop h hS hA hb0 hG hm hpc e265_311 hlim
      (cov_loop (fr := [(0, 0, 48), (4, 0, 296)]) (l := [(14, 0, 128)]) rfl c265_311
        (fun x hx => hblk (by decide) x hx))
      rfl rfl rfl rfl hl p1 p2 p3 ?_ ?_ fun hb' hG' => ?_)))))
    · show BinOp.apply .add .W64 (top16S.eval E) (BinOp.apply .mul .W64 (BitVec.ofNat 64 0)
        (BitVec.ofNat 64 8)) = top16S.eval E + _
      rw [add64, mul64]
      simp
    · show BinOp.apply .add .W64 (bot16S.eval E) (BinOp.apply .mul .W64 (BitVec.ofNat 64 0)
        (BitVec.ofNat 64 8)) = bot16S.eval E + _
      rw [add64, mul64]
      simp
    · refine ⟨⟨hb', hG'⟩, hadd.of_low hl, htw, j, hj, c + 16, hrow.of_low hl, by omega, by omega,
        ?_, ?_, ?_, rfl, ?_, rfl, hchunk hm w265_3 (writes_of_edgeOkF e265_311)⟩
      · show BitVec.ofNat 64 0 = _
        congr 1
        omega
      · show BinOp.apply .sub .W64 (g 31) (g 40) = _
        rw [sub64, hadd.1, hadd.2.2.2.1, ofNat_sub hn16 hnw, h4]
      · show top16S.eval E = gOf σ265_311 E 38 + _
        rw [top16_eval hadd.2.2.2.1, hl 38 (by omega), h4]
        rfl
      · show top16S.eval E = gOf σ265_311 E 38 + _
        rw [top16_eval hadd.2.2.2.1, hl 38 (by omega), hcl]
        rfl
  · -- four lanes at a time
    have htl : 4 ≤ a.n % 16 := by
      have := (htail _ hc.1).not.mpr (by simp)
      omega
    have hne : a.n ≠ 16 * (a.n / 16) := fun he => by
      have := (hend _ hc.2.1).mp he
      exact absurd this (by simp)
    have hcl := (hcount _ hc.2.2.1).mpr rfl
    have h4 : 16 * (a.n / 16) + 4 ≤ 4 * (a.n / 4) := by omega
    have hl : ∀ i < 70, gOf σ265_294 E i = g i := fun i hi => gOf_below hi (by decide)
    have et : top16S.eval E = a.blk + BitVec.ofNat 64 (8 * (j * a.n + (c + 16))) := by
      rw [top16_eval hadd.2.2.2.1, show E.vars 38 = g 38 from rfl, hrow.2.1, addr_add]
      congr 2
      omega
    have eb : bot16S.eval E = a.blk + BitVec.ofNat 64 (8 * ((a.half + j) * a.n + (c + 16))) := by
      show BinOp.apply .add .W64 (top16S.eval E) (g 39) = _
      rw [add64, et, hadd.2.2.1, addr_add]
      congr 2
      rw [Nat.add_mul, Nat.mul_comm a.half a.n]
      ring
    obtain ⟨-, -, p1, p2, p3⟩ := place h hj (show c + 16 + 4 ≤ a.n by omega) (by decide) et eb
    refine .done _ (.inr (.inr (.inr (.inl (to_loop h hS hA hb0 hG hm hpc e265_294 hlim
      (cov_loop (fr := [(0, 0, 48), (4, 0, 296)]) (l := [(14, 0, 128)]) rfl c265_294
        (fun x hx => hblk (by decide) x hx))
      rfl rfl rfl rfl hl p1 p2 p3 ?_ ?_ fun hb' hG' => ?_)))))
    · show BinOp.apply .add .W64 (top16S.eval E) (BinOp.apply .mul .W64 (BitVec.ofNat 64 0)
        (BitVec.ofNat 64 8)) = top16S.eval E + _
      rw [add64, mul64]
      simp
    · show BinOp.apply .add .W64 (bot16S.eval E) (BinOp.apply .mul .W64 (BitVec.ofNat 64 0)
        (BitVec.ofNat 64 8)) = bot16S.eval E + _
      rw [add64, mul64]
      simp
    · refine ⟨⟨hb', hG'⟩, hadd.of_low hl, htw, j, hj, c + 16, hrow.of_low hl, by omega, by omega,
        by omega, ?_, ?_, ?_, rfl, ?_, rfl, hchunk hm w265_4 (writes_of_edgeOkF e265_294)⟩
      · show BitVec.ofNat 64 0 = _
        congr 1
        omega
      · show BinOp.apply .sub .W64 (g 41) (g 40) = _
        rw [sub64, hadd.2.2.2.2.1, hadd.2.2.2.1, ofNat_sub (by omega) (by omega)]
      · show top16S.eval E = gOf σ265_294 E 38 + _
        rw [top16_eval hadd.2.2.2.1, hl 38 (by omega)]
        rfl
      · show top16S.eval E = gOf σ265_294 E 38 + _
        rw [top16_eval hadd.2.2.2.1, hl 38 (by omega), hcl]
        rfl

end

end

end ProverAsm.Commit.X64.RunLayers.Lone
