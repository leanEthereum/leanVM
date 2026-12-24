module

public import ProverAsm.Commit.X64.RunLayers.Lone.Add265
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.RunLayers.Lone.Cuts
public meta import ProverAsm.Commit.X64.RunLayers.Lone.AddKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure4

/-!
# The lone-layer closure: the add loop four lanes at a time (`c294`)

Each of `w294`'s four leaves xors the four words of the top row's chunk into the bottom row's,
then: the next four lanes (`c294`); at `n` rounded down to 4, the row's end (the return after the
last row pair, else the next row's head `c239`) or its last lanes, one at a time (`c311`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Lone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.RunLayersClosure4 LeanVM.Parameters

set_option Elab.async false

sym_walk w294 := run code (jumpTable code) cuts c294.i c294.S

@[expose] public section

/-- The top row from `n` rounded down to 4 (ghost `41`) on. -/
def top4S : Sym := .bin .add .W64 (.var 38) (.bin .mul .W64 (.var 41) (.lit 8))

/-- The bottom row from `n` rounded down to 4 on. -/
def bot4S : Sym := .bin .add .W64 top4S (.var 39)

def σ294_294 : List (Nat × Sym) := [(72, .bin .add .W64 (.var 72) (.lit 32)),
  (73, .bin .add .W64 (.var 73) (.lit 32)), (74, .bin .add .W64 (.lit 4) (.var 74))]
def σ294_311 : List (Nat × Sym) := [(72, top4S), (73, bot4S), (78, top4S), (79, bot4S),
  (80, .bin .sub .W64 (.var 31) (.var 41)), (81, .lit 0)]

theorem e294_294 : edgeOkF 18 σ294_294 c294 c294 13 w294.S0 [(14, 0, 32)] = true := by decide +kernel
theorem x294_1 : exitOk 48 c294.toCut w294.S1 (.var 16) [(14, 0, 32)] = true := by decide +kernel
theorem e294_239 : edgeOkF 18 σNext c294 c239 13 w294.S2 [(14, 0, 32)] = true := by decide +kernel
theorem e294_311 : edgeOkF 18 σ294_311 c294 c311 13 w294.S3 [(14, 0, 32)] = true := by decide +kernel
theorem c294_294 : [(0, 0, 48), (4, 0, 296)].all (covered σ294_294 [] c294 c294) = true := by decide
theorem c294_239 : [(0, 0, 48), (4, 0, 296)].all (covered σNext [] c294 c239) = true := by decide
theorem c294_311 : [(0, 0, 48), (4, 0, 296)].all (covered σ294_311 [] c294 c311) = true := by decide
theorem w294_0 : ∀ t < 4, ∀ u < 8, findWrite 14 (8 * t + u) w294.S0.mem = some (xorS t, u) := by
  decide +kernel
theorem w294_1 : ∀ t < 4, ∀ u < 8, findWrite 14 (8 * t + u) w294.S1.mem = some (xorS t, u) := by
  decide +kernel
theorem w294_2 : ∀ t < 4, ∀ u < 8, findWrite 14 (8 * t + u) w294.S2.mem = some (xorS t, u) := by
  decide +kernel
theorem w294_3 : ∀ t < 4, ∀ u < 8, findWrite 14 (8 * t + u) w294.S3.mem = some (xorS t, u) := by
  decide +kernel

section
variable [Host] {k S : Nat} {a : LoneArgs} {m0 : MachineData}

omit [Host] in
/-- The top row from `n` rounded down to 4 on. -/
theorem top4_eval [Kraken.Labels] {E : Env} (h41 : E.vars 41 = BitVec.ofNat 64 (4 * (a.n / 4))) :
    top4S.eval E = E.vars 38 + BitVec.ofNat 64 (8 * (4 * (a.n / 4))) := by
  show BinOp.apply .add .W64 (E.vars 38) (BinOp.apply .mul .W64 (E.vars 41) (BitVec.ofNat 64 8)) = _
  rw [add64, mul64, h41, ← BitVec.ofNat_mul, Nat.mul_comm 8]

/-- The cuts `c294`'s walk reaches. -/
def After294 (k S : Nat) (a : LoneArgs) (m0 : MachineData) (M : Nat) (st : MachineState) : Prop :=
  Fin S a m0 st ∨ (∃ g, At2 k m0 48 (OutB S a m0) (HB a) c294 (P294 S a m0) g st ∧ μ294 a g < M) ∨
    (∃ g, At2 k m0 48 (OutB S a m0) (HB a) c239 (P239 S a m0) g st ∧ μHead a g < M) ∨
    (∃ g, At2 k m0 48 (OutB S a m0) (HB a) c311 (P311 S a m0) g st ∧ μ311 a g < M)

set_option maxHeartbeats 1000000 in
/-- **Four lanes on the add path.** -/
theorem c294_step (hp : Placed code k) (h : LonePre S a m0) (hS : 400 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (OutB S a m0) (HB a) c294 (P294 S a m0) g st) :
    Eventually (step1 Host.exe) (After294 k S a m0 (μ294 a g)) st := by
  obtain ⟨⟨hb0, hG⟩, hadd, htw, j, hj, c, hrow, hc4, hc16, hcn, h74, h75, h76, h77, h72, h73,
    hrows⟩ := hA.p
  have hn4 : 4 * (a.n / 4) ≤ a.n := Nat.mul_div_le _ _
  have hnw : a.n < 2 ^ 64 := (pre_nums h).2.2.2.2.2.2.1
  have hhw : a.half < 2 ^ 64 := (pre_nums h).2.2.2.2.2.1
  have hbnw := blk_nw h
  have hbe := (nums a h).1
  have t74 : (g 74).toNat = c - 16 * (a.n / 16) := by
    rw [h74, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := hA.fixed.base_eq
  have h5 : g 5 = a.env := (hA.fixed.regs .rdi).trans (pre_parts h).2.2.1
  have hRA := R_two (B := c294.toCut) rfl h17 h5 hG
  obtain ⟨e72, e73⟩ := chunk_at hadd hrow h72 h73
  obtain ⟨-, t73, -, -, b73⟩ := place h hj (show c + 4 ≤ a.n by omega) (by decide) e72 e73
  let E := c294.envAt k g st.data
  have h13 : E.regions[13]? = some (a.blk + BitVec.ofNat 64 (8 * (j * a.n + c)), 32) := by
    show (c294.regions g)[13]? = _
    rw [hRA, ← e72]
    rfl
  have h14 : E.regions[14]? = some (a.blk + BitVec.ofNat 64 (8 * ((a.half + j) * a.n + c)), 32) := by
    show (c294.regions g)[14]? = _
    rw [hRA, ← e73]
    rfl
  have hblk : ∀ {l : List (Nat × Nat × Nat)},
      l.all (fun q => q.1 == 14 && decide (q.2.2 ≤ 32)) = true →
      ∀ x, InLim E l x → InRange a.blk (8 * a.be) x := fun hl =>
    inBlk14 h14 (by rw [← e73, t73]; omega) (by rw [← e73]; omega) hbnw hl
  have hlim : ∀ x, InLim E [(14, 0, 32)] x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x :=
    fun x hx => .inl (hblk (by decide) x hx)
  have hchunk : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      (∀ t < 4, ∀ u < 8, findWrite 14 (8 * t + u) Sy.mem = some (xorS t, u)) →
      writesWithin Sy [(14, 0, 32)] = true → Rows a m0.dmem st'.data.dmem j (c + 4) :=
    fun hm hw hl => Rows.chunk hm hA.wf hrows htw hj (by omega) hbnw hbe h13 h14 (by decide) hw hl
  have hcount : ∀ b : Bool, (!CmpOp.apply .eq .W64 (g 75)
      (BinOp.apply .add .W64 (BitVec.ofNat 64 4) (g 74))) = b →
      (c + 4 = 4 * (a.n / 4) ↔ b = false) := fun b hb => by
    rw [eq64, add64, h75, h74, ← BitVec.ofNat_add, ofNat_beq (by omega) (by omega)] at hb
    subst hb
    simp only [Bool.not_eq_false', decide_eq_true_eq]
    omega
  have hend : ∀ b : Bool, CmpOp.apply .eq .W64 (g 31) (g 41) = b →
      (a.n = 4 * (a.n / 4) ↔ b = true) := fun b hb => by
    rw [eq64, hadd.1, hadd.2.2.2.2.1, ofNat_beq hnw (by omega)] at hb
    subst hb
    simp
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w294
    ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the next four lanes
    have hc8 : c + 8 ≤ 4 * (a.n / 4) := by
      have := (hcount _ hc.1).not.mpr (by simp)
      omega
    have hl : ∀ i < 70, gOf σ294_294 E i = g i := fun i hi => gOf_below hi (by decide)
    have g72' : gOf σ294_294 E 72 = a.blk + BitVec.ofNat 64 (8 * (j * a.n + (c + 4))) := by
      show BinOp.apply .add .W64 (g 72) (BitVec.ofNat 64 32) = _
      rw [add64, e72, addr_add]
      congr 2
    have g73' : gOf σ294_294 E 73 =
        a.blk + BitVec.ofNat 64 (8 * ((a.half + j) * a.n + (c + 4))) := by
      show BinOp.apply .add .W64 (g 73) (BitVec.ofNat 64 32) = _
      rw [add64, e73, addr_add]
      congr 2
    have g74' : gOf σ294_294 E 74 = BitVec.ofNat 64 (c + 4 - 16 * (a.n / 16)) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 4) (g 74) = _
      rw [add64, h74, ← BitVec.ofNat_add]
      congr 1
      omega
    have g72b : gOf σ294_294 E 72 = g 38 + BitVec.ofNat 64 (8 * (c + 4)) := by
      show BinOp.apply .add .W64 (g 72) (BitVec.ofNat 64 32) = _
      rw [add64, h72, addr_add]
      congr 2
    have g73b : gOf σ294_294 E 73 = gOf σ294_294 E 72 + g 39 := by
      show BinOp.apply .add .W64 (g 73) (BitVec.ofNat 64 32) =
        BinOp.apply .add .W64 (g 72) (BitVec.ofNat 64 32) + g 39
      rw [add64, add64, h73]
      ac_rfl
    have s13 : BinOp.apply .add .W64 (g 76) (BinOp.apply .mul .W64 (gOf σ294_294 E 74)
        (BitVec.ofNat 64 8)) = gOf σ294_294 E 72 := by
      rw [add64, mul64, g74', g72b, h76, ← BitVec.ofNat_mul, addr_add]
      congr 2
      omega
    obtain ⟨-, -, p1, p2, p3⟩ := place h hj (show c + 4 + 4 ≤ a.n by omega) (by decide) g72' g73'
    refine .done _ (.inr (.inl (At2.split (to_loop h hS hA hb0 hG hm hpc e294_294 hlim
      (cov_loop (fr := [(0, 0, 48), (4, 0, 296)]) (l := [(14, 0, 32)]) rfl c294_294
        (fun x hx => hblk (by decide) x hx))
      rfl rfl rfl rfl (fun i hi => hl i (by omega)) p1 p2 p3 ?_ ?_ fun hb' hG' => ?_))))
    · show BinOp.apply .add .W64 (g 76) (BinOp.apply .mul .W64 (gOf σ294_294 E 74)
        (BitVec.ofNat 64 8)) = _
      rw [s13, show BitVec.ofInt 64 0 = 0#64 from by decide, BitVec.add_zero]
    · show BinOp.apply .add .W64 (g 77) (BinOp.apply .mul .W64 (gOf σ294_294 E 74)
        (BitVec.ofNat 64 8)) = _
      rw [show BitVec.ofInt 64 0 = 0#64 from by decide, BitVec.add_zero, g73b, ← s13, add64,
        add64, h77]
      ac_rfl
    · refine ⟨⟨⟨hb', hG'⟩, hadd.of_low hl, htw, j, hj, c + 4, hrow.of_low hl, by omega, by omega,
        by omega, g74', h75, h76, h77, g72b.trans (by rw [hl 38 (by omega)]),
        g73b.trans (by rw [hl 39 (by omega)]), hchunk hm w294_0 (writes_of_edgeOkF e294_294)⟩, ?_⟩
      unfold μ294
      refine rowM_same (hl 30 (by omega)) ?_ (by omega)
      rw [g74', t74, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
  · -- the row's end, the last row pair: the return
    have hj1 := (lastRow hadd hrow hj hhw hc.1).mpr rfl
    have hne := (hend _ hc.2.1).mpr rfl
    have hcl := (hcount _ hc.2.2.1).mpr rfl
    have hr := hchunk hm w294_1 (writes_of_exitOk x294_1)
    rw [show c + 4 = a.n by omega] at hr
    have hr' := hr.next
    rw [hj1] at hr'
    exact .done _ (.inl (ret_fin hA hb0 hm hpc x294_1 hlim hr'))
  · -- the row's end: the next row's head
    have hj1 : j + 1 < a.half := by
      have := (lastRow hadd hrow hj hhw hc.1).not.mpr (by simp)
      omega
    have hne := (hend _ hc.2.1).mpr rfl
    have hcl := (hcount _ hc.2.2.1).mpr rfl
    have hr := hchunk hm w294_2 (writes_of_edgeOkF e294_239)
    rw [show c + 4 = a.n by omega] at hr
    have hl : ∀ i < 30, gOf σNext E i = g i := fun i hi => gOf_below hi (by decide)
    exact .done _ (.inr (.inr (.inl (At2.split (to_c239 h hS hA hb0 hG hm hpc e294_239 hlim
      (cov_loop (fr := [(0, 0, 48), (4, 0, 296)]) (l := [(14, 0, 32)]) rfl c294_239
        (fun x hx => hblk (by decide) x hx))
      (fun i hi => hl i (by omega)) fun hb' hG' => ⟨next_row hb' hG' hadd htw (by omega) hrow hj1 hr,
        rowM_next hrow.1 (next30 hrow.1) hj hhw _ _⟩)))))
  · -- the last lanes, one at a time
    have hne : a.n ≠ 4 * (a.n / 4) := fun he => by
      have := (hend _ hc.1).mp he
      exact absurd this (by simp)
    have hcl := (hcount _ hc.2.1).mpr rfl
    have hl : ∀ i < 70, gOf σ294_311 E i = g i := fun i hi => gOf_below hi (by decide)
    have et : top4S.eval E = a.blk + BitVec.ofNat 64 (8 * (j * a.n + (c + 4))) := by
      rw [top4_eval hadd.2.2.2.2.1, show E.vars 38 = g 38 from rfl, hrow.2.1, addr_add]
      congr 2
      omega
    have eb : bot4S.eval E = a.blk + BitVec.ofNat 64 (8 * ((a.half + j) * a.n + (c + 4))) := by
      show BinOp.apply .add .W64 (top4S.eval E) (g 39) = _
      rw [add64, et, hadd.2.2.1, addr_add]
      congr 2
      rw [Nat.add_mul, Nat.mul_comm a.half a.n]
      ring
    obtain ⟨-, -, p1, p2, p3⟩ := place h hj (show c + 4 + 1 ≤ a.n by omega) (by decide) et eb
    refine .done _ (.inr (.inr (.inr (At2.split (to_loop h hS hA hb0 hG hm hpc e294_311 hlim
      (cov_loop (fr := [(0, 0, 48), (4, 0, 296)]) (l := [(14, 0, 32)]) rfl c294_311
        (fun x hx => hblk (by decide) x hx))
      rfl rfl rfl rfl (fun i hi => hl i (by omega)) p1 p2 p3 ?_ ?_ fun hb' hG' => ?_)))))
    · show BinOp.apply .add .W64 (top4S.eval E) (BinOp.apply .mul .W64 (BitVec.ofNat 64 0)
        (BitVec.ofNat 64 8)) = top4S.eval E + _
      rw [add64, mul64]
      simp
    · show BinOp.apply .add .W64 (bot4S.eval E) (BinOp.apply .mul .W64 (BitVec.ofNat 64 0)
        (BitVec.ofNat 64 8)) = bot4S.eval E + _
      rw [add64, mul64]
      simp
    · refine ⟨?_, by
        unfold μ311 μ294
        exact rowM_same (hl 30 (by omega)) (by rw [t74]; omega) (by rw [t74]; omega)⟩
      refine ⟨⟨hb', hG'⟩, hadd.of_low hl, htw, j, hj, c + 4, hrow.of_low hl, by omega, by omega,
        ?_, ?_, ?_, rfl, ?_, rfl, hchunk hm w294_3 (writes_of_edgeOkF e294_311)⟩
      · show BitVec.ofNat 64 0 = _
        rw [hcl, Nat.sub_self]
      · show BinOp.apply .sub .W64 (g 31) (g 41) = _
        rw [sub64, hadd.1, hadd.2.2.2.2.1, ofNat_sub hn4 hnw]
      · show top4S.eval E = gOf σ294_311 E 38 + _
        rw [top4_eval hadd.2.2.2.2.1, hl 38 (by omega)]
        rfl
      · show top4S.eval E = gOf σ294_311 E 38 + _
        rw [top4_eval hadd.2.2.2.2.1, hl 38 (by omega), hcl]
        rfl

end

end

end ProverAsm.Commit.X64.RunLayers.Lone
