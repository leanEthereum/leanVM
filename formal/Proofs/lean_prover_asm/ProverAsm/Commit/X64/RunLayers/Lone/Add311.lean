module

public import ProverAsm.Commit.X64.RunLayers.Lone.Add294
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.RunLayers.Lone.Cuts
public meta import ProverAsm.Commit.X64.RunLayers.Lone.AddKit
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure4

/-!
# The lone-layer closure: the add loop one lane at a time (`c311`)

Each of `w311`'s three leaves xors the top row's word into the bottom row's, then: the next lane
(`c311`), or at the row's end the return after the last row pair, else the next row's head
(`c239`).
-/

namespace ProverAsm.Commit.X64.RunLayers.Lone

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Statement.Commit ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.RunLayersClosure4 LeanVM.Parameters

set_option Elab.async false

sym_walk w311 := run code (jumpTable code) cuts c311.i c311.S

@[expose] public section

def σ311_311 : List (Nat × Sym) := [(72, .bin .add .W64 (.var 72) (.lit 8)),
  (73, .bin .add .W64 (.var 73) (.lit 8)), (81, .bin .add .W64 (.var 81) (.lit 1))]

theorem e311_311 : edgeOkF 18 σ311_311 c311 c311 13 w311.S0 [(14, 0, 8)] = true := by decide +kernel
theorem x311_1 : exitOk 48 c311.toCut w311.S1 (.var 16) [(14, 0, 8)] = true := by decide +kernel
theorem e311_239 : edgeOkF 18 σNext c311 c239 13 w311.S2 [(14, 0, 8)] = true := by decide +kernel
theorem c311_311 : [(0, 0, 48), (4, 0, 296)].all (covered σ311_311 [] c311 c311) = true := by decide
theorem c311_239 : [(0, 0, 48), (4, 0, 296)].all (covered σNext [] c311 c239) = true := by decide
theorem w311_0 : ∀ t < 1, ∀ u < 8, findWrite 14 (8 * t + u) w311.S0.mem = some (xorS t, u) := by
  decide +kernel
theorem w311_1 : ∀ t < 1, ∀ u < 8, findWrite 14 (8 * t + u) w311.S1.mem = some (xorS t, u) := by
  decide +kernel
theorem w311_2 : ∀ t < 1, ∀ u < 8, findWrite 14 (8 * t + u) w311.S2.mem = some (xorS t, u) := by
  decide +kernel

section
variable [Host] {k S : Nat} {a : LoneArgs} {m0 : MachineData}

/-- The cuts `c311`'s walk reaches. -/
def After311 (k S : Nat) (a : LoneArgs) (m0 : MachineData) (M : Nat) (st : MachineState) : Prop :=
  Fin S a m0 st ∨ (∃ g, At2 k m0 48 (OutB S a m0) (HB a) c311 (P311 S a m0) g st ∧ μ311 a g < M) ∨
    (∃ g, At2 k m0 48 (OutB S a m0) (HB a) c239 (P239 S a m0) g st ∧ μHead a g < M)

set_option maxHeartbeats 1000000 in
/-- **One lane on the add path.** -/
theorem c311_step (hp : Placed code k) (h : LonePre S a m0) (hS : 400 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (OutB S a m0) (HB a) c311 (P311 S a m0) g st) :
    Eventually (step1 Host.exe) (After311 k S a m0 (μ311 a g)) st := by
  obtain ⟨⟨hb0, hG⟩, hadd, htw, j, hj, c, hrow, hc4, hcn, h81, h80, h78, h79, h72, h73,
    hrows⟩ := hA.p
  have hn4 : 4 * (a.n / 4) ≤ a.n := Nat.mul_div_le _ _
  have hnw : a.n < 2 ^ 64 := (pre_nums h).2.2.2.2.2.2.1
  have hhw : a.half < 2 ^ 64 := (pre_nums h).2.2.2.2.2.1
  have hbnw := blk_nw h
  have hbe := (nums a h).1
  have t81 : (g 81).toNat = c - 4 * (a.n / 4) := by
    rw [h81, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := hA.fixed.base_eq
  have h5 : g 5 = a.env := (hA.fixed.regs .rdi).trans (pre_parts h).2.2.1
  have hRA := R_two (B := c311.toCut) rfl h17 h5 hG
  obtain ⟨e72, e73⟩ := chunk_at hadd hrow h72 h73
  obtain ⟨-, t73, -, -, b73⟩ := place h hj (show c + 1 ≤ a.n by omega) (by decide) e72 e73
  let E := c311.envAt k g st.data
  have h13 : E.regions[13]? = some (a.blk + BitVec.ofNat 64 (8 * (j * a.n + c)), 8) := by
    show (c311.regions g)[13]? = _
    rw [hRA, ← e72]
    rfl
  have h14 : E.regions[14]? = some (a.blk + BitVec.ofNat 64 (8 * ((a.half + j) * a.n + c)), 8) := by
    show (c311.regions g)[14]? = _
    rw [hRA, ← e73]
    rfl
  have hblk : ∀ {l : List (Nat × Nat × Nat)},
      l.all (fun q => q.1 == 14 && decide (q.2.2 ≤ 8)) = true →
      ∀ x, InLim E l x → InRange a.blk (8 * a.be) x := fun hl =>
    inBlk14 h14 (by rw [← e73, t73]; omega) (by rw [← e73]; omega) hbnw hl
  have hlim : ∀ x, InLim E [(14, 0, 8)] x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x :=
    fun x hx => .inl (hblk (by decide) x hx)
  have hchunk : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      (∀ t < 1, ∀ u < 8, findWrite 14 (8 * t + u) Sy.mem = some (xorS t, u)) →
      writesWithin Sy [(14, 0, 8)] = true → Rows a m0.dmem st'.data.dmem j (c + 1) :=
    fun hm hw hl => Rows.chunk hm hA.wf hrows htw hj (by omega) hbnw hbe h13 h14 (by decide) hw hl
  have hcount : ∀ b : Bool, (!CmpOp.apply .eq .W64 (g 80)
      (BinOp.apply .add .W64 (g 81) (BitVec.ofNat 64 1))) = b →
      (c + 1 = a.n ↔ b = false) := fun b hb => by
    rw [eq64, add64, h80, h81, ← BitVec.ofNat_add, ofNat_beq (by omega) (by omega)] at hb
    subst hb
    simp only [Bool.not_eq_false', decide_eq_true_eq]
    omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) w311
    ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    trivial⟩
  · -- the next lane
    have hc1 : c + 1 < a.n := by
      have := (hcount _ hc.1).not.mpr (by simp)
      omega
    have hl : ∀ i < 70, gOf σ311_311 E i = g i := fun i hi => gOf_below hi (by decide)
    have g72' : gOf σ311_311 E 72 = a.blk + BitVec.ofNat 64 (8 * (j * a.n + (c + 1))) := by
      show BinOp.apply .add .W64 (g 72) (BitVec.ofNat 64 8) = _
      rw [add64, e72, addr_add]
      congr 2
    have g73' : gOf σ311_311 E 73 =
        a.blk + BitVec.ofNat 64 (8 * ((a.half + j) * a.n + (c + 1))) := by
      show BinOp.apply .add .W64 (g 73) (BitVec.ofNat 64 8) = _
      rw [add64, e73, addr_add]
      congr 2
    have g81' : gOf σ311_311 E 81 = BitVec.ofNat 64 (c + 1 - 4 * (a.n / 4)) := by
      show BinOp.apply .add .W64 (g 81) (BitVec.ofNat 64 1) = _
      rw [add64, h81, ← BitVec.ofNat_add]
      congr 1
      omega
    have g72b : gOf σ311_311 E 72 = g 38 + BitVec.ofNat 64 (8 * (c + 1)) := by
      show BinOp.apply .add .W64 (g 72) (BitVec.ofNat 64 8) = _
      rw [add64, h72, addr_add]
      congr 2
    have g73b : gOf σ311_311 E 73 = gOf σ311_311 E 72 + g 39 := by
      show BinOp.apply .add .W64 (g 73) (BitVec.ofNat 64 8) =
        BinOp.apply .add .W64 (g 72) (BitVec.ofNat 64 8) + g 39
      rw [add64, add64, h73]
      ac_rfl
    have s13 : BinOp.apply .add .W64 (g 78) (BinOp.apply .mul .W64 (gOf σ311_311 E 81)
        (BitVec.ofNat 64 8)) = gOf σ311_311 E 72 := by
      rw [add64, mul64, g81', g72b, h78, ← BitVec.ofNat_mul, addr_add]
      congr 2
      omega
    obtain ⟨-, -, p1, p2, p3⟩ := place h hj (show c + 1 + 1 ≤ a.n by omega) (by decide) g72' g73'
    refine .done _ (.inr (.inl (At2.split (to_loop h hS hA hb0 hG hm hpc e311_311 hlim
      (cov_loop (fr := [(0, 0, 48), (4, 0, 296)]) (l := [(14, 0, 8)]) rfl c311_311
        (fun x hx => hblk (by decide) x hx))
      rfl rfl rfl rfl (fun i hi => hl i (by omega)) p1 p2 p3 ?_ ?_ fun hb' hG' => ?_))))
    · show BinOp.apply .add .W64 (g 78) (BinOp.apply .mul .W64 (gOf σ311_311 E 81)
        (BitVec.ofNat 64 8)) = _
      rw [s13, show BitVec.ofInt 64 0 = 0#64 from by decide, BitVec.add_zero]
    · show BinOp.apply .add .W64 (g 79) (BinOp.apply .mul .W64 (gOf σ311_311 E 81)
        (BitVec.ofNat 64 8)) = _
      rw [show BitVec.ofInt 64 0 = 0#64 from by decide, BitVec.add_zero, g73b, ← s13, add64,
        add64, h79]
      ac_rfl
    · refine ⟨⟨⟨hb', hG'⟩, hadd.of_low hl, htw, j, hj, c + 1, hrow.of_low hl, by omega, hc1,
        g81', h80, h78, h79, g72b.trans (by rw [hl 38 (by omega)]),
        g73b.trans (by rw [hl 39 (by omega)]), hchunk hm w311_0 (writes_of_edgeOkF e311_311)⟩, ?_⟩
      unfold μ311
      refine rowM_same (hl 30 (by omega)) ?_ (by omega)
      rw [g81', t81, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
  · -- the row's end, the last row pair: the return
    have hj1 := (lastRow hadd hrow hj hhw hc.1).mpr rfl
    have hcl := (hcount _ hc.2.1).mpr rfl
    have hr := hchunk hm w311_1 (writes_of_exitOk x311_1)
    rw [hcl] at hr
    have hr' := hr.next
    rw [hj1] at hr'
    exact .done _ (.inl (ret_fin hA hb0 hm hpc x311_1 hlim hr'))
  · -- the row's end: the next row's head
    have hj1 : j + 1 < a.half := by
      have := (lastRow hadd hrow hj hhw hc.1).not.mpr (by simp)
      omega
    have hcl := (hcount _ hc.2.1).mpr rfl
    have hr := hchunk hm w311_2 (writes_of_edgeOkF e311_239)
    rw [hcl] at hr
    have hl : ∀ i < 30, gOf σNext E i = g i := fun i hi => gOf_below hi (by decide)
    exact .done _ (.inr (.inr (At2.split (to_c239 h hS hA hb0 hG hm hpc e311_239 hlim
      (cov_loop (fr := [(0, 0, 48), (4, 0, 296)]) (l := [(14, 0, 8)]) rfl c311_239
        (fun x hx => hblk (by decide) x hx))
      (fun i hi => hl i (by omega)) fun hb' hG' => ⟨next_row hb' hG' hadd htw (by omega) hrow hj1 hr,
        rowM_next hrow.1 (next30 hrow.1) hj hhw _ _⟩))))

end

end

end ProverAsm.Commit.X64.RunLayers.Lone
