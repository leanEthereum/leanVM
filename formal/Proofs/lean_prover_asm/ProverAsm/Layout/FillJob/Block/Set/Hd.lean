module

public import ProverAsm.Layout.FillJob.Block.Set.Kit
public import ProverAsm.Bus.X64.Coarsen.Exit

/-!
# `SET`'s block closure: from the start

`hd_step`: from the start (`hd`, `AtHd`) the guard `32 t < nRows`: past it, the end with the padding block
(`blockOut` of a task past the trace's rows); else the block's row count `cnt` (`Blk.cnt`, positive), and the first
row's head (`loopC`, `AtLoop`), its chunk's `Vec` a region of the bytes the claims read.
-/

namespace ProverAsm.Layout.FillJob.Block.Set

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)
open ProverAsm.Model.Witness.Tables (runRows)
open ProverAsm.Bus.X64.Coarsen (add64 sub64 and64 eq64 ult64)

@[expose] public section

/-! ## The block's row count, as the code computes it -/

/-- `x + (2^64 - s) mod 2^64` is `x - s` for `s ≤ x < 2^64`. -/
theorem add_neg_toNat {s x : Nat} (hs : s ≤ x) (hx : x < 2 ^ 64) :
    (BitVec.ofNat 64 ((2 ^ 64 - s) % 2 ^ 64) + BitVec.ofNat 64 x).toNat = x - s := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (dvd_refl _),
    Nat.mod_eq_of_lt hx]
  rcases Nat.eq_zero_or_pos s with rfl | hpos
  · simpa using hx
  · rw [Nat.mod_eq_of_lt (by omega : 2 ^ 64 - s < 2 ^ 64)]
    omega

theorem shr14 (x : BitVec 64) : BinOp.apply .shr .W64 x (BitVec.ofNat 64 14) = x >>> 14 := by
  simp [BinOp.apply, low, ext, shiftCount, shiftMask]

theorem mul64 (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := by
  simp [BinOp.apply, low, ext]

/-- **The chunk's `Vec`'s offset** in the chunks' buffer, as the code computes it: `24 (i / 2^14)`. -/
theorem chunk_off (x : BitVec 64) :
    (x >>> 14 + x >>> 14 * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 = BitVec.ofNat 64 (24 * (x.toNat / 2 ^ 14)) := by
  have hx := x.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  omega

/-- `min` as the code's `cmov`s compute it. -/
theorem ite_ult (a b : BitVec 64) : (if CmpOp.apply .ult .W64 a b = true then a else b).toNat = min a.toNat b.toNat := by
  rw [ult64]
  split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> omega

theorem ite_not_ult (a b : BitVec 64) :
    (if (!CmpOp.apply .ult .W64 a b) = true then b else a).toNat = min a.toNat b.toNat := by
  rw [ult64]
  split <;> rename_i h <;> simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h <;> omega

section
variable [Host] {k : Nat} {B : Blk}

/-- The edge from the start to the first row's head (`wHd`'s third leaf). -/
abbrev σHd : List (Nat × Sym) := σHd_2

/-- **From the start**: the end with the padding block, or the first row's head. -/
theorem hd_step (hp : Placed code k) (hpre : B.Pre) (hS8 : 8 ≤ B.S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) hd (AtHd B) g st) :
    Eventually (step1 Host.exe) (fun st' => (st'.pc = Host.addrOf (k + FillPieces.setTl) ∧
      FillBlockPost B.rt B.S FillJobSet.frameSize FillJobSet.bufOff FillJobSet.keep [] .set B.T B.tbs B.off B.a
        B.σ0 B.lines B.t B.m0 st'.data) ∨
      ∃ g', At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) loopC
        (AtLoop B) g' st') st := by
  obtain ⟨hgh, hd0, h27, h49, h46, h47, h48⟩ := hA.p
  have hc : SetCut hd = true := by decide
  have hcom : Com B st.data := hd0 ▸ com_start hpre
  have hbuf0 : BufAt st.data.dmem (rspOf B.m0 + BitVec.ofNat 64 FillJobSet.bufOff) (padBuf .set) :=
    hd0 ▸ hpre.2.2.1
  have hst : B.start < B.a.height := hpre.2.2.2.1
  have hh : B.a.height < 2 ^ 64 := h46 ▸ (g 46).isLt
  have hn : fillRows .set B.a.trace < 2 ^ 64 := h49 ▸ (g 49).isLt
  have h27n : (g 27).toNat = B.start := by rw [h27, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ev : ∀ j, (Sym.var j).eval (hd.envAt k g st.data) = g j := fun _ => rfl
  obtain ⟨⟨f0, f1⟩, f2⟩ := by simpa only [Bool.and_eq_true] using wHd_frame
  refine At2.walk hp hA (cuts := [112, 434]) (jt := jumpTable code) wHd ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc0, hpc⟩ => ?_, fun st' ⟨hm, hc1, hpc⟩ => ?_, fun st' ⟨hm, hc2, hpc⟩ => ?_, trivial⟩
  · -- `32 t ≥ nRows`: the padding block
    have hle : fillRows .set B.a.trace ≤ B.start := by
      have := hc0.1
      simp only [SBool.eval, ev, ult64, eq64, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
      rcases this with h | h
      · omega
      · have := congrArg BitVec.toNat h
        omega
    refine .done _ (.inl ⟨hpc, post_leaf hpre hS8 hc hA hcom hm f0 wHd_rsp ?_⟩)
    have hout : blockOut .set B.a B.t = padBuf .set := by
      unfold blockOut
      simp only [show ¬ B.t * runRows < fillRows .set B.a.trace by simp only [Blk.start] at hle; omega, ite_false]
    rw [hout]
    exact buf_leaf hpre hc hA hbuf0 hm f0
  · -- an empty block: none, the block holds a row
    exfalso
    have hlt : B.start < fillRows .set B.a.trace := by
      have := hc1.2.1
      simp only [SBool.eval, ev, ult64, eq64, Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
        at this
      have h2 : g 49 ≠ g 27 := this.2
      have : (g 49).toNat ≠ (g 27).toNat := fun h => h2 (BitVec.eq_of_toNat_eq h)
      omega
    have h0 := hc1.1
    simp only [SBool.eval, Sym.eval, eq64, and64, sub64, ult64, beq_iff_eq] at h0
    have hsub : (g 49 - g 27).toNat = fillRows .set B.a.trace - B.start := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
      omega
    have := congrArg BitVec.toNat h0
    split at this <;> simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
    · change (g 48).toNat = 0 at this
      simp only [runRows] at h48
      omega
    · change (g 49 - g 27).toNat = 0 at this
      omega
  · -- the first row's head
    have hlt : B.start < fillRows .set B.a.trace := by
      have := hc2.2.1
      simp only [SBool.eval, ev, ult64, eq64, Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
        at this
      have h2 : g 49 ≠ g 27 := this.2
      have : (g 49).toNat ≠ (g 27).toNat := fun h => h2 (BitVec.eq_of_toNat_eq h)
      omega
    set E := hd.envAt k g st.data with hE
    set g' := gOf σHd_2 E with hg'
    have hk : Kept B.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    obtain ⟨g18, g19, g20, g21, g22⟩ := hgh
    have e17 : g' 17 = g 17 := rfl
    have e22 : g' 22 = g 22 := rfl
    have e26 : g' 26 = 0 := rfl
    have e27 : g' 27 = g 27 := rfl
    have hfb : g 17 = Fragment.fragBase B.m0 := by
      show g 17 = rspOf B.m0 - BitVec.ofNat 64 8
      rw [← hA.fixed.base, BitVec.add_sub_cancel]
    -- the chunk's `Vec`
    have hinv := hpre.2.1
    have hrows := rowsAt_reads hinv
    have hsz : B.start < B.a.trace.set.size := hlt
    obtain ⟨-, -, cp, nc, hvec, hall⟩ := hrows
    obtain ⟨-, hnwV, p0, len, hv, -⟩ := hall B.start hsz
    have hcpR := hvec.choose_spec.2.1
    have hcp : UsizeAt B.m0.dmem (g 21 + BitVec.ofNat 64 8) cp.toNat := by
      rw [g21]; exact (UsizeAt.of_restrictTo hcpR).1
    have hcpr : ∀ i < 8, B.a.reads (g 21 + BitVec.ofNat 64 8 + BitVec.ofNat 64 i) := by
      rw [g21]; exact (UsizeAt.of_restrictTo hcpR).2
    -- the loads of the `Rows`' chunks' buffer, before and after the leaf
    have hl4 : E.load 4 8 8 = cp := by
      rw [ProverAsm.Bus.X64.Coarsen.load_usize (b := g 21) (n := 32) rfl (by rw [hE]; exact hd0 ▸ hcp),
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hl4' : (loopC.envAt k g' st'.data).load 4 8 8 = cp := by
      rw [ProverAsm.Bus.X64.Coarsen.load_usize (b := g 21) (n := 32) rfl
        (usizeAt_agree hcp fun i hi => leaf_reads hpre hS8 hc hA hm f2 (hcpr i hi)),
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hs27 : (BitVec.ofNat 64 0 + g 27).toNat = B.start := by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.zero_add, h27n]
    have e24 : g' 24 = off cp (24 * (B.start / 2 ^ 14)) := by
      show BinOp.apply .add .W64 (E.load 4 8 8) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
        (BinOp.apply .shr .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 0) (g 27)) (BitVec.ofNat 64 14))
        (BinOp.apply .mul .W64 (BinOp.apply .shr .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 0) (g 27))
          (BitVec.ofNat 64 14)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
      rw [add64, add64, mul64, mul64, add64, shr14, chunk_off, hs27, hl4]
    have e36 : (g' 36).toNat = B.cnt := by
      have h46' : g 46 = BitVec.ofNat 64 B.a.height := BitVec.eq_of_toNat_eq (by rw [h46, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hh])
      have h49' : g 49 = BitVec.ofNat 64 (fillRows .set B.a.trace) := BitVec.eq_of_toNat_eq (by
        rw [h49, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn])
      have a1 : (g 47 + g 46).toNat = B.a.height - B.start := by
        rw [h47, h46']; exact add_neg_toNat (by omega) hh
      have a2 : (g 47 + g 49).toNat = fillRows .set B.a.trace - B.start := by
        rw [h47, h49']; exact add_neg_toNat (by omega) hn
      show (if (!CmpOp.apply .ult .W64 (if CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 47) (g 46))
          (BinOp.apply .add .W64 (g 47) (g 49)) = true then BinOp.apply .add .W64 (g 47) (g 46)
          else BinOp.apply .add .W64 (g 47) (g 49)) (BitVec.ofNat 64 32)) = true then BitVec.ofNat 64 32
        else (if CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 47) (g 46))
          (BinOp.apply .add .W64 (g 47) (g 49)) = true then BinOp.apply .add .W64 (g 47) (g 46)
          else BinOp.apply .add .W64 (g 47) (g 49))).toNat = _
      rw [ite_not_ult, ite_ult, add64, add64, a1, a2, BitVec.toNat_ofNat, Blk.cnt]
      simp only [runRows]
      omega
    have hcnt : 0 < B.cnt := by
      unfold Blk.cnt
      simp only [runRows]
      omega
    -- the chunk's `Vec`, the new region
    have hrd : ∀ b n, (loopC.regions g')[6]? = some (b, n) → 0 < n ∧ NoWrap b n ∧
        ∀ i < n, InRegions (fillEnvRegions .set B.y ++ fillRodata) (b + BitVec.ofNat 64 i) ∨
          B.a.reads (b + BitVec.ofNat 64 i) := by
      intro b n hb
      have hb' : (some (g' 24, 24) : Option (BitVec 64 × Nat)) = some (b, n) := hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      rw [e24]
      exact ⟨by decide, hnwV, fun i hi => .inr (vecAt_restrict hv hi)⟩
    have h0' : (loopC.regions g')[0]? = some (Fragment.fragBase B.m0, 2336) := by
      show some (g' 17, 2336) = _
      rw [e17, hfb]
    have h5' : (loopC.regions g')[5]? = some (addrOf gPowTablesLabel, 56) := by
      show some (g' 22, 56) = _
      rw [e22, g22]
    have hc' : SetCut loopC = true := by decide
    refine .done _ (.inr ⟨g', hA.next (B := loopC) hm hpc (σ := σHd_2) (p := 6) (lim := dirtyAll) wHd_edges
      (fresh_reads hpre hS8 hk rfl (by decide) (by decide) (by decide) h0' h5' hrd)
      (fun q hq => ?_) (fun q hq => ?_)
      (fun a h => dirty_cov (H := fun _ _ => False) hc hc' e17 e22 (fun q hq => hq) a h fun _ h => h)
      ⟨⟨g18, g19, g20, g21, g22⟩, com_leaf hpre hS8 hc hA hcom hm f2, 0,
        by show (g' 26).toNat = 0; rw [e26]; rfl, hcnt, by show g' 27 = _; rw [e27, h27], e36, ?_⟩⟩)
    · -- the alias: the chunk's `Vec`
      simp only [loopC, List.mem_singleton] at hq
      subst hq
      show BinOp.apply .add .W64 ((loopC.envAt k g' st'.data).load 4 8 8) (BinOp.apply .mul .W64
        (BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BinOp.apply .add .W64 (g' 26) (g' 27)) (BitVec.ofNat 64 14))
        (BinOp.apply .mul .W64 (BinOp.apply .shr .W64 (BinOp.apply .add .W64 (g' 26) (g' 27))
          (BitVec.ofNat 64 14)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = g' 24 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, e24, e26, e27, add64, add64, mul64, mul64,
        add64, shr14, chunk_off, zero_add, h27n, hl4']
    · -- `j < 32`
      simp only [loopC, jB, List.mem_singleton] at hq
      subst hq
      show (g' 26).toNat < 32
      rw [e26]
      decide
    · -- the buffer: the padding block
      have : B.bufAt 0 = padBuf .set := rfl
      rw [this]
      exact buf_leaf hpre hc hA hbuf0 hm f2


end

end

end ProverAsm.Layout.FillJob.Block.Set
