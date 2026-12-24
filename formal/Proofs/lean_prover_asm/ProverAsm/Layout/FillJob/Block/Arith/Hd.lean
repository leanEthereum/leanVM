module

public import ProverAsm.Layout.FillJob.Block.Arith.Start
public import ProverAsm.Layout.FillJob.Block.Arith.Walks
public import ProverAsm.Layout.FillJob.Block.Rows

/-!
# `Arith`'s block closure: from the start

`hd_step`: from the start (`hd`, `AtHd`) the guard `32 t < nRows`: past it, the end with the padding block
(`blockOut` of a task past the trace's rows); else the block's row count `cnt` (`Blk.cnt`, positive), and the first
row's head (`loopC`, `AtLoop`), its chunk's `Vec` a region of the bytes the claims read.
-/

namespace ProverAsm.Layout.FillJob.Block.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)
open ProverAsm.Model.Witness.Tables (runRows)
open ProverAsm.Bus.X64.Coarsen (add64 sub64 and64 eq64 ult64)

@[expose] public section

section
variable [Kraken.Labels] (isXor : Bool) (B : Blk)

/-- **The facts at the start**: the regions' bases, the start's memory, `32 t` (ghost 27), the trace rows' count
(49), the height (46), `-32 t` (47), the block's row count (48). -/
def AtHd (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Gh (shape isXor) B g ∧ d = B.m0 ∧ g 27 = BitVec.ofNat 64 B.start ∧
    (g 49).toNat = fillRows (.arith isXor) B.a.trace ∧ (g 46).toNat = B.a.height ∧
    g 47 = BitVec.ofNat 64 ((2 ^ 64 - B.start) % 2 ^ 64) ∧ (g 48).toNat = min runRows (B.a.height - B.start)

end

/-- A leaf's frame check, for either table. -/
theorem fo {isXor : Bool} {b : Bool} {S : SState} (h : frameOk1 b S = true) : (shape isXor).frameOk b S = true := by
  cases isXor <;> exact h

section
variable [Host] {k : Nat}

/-- **A stop call's cut**: from a state at one of `stopSites` whose 8 bytes below RSP are data memory, the run
is at a stop. -/
theorem stop_site (hp : Placed code k) {d : Nat} (hd : d ∈ stopSites) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + d)) (h8 : 8 ≤ (rspOf st.data).toNat)
    (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) : Eventually (step1 Host.exe) AtStop st := by
  simp only [stopSites, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · exact stop_call hp wStop841 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop861 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap
  · exact stop_call hp wStop877 (fun lf hlf => by
      simp only [List.mem_singleton] at hlf; subst hlf; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap

end

section
variable [Host] {k : Nat} {B : Blk} {isXor : Bool}

/-- The edge from the start to the first row's head (`wHd`'s third leaf). -/
abbrev σHd : List (Nat × Sym) := σHd_2

/-- **From the start**: the end with the padding block, or the first row's head. -/
theorem hd_step (hp : Placed code k) (hpre : B.Pre (shape isXor)) (hS8 : 8 ≤ B.S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k B.m0 8 (OutB B.S ProverAsm.Contract.Layout.FillJobArith.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) hd (AtHd isXor B) g st) :
    Eventually (step1 Host.exe) (fun st' => Done (shape isXor) B k ProverAsm.Contract.Layout.FillJobArith.arithTl st' ∨
      ∃ g', At2 k B.m0 8 (OutB B.S ProverAsm.Contract.Layout.FillJobArith.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) loopC
        (AtLoop (shape isXor) B) g' st') st := by
  obtain ⟨hgh, hd0, h27, h49, h46, h47, h48⟩ := hA.p
  have hc : (shape isXor).IsCut hd = true := by cases isXor <;> decide
  have hkind : (shape isXor).kind = .arith isXor := rfl
  have hcom : Com (shape isXor) B st.data := by rw [hd0]; exact com_start hpre
  have hbuf0 : BufAt st.data.dmem (rspOf B.m0 + BitVec.ofNat 64 (shape isXor).bufOff) (padBuf (shape isXor).kind) := by
    rw [hd0]; exact hpre.2.2.1
  have hst : B.start < B.a.height := hpre.2.2.2.1
  have hh : B.a.height < 2 ^ 64 := h46 ▸ (g 46).isLt
  have hn : fillRows (.arith isXor) B.a.trace < 2 ^ 64 := h49 ▸ (g 49).isLt
  have h27n : (g 27).toNat = B.start := by rw [h27, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ev : ∀ j, (Sym.var j).eval (hd.envAt k g st.data) = g j := fun _ => rfl
  obtain ⟨⟨f0, f1⟩, f2⟩ := by simpa only [Bool.and_eq_true] using wHd_frame
  replace f0 := fo (isXor := isXor) f0
  replace f1 := fo (isXor := isXor) f1
  replace f2 := fo (isXor := isXor) f2
  refine At2.walk hp hA (cuts := [127, 730]) (jt := jumpTable code) wHd ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc0, hpc⟩ => ?_, fun st' ⟨hm, hc1, hpc⟩ => ?_, fun st' ⟨hm, hc2, hpc⟩ => ?_, trivial⟩
  · -- `32 t ≥ nRows`: the padding block
    have hle : fillRows (.arith isXor) B.a.trace ≤ B.start := by
      have := hc0.1
      simp only [SBool.eval, ev, ult64, eq64, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
      rcases this with h | h
      · omega
      · have := congrArg BitVec.toNat h
        omega
    refine .done _ (.inl (.inl ⟨hpc, post_leaf hpre hS8 hc hA hcom hm f0 wHd_rsp ?_⟩))
    have hout : blockOut (shape isXor).kind B.a B.t = padBuf (shape isXor).kind := by
      rw [hkind]
      unfold blockOut
      simp only [show ¬ B.t * runRows < fillRows (.arith isXor) B.a.trace by simp only [Blk.start] at hle; omega, ite_false]
    rw [hout]
    exact buf_leaf hpre hc hA hbuf0 hm f0
  · -- an empty block: none, the block holds a row
    exfalso
    have hlt : B.start < fillRows (.arith isXor) B.a.trace := by
      have := hc1.2.1
      simp only [SBool.eval, ev, ult64, eq64, Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
        at this
      have h2 : g 49 ≠ g 27 := this.2
      have : (g 49).toNat ≠ (g 27).toNat := fun h => h2 (BitVec.eq_of_toNat_eq h)
      omega
    have h0 := hc1.1
    simp only [SBool.eval, Sym.eval, eq64, and64, sub64, ult64, beq_iff_eq] at h0
    have hsub : (g 49 - g 27).toNat = fillRows (.arith isXor) B.a.trace - B.start := by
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
    have hlt : B.start < fillRows (.arith isXor) B.a.trace := by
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
    have hsz : B.start < (rowsOf isXor B.a).size := by cases isXor <;> exact hlt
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
    have e36 : (g' 36).toNat = B.cnt (shape isXor) := by
      have h46' : g 46 = BitVec.ofNat 64 B.a.height := BitVec.eq_of_toNat_eq (by rw [h46, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hh])
      have h49' : g 49 = BitVec.ofNat 64 (fillRows (.arith isXor) B.a.trace) := BitVec.eq_of_toNat_eq (by
        rw [h49, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn])
      have a1 : (g 47 + g 46).toNat = B.a.height - B.start := by
        rw [h47, h46']; exact add_neg_toNat (by omega) hh
      have a2 : (g 47 + g 49).toNat = fillRows (.arith isXor) B.a.trace - B.start := by
        rw [h47, h49']; exact add_neg_toNat (by omega) hn
      show (if (!CmpOp.apply .ult .W64 (if CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 47) (g 46))
          (BinOp.apply .add .W64 (g 47) (g 49)) = true then BinOp.apply .add .W64 (g 47) (g 46)
          else BinOp.apply .add .W64 (g 47) (g 49)) (BitVec.ofNat 64 32)) = true then BitVec.ofNat 64 32
        else (if CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 47) (g 46))
          (BinOp.apply .add .W64 (g 47) (g 49)) = true then BinOp.apply .add .W64 (g 47) (g 46)
          else BinOp.apply .add .W64 (g 47) (g 49))).toNat = _
      rw [ite_not_ult, ite_ult, add64, add64, a1, a2, BitVec.toNat_ofNat, Blk.cnt, hkind]
      simp only [runRows]
      omega
    have hcnt : 0 < B.cnt (shape isXor) := by
      unfold Blk.cnt
      rw [hkind]
      simp only [runRows]
      omega
    -- the chunk's `Vec`, the new region
    have hrd : ∀ b n, (loopC.regions g')[6]? = some (b, n) → 0 < n ∧ NoWrap b n ∧
        ∀ i < n, InRegions (fillEnvRegions (.arith isXor) B.y ++ fillRodata) (b + BitVec.ofNat 64 i) ∨
          B.a.reads (b + BitVec.ofNat 64 i) := by
      intro b n hb
      have hb' : (some (g' 24, 24) : Option (BitVec 64 × Nat)) = some (b, n) := hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      rw [e24]
      exact ⟨by decide, hnwV, fun i hi => .inr (vecAt_restrict hv hi)⟩
    have h0' : (loopC.regions g')[0]? = some (Fragment.fragBase B.m0, 4192) := by
      show some (g' 17, 4192) = _
      rw [e17, hfb]
    have h5' : (loopC.regions g')[5]? = some (addrOf gPowTablesLabel, 56) := by
      show some (g' 22, 56) = _
      rw [e22, g22]
    have hc' : (shape isXor).IsCut loopC = true := by cases isXor <;> decide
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
      have : B.bufAt (shape isXor) 0 = padBuf (.arith isXor) := rfl
      rw [this]
      exact buf_leaf hpre hc hA hbuf0 hm f2


end

end

end ProverAsm.Layout.FillJob.Block.Arith
