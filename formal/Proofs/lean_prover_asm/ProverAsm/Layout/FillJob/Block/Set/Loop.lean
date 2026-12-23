module

public import ProverAsm.Layout.FillJob.Block.Set.Hd

/-!
# `SET`'s block closure: a row's head

`loop_step`: from a row's head (`loopC`, `AtLoop`) the row's chunk (a panic past the chunks, or past the chunk's
length) and the row's load (`rowC`, `AtRow`), the row a new read-only region of read bytes.
-/

namespace ProverAsm.Layout.FillJob.Block.Set

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)
open ProverAsm.Model.Witness.Tables (runRows)
open ProverAsm.Bus.X64.Coarsen (add64 sub64 and64 eq64 ult64)

@[expose] public section

/-- **The row's offset in its chunk**, as the code computes it (`andl $16383; shll $4` on 32 bits):
`16 (i mod 2^14)`. -/
theorem rowOff_eq (x : BitVec 64) :
    BinOp.apply .shl .W32 (BinOp.apply .and .W32 x (BitVec.ofNat 64 16383)) (BitVec.ofNat 64 4) =
      BitVec.ofNat 64 (16 * (x.toNat % 2 ^ 14)) := by
  apply BitVec.eq_of_toNat_eq
  simp [BinOp.apply, low, ext, shiftCount, shiftMask, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_and, BitVec.toNat_setWidth]
  rw [show (16383 : Nat) = 2 ^ 14 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

section
variable [Host] {k : Nat} {B : Blk}

/-- **A row's head**: a stop, or the row's load. -/
theorem loop_step (hp : Placed code k) (hpre : B.Pre) (hS8 : 8 ≤ B.S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) loopC
      (AtLoop B) g st) :
    Eventually (step1 Host.exe) (fun st' => Done B k st' ∨
      ∃ g', At2 k B.m0 8 (OutB B.S FillJobSet.frameSize B.σ0 B.T B.lines B.m0) (fun _ _ => False) rowC
        (AtRow B) g' st' ∧ g' 26 = g 26) st := by
  obtain ⟨hgh, hcom, j, hrow⟩ := hA.p
  have hc : SetCut loopC = true := by decide
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wLoop ⟨trivial, trivial, trivial, trivial⟩ ?_
  obtain ⟨r0, r1⟩ := wLoop_stops
  refine ⟨fun st' h => (stop_leaf hp hc hA h.1 r0 (by decide) h.2.2).mono fun _ h => .inl (.inr h),
    fun st' h => (stop_leaf hp hc hA h.1 r1 (by decide) h.2.2).mono fun _ h => .inl (.inr h),
    fun st' ⟨hm, hc2, hpc⟩ => ?_, trivial⟩
  obtain ⟨g18, g19, g20, g21, g22⟩ := hgh
  obtain ⟨h26, hjc, h27, h36, hbuf⟩ := hrow
  set E := loopC.envAt k g st.data with hE
  set g' := gOf σLoop_2 E with hg'
  have hk : Kept B.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hfb : g 17 = Fragment.fragBase B.m0 := by
    show g 17 = rspOf B.m0 - BitVec.ofNat 64 8
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  -- the row's index
  have hcnt : B.cnt ≤ fillRows .set B.a.trace - B.start := by unfold Blk.cnt; omega
  have hcnt32 : B.cnt ≤ 32 := by unfold Blk.cnt; simp only [runRows]; omega
  have hlt : B.start + j < B.a.trace.set.size := by
    have : fillRows .set B.a.trace = B.a.trace.set.size := rfl
    omega
  have hsz64 : B.a.trace.set.size < 2 ^ 64 := by
    have := (rowsAt_reads hpre.2.1).2.1.1
    exact this
  have hi : (g 26 + g 27).toNat = B.start + j := by
    rw [BitVec.toNat_add, h26, h27, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.add_comm]
  -- the `Rows`, the chunk's `Vec`, the row
  have hrows := rowsAt_reads hpre.2.1
  obtain ⟨-, -, cp, nc, hvec, hall⟩ := hrows
  obtain ⟨-, -, p0, len, hv, hil, hnwR, hsr⟩ := hall (B.start + j) hlt
  have hrj : B.row j = B.a.trace.set[B.start + j] := by simp [Blk.row, Array.getD, hlt]
  rw [← hrj] at hsr
  have hcpR := hvec.choose_spec.2.1
  have hpR := hv.choose_spec.2.1
  obtain ⟨⟨-, -⟩, f2'⟩ := by simpa only [Bool.and_eq_true] using wLoop_frame
  have hcpE : UsizeAt st.data.dmem (g 21 + BitVec.ofNat 64 8) cp.toNat := by
    rw [g21]; exact usize_cut hpre hS8 hc hA hcpR
  have hcpE' : UsizeAt st'.data.dmem (g 21 + BitVec.ofNat 64 8) cp.toNat := by
    rw [g21]; exact usize_leaf' hpre hS8 hc hA hm f2' hcpR
  have hl4 : E.load 4 8 8 = cp := by
    rw [ProverAsm.Bus.X64.Coarsen.load_usize (b := g 21) (n := 32) rfl hcpE, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  -- the chunk's `Vec` is region 6 (the alias)
  have hchunk : ∀ (cp' : BitVec 64), cp' + (((g 26 + g 27) >>> 14 + (g 26 + g 27) >>> 14 * BitVec.ofNat 64 2) *
      BitVec.ofNat 64 8) = off cp' (24 * ((B.start + j) / 2 ^ 14)) := fun cp' => by
    rw [chunk_off, hi]
  have e24 : g 24 = off cp (24 * ((B.start + j) / 2 ^ 14)) := by
    have hal := hA.m.aliases chunkA 6 0 (by rfl)
    have hb6 : E.base 6 = g 24 := rfl
    rw [hb6, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero] at hal
    rw [← hal]
    show BinOp.apply .add .W64 (E.load 4 8 8) (BinOp.apply .mul .W64 (BinOp.apply .add .W64
      (BinOp.apply .shr .W64 (BinOp.apply .add .W64 (g 26) (g 27)) (BitVec.ofNat 64 14))
      (BinOp.apply .mul .W64 (BinOp.apply .shr .W64 (BinOp.apply .add .W64 (g 26) (g 27)) (BitVec.ofNat 64 14))
        (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
    rw [add64, add64, mul64, mul64, add64, shr14, hl4, hchunk]
  have hpE : UsizeAt st.data.dmem (g 24 + BitVec.ofNat 64 8) p0.toNat := by
    rw [e24]; exact usize_cut hpre hS8 hc hA hpR
  have hl6 : E.load 6 8 8 = p0 := by
    rw [ProverAsm.Bus.X64.Coarsen.load_usize (b := g 24) (n := 24) rfl hpE, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have e37 : g' 37 = p0 := hl6
  have e51 : g' 51 = BitVec.ofNat 64 (16 * ((B.start + j) % 2 ^ 14)) := by
    show BinOp.apply .shl .W32 (BinOp.apply .and .W32 (BinOp.apply .add .W64 (g 26) (g 27))
      (BitVec.ofNat 64 16383)) (BitVec.ofNat 64 4) = _
    rw [rowOff_eq, add64, hi]
  have e23 : g' 23 = off p0 (16 * ((B.start + j) % 2 ^ 14)) := by
    show BinOp.apply .add .W64 (E.load 6 8 8) (g' 51) = _
    rw [add64, hl6, e51]
  have hsr' := srowAt_restrict hsr
  have h0' : (rowC.regions g')[0]? = some (Fragment.fragBase B.m0, 2336) := by
    show some (g 17, 2336) = _
    rw [hfb]
  have h5' : (rowC.regions g')[5]? = some (addrOf gPowTablesLabel, 56) := by
    show some (g 22, 56) = _
    rw [g22]
  have hrd : ∀ b n, (rowC.regions g')[7]? = some (b, n) → 0 < n ∧ NoWrap b n ∧
      ∀ i < n, InRegions (fillEnvRegions .set B.y ++ fillRodata) (b + BitVec.ofNat 64 i) ∨
        B.a.reads (b + BitVec.ofNat 64 i) := by
    intro b n hb
    have hb' : (some (g' 23, 16) : Option (BitVec 64 × Nat)) = some (b, n) := hb
    simp only [Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [e23]
    exact ⟨by decide, hnwR, fun i hi => .inr (hsr'.2 i hi)⟩
  have hc' : SetCut rowC = true := by decide
  refine .done _ (.inr ⟨g', hA.next (B := rowC) hm hpc (σ := σLoop_2) (p := 7) (lim := dirtyAll) wLoop_edges
    (fresh_reads hpre hS8 hk rfl (by decide) (by decide) (by decide) h0' h5' hrd)
    (fun q hq => ?_) (fun q hq => ?_)
    (fun a h => dirty_cov (H := fun _ _ => False) (g := g) (g' := g') hc hc' rfl rfl (fun q hq => hq) a h fun _ h => h)
    ⟨⟨g18, g19, g20, g21, g22⟩, com_leaf hpre hS8 hc hA hcom hm f2', j,
      ⟨h26, hjc, h27, h36, buf_leaf hpre hc hA hbuf hm f2'⟩,
      by show SrowAt _ (g' 23) _; rw [e23]; exact srow_leaf hpre hS8 hc hA hm f2' hsr,
      by show NoWrap (g' 23) 16; rw [e23]; exact hnwR,
      by show ∀ i < 16, B.a.reads (g' 23 + _); rw [e23]; exact hsr'.2⟩, rfl⟩)
  · -- the aliases: the chunk's `Vec`, the row
    simp only [rowC, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · have hl4' : (rowC.envAt k g' st'.data).load 4 8 8 = cp := by
        rw [ProverAsm.Bus.X64.Coarsen.load_usize (b := g 21) (n := 32) rfl hcpE', BitVec.ofNat_toNat,
          BitVec.setWidth_eq]
      show BinOp.apply .add .W64 ((rowC.envAt k g' st'.data).load 4 8 8) (BinOp.apply .mul .W64
        (BinOp.apply .add .W64 (BinOp.apply .shr .W64 (BinOp.apply .add .W64 (g 26) (g 27)) (BitVec.ofNat 64 14))
        (BinOp.apply .mul .W64 (BinOp.apply .shr .W64 (BinOp.apply .add .W64 (g 26) (g 27))
          (BitVec.ofNat 64 14)) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = g 24 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, e24, add64, add64, mul64, mul64,
        add64, shr14, hl4', hchunk]
    · show BinOp.apply .add .W64 (g' 37) (g' 51) = g' 23 + BitVec.ofInt 64 0
      rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, add64, e37, e51, e23]
  · -- `j < 32`
    simp only [rowC, jB, List.mem_singleton] at hq
    subst hq
    show (g 26).toNat < 32
    omega

end

end

end ProverAsm.Layout.FillJob.Block.Set
