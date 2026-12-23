module

public import ProverAsm.Layout.TableFill.Set.Steps
public import ProverAsm.Layout.TableFill.Set.Disp
public import ProverAsm.Layout.TableFill.FillDisp

/-!
# `SetTable::fill`: the facts at `__tls_get_addr`'s return the dispatch kit asks

At `cT` (266) the frame holds the job's environment (`envWords`, `arrayWords`, `padWords`) and `filled` is set.
`yOf`: the environment, in the frame from `fb`. `fillHead`: `FillHead` and the kit's head (`AtHeadK`, site `setK`) from
`cT`'s words and `TP`.
-/

namespace ProverAsm.Layout.TableFill.Set

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout ProverX64V3Clmul.DispKit
open ProverAsm.Model.Witness.Tables (TableKind runRows)
open ProverAsm.Commit.X64 (InRange.exists)
open ProverX64V3Clmul.Witness.TableFill (code)

@[expose] public section

/-- **The job's environment in `SET`'s frame** from `fb`: its five words at `48`, the height's word at `24`, the
padding block at `256`, the rows' count's word at `104`, the closure at `240` and its slot at `96`, the windows' array
at `112`; the trace `ta`. -/
def yOf [Kraken.Labels] (c : Call) (ta : BitVec 64) : FillEnv :=
  ⟨fb O c + BitVec.ofNat 64 48, fb O c + BitVec.ofNat 64 24, fb O c + BitVec.ofNat 64 256,
    fb O c + BitVec.ofNat 64 104, fb O c + BitVec.ofNat 64 240, fb O c + BitVec.ofNat 64 112, c.ctx, ta,
    fb O c + BitVec.ofNat 64 96, 0⟩

/-- A `usize` below `256 ^ m` is the word of its low `m` bytes. -/
theorem wordAt_usize {d : DataMem} {a : BitVec 64} {v m : Nat} (h : UsizeAt d a v) (hm : m ≤ 8)
    (hv : v < 256 ^ m) : WordAt d a m v :=
  wordAt_of_digits hv fun i hi => by
    rw [ProverAsm.Bus.X64.bytes_of_usizeAt h i (by omega)]
    simp only [Sym.byteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1, Nat.pow_mul]

theorem and64 (x : BitVec 64) : BinOp.apply .and .W64 x x = x := by
  simp [BinOp.apply, low, ext]

/-! ## `cT`'s words -/

theorem memW {w : Write} (h : w ∈ wordsW) : w ∈ cT.words :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))
theorem memE {w : Write} (h : w ∈ envWords) : w ∈ cT.words :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
theorem memA {w : Write} (h : w ∈ arrayWords) : w ∈ cT.words :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
theorem memP {w : Write} (h : w ∈ padWords) : w ∈ cT.words :=
  List.mem_append_left _ (List.mem_append_right _ h)

section
variable [Host] {k : Nat} {c : Call} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState} (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) cT P g st)
include hA

theorem cT_base0 (d : MachineData) : (cT.envAt k g d).base 0 = fb O c := by
  rw [rsH_base (B := cT) rfl g d (r := 0) (j := 17) (n := O.fsz + 8) rfl]
  exact eq_sub_of_add_eq hA.fixed.base

/-- **A word `cT` knows** in region `r`. -/
theorem cT_usizeR {r o : Nat} {v : Sym} (hw : (⟨r, o, 8, v⟩ : Write) ∈ cT.words) :
    UsizeAt st.data.dmem ((cT.envAt k g st.data).base r + BitVec.ofNat 64 o) (v.eval (cT.envAt k g st.data)).toNat :=
  ProverAsm.Bus.X64.usizeAt_of_bytes fun i hi => by
    rw [addr_add]
    exact hA.m.known _ hw i hi

/-- **A frame word `cT` knows.** -/
theorem cT_usize {o : Nat} {v : Sym} (hw : (⟨0, o, 8, v⟩ : Write) ∈ cT.words) :
    UsizeAt st.data.dmem (fb O c + BitVec.ofNat 64 o) (v.eval (cT.envAt k g st.data)).toNat := by
  have h := cT_usizeR hA hw
  rwa [cT_base0 hA] at h

/-- **A frame word `cT` knows to be a frame address.** -/
theorem cT_ptr {o x : Nat} {z : Int} (hw : (⟨0, o, 8, .ptr 0 z⟩ : Write) ∈ cT.words)
    (hz : BitVec.ofInt 64 z = BitVec.ofNat 64 x) :
    WordAt st.data.dmem (fb O c + BitVec.ofNat 64 o) 8 (fb O c + BitVec.ofNat 64 x).toNat := by
  have h := cT_usize hA hw
  rw [show (Sym.ptr 0 z).eval (cT.envAt k g st.data) = (cT.envAt k g st.data).base 0 + BitVec.ofInt 64 z from rfl,
    cT_base0 hA, hz] at h
  exact wordAt_usize h le_rfl (BitVec.isLt _)

/-- **A frame word `cT` knows to be a ghost.** -/
theorem cT_var {o j : Nat} (hw : (⟨0, o, 8, .var j⟩ : Write) ∈ cT.words) :
    UsizeAt st.data.dmem (fb O c + BitVec.ofNat 64 o) (g j).toNat :=
  cT_usize hA hw

end

section
variable [Host] {k : Nat} {c : Call} (he : Entry c) (hk : c.kind = .set) (hS : O.fsz ≤ c.S)
include he hk hS

omit hk hS in
/-- A byte of the frame from offset `24`: a byte of the kit's frame from `32`, off the site's slots. -/
theorem frame_byte (hO : FrameNums O c) {x n : Nat} (hx : 24 ≤ x) (hxn : x + n ≤ O.fsz) {p : BitVec 64}
    (hp : InRange (fb O c + BitVec.ofNat 64 x) n p) :
    ∃ o, 16 ≤ o ∧ o < setK.fsz ∧ OffSlots setK (kctx O c 0) o ∧ p = (kctx O c 0).base + BitVec.ofNat 64 o := by
  obtain ⟨i, hi, rfl⟩ := InRange.exists hp
  have hf : FrameOk setK (kctx O c 0) := kframeOk he hO rfl 0
  have hfs : O.fsz = 2352 := rfl
  have hK : setK.fsz = 2368 := rfl
  refine ⟨x + i + 8, by omega, by omega, fun s hs => ?_, ?_⟩
  · simp only [setK, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> dsimp only
    · exact offSlot_of hf (by omega) (by rw [hK]; decide) (.inr (by omega))
    · exact offSlot_of hf (by omega) (by rw [hK]; decide) (.inr (by omega))
  · show _ = fb O c - 8#64 + BitVec.ofNat 64 (x + i + 8)
    rw [fb_off, addr_add]

omit hk in
theorem frame_nw' {x n : Nat} (hxn : x + n ≤ O.fsz + 8) : NoWrap (fb O c + BitVec.ofNat 64 x) n := by
  have h := frame_nw he hS (O := O)
  unfold NoWrap at h ⊢
  by_cases hn : n = 0
  · subst hn; omega
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- **`FillHead` and the kit's head at `cT`**, from `cT`'s words and `TP`. -/
theorem fillHead (hO : FrameNums O c) {Sr : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) cT (TP c Sr) g st) :
    ∃ y, FillHead O setK c y st.data ∧ y.data = setK.e (kctx O c 0) ∧
      (c.a.height + runRows - 1) / runRows < 2 ^ 64 ∧
      ∀ w0 σc, HeadInv setK (kctx O c w0) σc c.sc.lines st.data →
        AtHeadK setK k (kctx O c w0) σc c.sc.lines ((c.a.height + runRows - 1) / runRows) st := by
  obtain ⟨⟨-, -, -, -, -, hdf, h63⟩, hW, ⟨h61, ta, hta, h62⟩, hpad, h64⟩ := hA.p
  have h60 : g 60 = BitVec.ofNat 64 c.a.height := hW.1
  have hh : c.a.height < 2 ^ 64 := he.ctxAt.2.2.2.2.2.2.1
  have hlt : (c.a.height + runRows - 1) / runRows < 2 ^ 64 := by simp only [runRows]; omega
  have hlen : c.a.windows.length = 8 := he.winLen.trans (n_eq hk)
  have hsh : HeadShape O cT := ⟨rfl, rfl, rfl, fun q hq => by
    simp only [cT, List.mem_cons, List.not_mem_nil, or_false] at hq; exact hq⟩
  have hdata : off (fb O c + BitVec.ofNat 64 48) = fun x => fb O c + BitVec.ofNat 64 (48 + x) := by
    funext x; exact addr_add _ _ _
  refine ⟨yOf c ta, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, ?_, ?_, he.winsH, ?_⟩,
    (fb_off (fb O c) 48).symm, hlt, fun w0 σc hI => ?_⟩
  -- the environment
  · exact cT_ptr hA (o := 48) (x := 24) (z := 24) (memE (by decide)) rfl
  · show WordAt _ (off (fb O c + BitVec.ofNat 64 48) 8) 8 _
    rw [hdata]; exact cT_ptr hA (z := 256) (memE (by decide)) rfl
  · show WordAt _ (off (fb O c + BitVec.ofNat 64 48) 16) 8 _
    rw [hdata]; exact cT_ptr hA (z := 104) (memE (by decide)) rfl
  · show WordAt _ (off (fb O c + BitVec.ofNat 64 48) 24) 8 _
    rw [hdata]; exact cT_ptr hA (z := 240) (memE (by decide)) rfl
  · show WordAt _ (off (fb O c + BitVec.ofNat 64 48) 32) 8 _
    rw [hdata]; exact cT_ptr hA (z := 112) (memE (by decide)) rfl
  · have h := cT_var hA (o := 24) (j := 60) (memW (by decide))
    rwa [h60, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh] at h
  · have h := cT_var hA (o := 104) (j := 61) (memW (by decide))
    have hr : fillRows c.kind c.a.trace = c.a.trace.set.size := by rw [hk]; rfl
    rw [h61, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := he.rowsLe; rw [hr] at this; omega)] at h
    rw [hr]; exact h
  · refine usizeAt_agree hta fun i hi => ?_
    have hm := usize_mapped hta i hi
    show st.data.dmem.get? (off c.ctx 24 + _) = c.m0.dmem.get? (off c.ctx 24 + _)
    rw [show off c.ctx 24 + BitVec.ofNat 64 i = off c.ctx (24 + i) from addr_add _ _ _] at hm ⊢
    exact reads_eq he hS hA hsh.rs hsh.al hsh.dirty (he.ctxReads _ (by omega)) hm
  · rw [hk]
    refine ⟨cT_ptr hA (o := 240) (x := 96) (z := 96) (memW (by decide)) rfl, ?_, ?_⟩
    · have h := cT_usizeR hA (r := 0) (o := 96) (v := .ptr 1 0) (memW (by decide))
      rw [cT_base0 hA, show (Sym.ptr 1 0).eval (cT.envAt k g st.data) = (cT.envAt k g st.data).base 1 +
        BitVec.ofInt 64 0 from rfl, rsH_base (B := cT) rfl g st.data (r := 1) (j := 4) (n := 96) rfl,
        show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, show g 4 = c.ctx from hA.fixed.regs .rsi] at h
      exact wordAt_usize h le_rfl (BitVec.isLt _)
    · have h := cT_var hA (o := 248) (j := 62) (memW (by decide))
      rw [h62, BitVec.add_comm (64#64) ta] at h
      show WordAt _ (off (fb O c + BitVec.ofNat 64 240) 8) 8 (off ta 64).toNat
      rw [show off (fb O c + BitVec.ofNat 64 240) 8 = fb O c + BitVec.ofNat 64 248 from addr_add _ _ _]
      exact wordAt_usize h le_rfl (BitVec.isLt _)
  · intro cc hc
    rw [hk] at hc ⊢
    change cc < 8 at hc
    have hnw : NoWrap (off (fb O c + BitVec.ofNat 64 256) (8 * runRows * cc)) (8 * runRows) := by
      rw [show off (fb O c + BitVec.ofNat 64 256) (8 * runRows * cc) = fb O c + BitVec.ofNat 64 (256 + 256 * cc)
        by rw [off, addr_add]; simp only [runRows]]
      exact frame_nw' he hS (by simp only [runRows]; have : O.fsz = 2352 := rfl; omega)
    change KsAt st.data.dmem (off (fb O c + BitVec.ofNat 64 256) (8 * runRows * cc)) _
    refine (ProverAsm.Layout.FillJob.Block.ksAt_iff (by simpa using hnw)).mpr fun i hi u hu => ?_
    simp only [List.length_replicate] at hi
    rw [List.getElem_replicate]
    have hw := cT_var hA (o := 256 + 256 * cc + 8 * i) (j := 80 + cc) (memP
      (List.mem_flatMap.mpr ⟨cc, List.mem_range.mpr hc, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩⟩))
    have hb := ProverAsm.Bus.X64.bytes_of_usizeAt hw u hu
    rw [hpad cc hc, BitVec.ofNat_toNat, BitVec.setWidth_eq, hk] at hb
    rw [← hb, off, addr_add, addr_add, addr_add]
    simp only [runRows]
    congr 3
    omega
  · intro i hi
    have hi8 : i < 8 := by omega
    obtain ⟨hD1, hD2⟩ := hW.2.1 i hi8
    have hwin : c.win i = c.a.windows[i] := by simp [Call.win, hi]
    have hD1' : g (30 + i) = if c.a.windows[i].2 = 0 then 0#64 else 1#64 := by rw [← hwin]; exact hD1
    have hD2' : c.a.windows[i].2 ≠ 0 → g (50 + i) = c.a.windows[i].1 := fun h => by
      rw [← hwin] at h ⊢; exact (hD2 h).1
    have ht := cT_var hA (o := 112 + 16 * i) (j := 30 + i) (memA
      (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi8, by simp⟩))
    rw [hD1'] at ht
    refine ⟨?_, fun hne => ?_⟩
    · show WordAt _ (off (fb O c + BitVec.ofNat 64 112) (16 * i)) 1 _
      rw [off, addr_add]
      split_ifs at ht ⊢ <;> exact wordAt_usize ht (by decide) (by decide)
    · have ha := cT_var hA (o := 120 + 16 * i) (j := 50 + i) (memA
        (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi8, by simp⟩))
      rw [hD2' hne] at ha
      show UsizeAt _ (off (fb O c + BitVec.ofNat 64 112) (16 * i + 8)) _
      rw [off, addr_add, show 112 + (16 * i + 8) = 120 + 16 * i by omega]
      exact ha
  -- the frame's bytes
  · intro p ⟨r, hr, hin⟩ hnc
    rw [hk] at hr
    simp only [fillEnvRegions, fillClosureRegions, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact frame_byte he hO (x := 48) (by decide) (by dsimp only; decide) hin
    · exact frame_byte he hO (x := 24) (by decide) (by dsimp only; decide) hin
    · exact frame_byte he hO (x := 256) (by decide) (by dsimp only; decide) hin
    · exact frame_byte he hO (x := 104) (by decide) (by dsimp only; decide) hin
    · exact frame_byte he hO (x := 112) (by decide) (by dsimp only; decide) hin
    · exact absurd hin hnc
    · exact frame_byte he hO (x := 240) (by decide) (by dsimp only; decide) hin
    · exact frame_byte he hO (x := 96) (by decide) (by dsimp only; decide) hin
  · intro r hr
    rw [hk] at hr
    simp only [fillEnvRegions, fillClosureRegions, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact frame_nw' he hS (by dsimp only; decide)
    · exact frame_nw' he hS (by dsimp only; decide)
    · exact frame_nw' he hS (by dsimp only; decide)
    · exact frame_nw' he hS (by dsimp only; decide)
    · exact frame_nw' he hS (by dsimp only; decide)
    · exact he.ctxNw
    · exact frame_nw' he hS (by dsimp only; decide)
    · exact frame_nw' he hS (by dsimp only; decide)
  · have h := cT_usizeR hA (r := 10) (o := 0) (v := .lit 8) (List.mem_append_right _ (List.mem_singleton_self _))
    rw [base10 hA rfl rfl st.data, show (off c.ctx 96 + BitVec.ofNat 64 0) = off c.ctx 96 from BitVec.add_zero _] at h
    rw [n_eq hk]; exact h
  -- the kit's head
  · have hrg : ∀ r v, cT.S.reg r = some v → st.data.regs.get64 r = v.eval (cT.envAt k g st.data) := hA.m.regs
    refine ⟨hA.pc, ?_, ?_, ?_, hlt, hI, hdf, (fun r hr => by cases hr), .inr (.inr (.inr (List.cons_ne_nil _ _))),
      .inr fun env' hz => ?_⟩
    · show st.data.regs.get64 .rsp = fb O c - 8#64 + BitVec.ofNat 64 (8 + 8)
      rw [fb_off, hrg .rsp (.ptr 0 8) rfl]
      show (cT.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
      rw [cT_base0 hA]
      rfl
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rax) (Kraken.label! inTaskDtpoffLabel).toBitVec = c.tb + _
      rw [ProverX64V3Clmul.Trace.add_apply, hrg .rax (.var 63) rfl]
      show g 63 + _ = _
      rw [h63]
      rfl
    · show st.data.regs.get64 .r15 = _
      rw [hrg .r15 (.var 64) rfl]
      exact h64
    · have h14 : env'.regs .r14 = BitVec.ofNat 64 c.a.height := by
        rw [hz (.r14, .reg .r14) (List.mem_singleton_self _)]
        show st.data.regs.get64 .r14 = _
        rw [hrg .r14 (.var 60) rfl]
        exact h60
      show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env'.regs .r14) (env'.regs .r14)) (BitVec.ofNat 64 0) = _
      rw [h14, and64, ProverX64V3Clmul.Trace.eq_apply hh (by decide)]
      simp only [runRows]
      exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩

end

end

end ProverAsm.Layout.TableFill.Set
