module

public import ProverAsm.Layout.TableFill.Keccak.Steps
public import ProverAsm.Layout.TableFill.Keccak.DispD
public import ProverAsm.Layout.TableFill.Set.Head

/-!
# `KeccakTable::fill`: the facts at `__tls_get_addr`'s return the dispatch kit asks

At `cT` (105) the frame holds the job's environment (`envWords`), the height twice and the rows' count (`wordsK`), the
windows' array at `80` (`ArrAt`) and the padding block at `37344` (`PadAt`), and `filled` is set. `yOf`: the
environment, in the frame from `fb`. `fillHead`: `FillHead` and the kit's head (`AtHeadK`, site `keccakK`) from `cT`'s
words, `AfterTls` and `KX`; R12 holds the environment (`keccakK.headRegs`).
-/

namespace ProverAsm.Layout.TableFill.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout ProverX64V3Clmul.DispKit
open ProverAsm.Model.Witness.Tables (TableKind runRows)
open ProverAsm.Commit.X64 (InRange.exists)
open ProverX64V3Clmul.Witness.TableFill4 (code)
open ProverAsm.Layout.TableFill.Set (wordAt_usize and64)

@[expose] public section

/-- **The job's environment in `KECCAK`'s frame** from `fb`: its five words at `2272`, the height's word at `40`, the
padding block at `37344`, the rows' count's word at `56`, the closure at `64` and the height's copy it points to at
`48`, the windows' array at `80`; the trace `ta`. -/
def yOf [Kraken.Labels] (c : Call) (ta : BitVec 64) : FillEnv :=
  ⟨fb O c + BitVec.ofNat 64 2272, fb O c + BitVec.ofNat 64 40, fb O c + BitVec.ofNat 64 37344,
    fb O c + BitVec.ofNat 64 56, fb O c + BitVec.ofNat 64 64, fb O c + BitVec.ofNat 64 80, c.ctx, ta,
    fb O c + BitVec.ofNat 64 48, 0⟩

/-! ## `cT`'s words -/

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
variable [Host] {k : Nat} {c : Call} (he : Entry c) (hk : c.kind = .keccak) (hS : O.fsz ≤ c.S)
include he hk hS

omit hk hS in
/-- A byte of the frame from offset `24`: a byte of the kit's frame from `32`, off the site's slots. -/
theorem frame_byte (hO : FrameNums O c) {x n : Nat} (hx : 24 ≤ x) (hxn : x + n ≤ O.fsz) {p : BitVec 64}
    (hp : InRange (fb O c + BitVec.ofNat 64 x) n p) :
    ∃ o, 16 ≤ o ∧ o < keccakK.fsz ∧ OffSlots keccakK (kctx O c 0) o ∧ p = (kctx O c 0).base + BitVec.ofNat 64 o := by
  obtain ⟨i, hi, rfl⟩ := InRange.exists hp
  have hf : FrameOk keccakK (kctx O c 0) := kframeOk he hO rfl 0
  have hfs : O.fsz = 72464 := rfl
  have hK : keccakK.fsz = 72480 := rfl
  refine ⟨x + i + 8, by omega, by omega, fun s hs => ?_, ?_⟩
  · simp only [keccakK, List.mem_cons, List.not_mem_nil, or_false] at hs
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

/-- **`FillHead` and the kit's head at `cT`**, from `cT`'s words, `AfterTls` and `KX`. -/
theorem fillHead (hO : FrameNums O c) {Sr : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) cT (fun g d => AfterTls c Sr 63 g d ∧ KX c g d) g st) :
    ∃ y, FillHead O keccakK c y st.data ∧ y.data = keccakK.e (kctx O c 0) ∧
      (c.a.height + runRows - 1) / runRows < 2 ^ 64 ∧
      ∀ w0 σc, HeadInv keccakK (kctx O c w0) σc c.sc.lines st.data →
        AtHeadK keccakK k (kctx O c w0) σc c.sc.lines ((c.a.height + runRows - 1) / runRows) st := by
  obtain ⟨⟨-, -, -, -, -, hdf, h63⟩, ⟨h60, h61⟩, h64, hArr, hPad⟩ := hA.p
  obtain ⟨ta, hta, -⟩ := he.ctxAt.2.1
  have hh : c.a.height < 2 ^ 64 := he.ctxAt.2.2.2.2.2.2.1
  have hlt : (c.a.height + runRows - 1) / runRows < 2 ^ 64 := by simp only [runRows]; omega
  have hn := n_eq hk
  have hsh : HeadShape O cT := shapeH fun q hq => by simp at hq; exact hq
  have hdata : off (fb O c + BitVec.ofNat 64 2272) = fun x => fb O c + BitVec.ofNat 64 (2272 + x) := by
    funext x; exact addr_add _ _ _
  refine ⟨yOf c ta, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, ?_, ?_, he.winsH, ?_⟩,
    (fb_off (fb O c) 2272).symm, hlt, fun w0 σc hI => ?_⟩
  -- the environment
  · exact cT_ptr hA (o := 2272) (x := 40) (z := 40) (by decide) rfl
  · show WordAt _ (off (fb O c + BitVec.ofNat 64 2272) 8) 8 _
    rw [hdata]; exact cT_ptr hA (z := 37344) (by decide) rfl
  · show WordAt _ (off (fb O c + BitVec.ofNat 64 2272) 16) 8 _
    rw [hdata]; exact cT_ptr hA (z := 56) (by decide) rfl
  · show WordAt _ (off (fb O c + BitVec.ofNat 64 2272) 24) 8 _
    rw [hdata]; exact cT_ptr hA (z := 64) (by decide) rfl
  · show WordAt _ (off (fb O c + BitVec.ofNat 64 2272) 32) 8 _
    rw [hdata]; exact cT_ptr hA (z := 80) (by decide) rfl
  · have h := cT_var hA (o := 40) (j := 60) (by decide)
    rwa [h60, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh] at h
  · have h := cT_var hA (o := 56) (j := 61) (by decide)
    have hr : fillRows c.kind c.a.trace = c.a.trace.keccak.size := by rw [hk]; rfl
    rw [h61, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := he.rowsLe; rw [hr] at this; omega)] at h
    rw [hr]; exact h
  · refine usizeAt_agree hta fun i hi => ?_
    have hm := usize_mapped hta i hi
    show st.data.dmem.get? (off c.ctx 24 + _) = c.m0.dmem.get? (off c.ctx 24 + _)
    rw [show off c.ctx 24 + BitVec.ofNat 64 i = off c.ctx (24 + i) from addr_add _ _ _] at hm ⊢
    exact reads_eq he hS hA hsh.rs hsh.al hsh.dirty (he.ctxReads _ (by omega)) hm
  · rw [hk]
    refine ⟨?_, ?_, fun i hi => ?_⟩
    · have h := cT_usizeR hA (r := 0) (o := 64) (v := .ptr 1 0) (by decide)
      rw [cT_base0 hA, show (Sym.ptr 1 0).eval (cT.envAt k g st.data) = (cT.envAt k g st.data).base 1 +
        BitVec.ofInt 64 0 from rfl, rsH_base (B := cT) rfl g st.data (r := 1) (j := 4) (n := 96) rfl,
        show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, show g 4 = c.ctx from hA.fixed.regs .rsi] at h
      exact wordAt_usize h le_rfl (BitVec.isLt _)
    · show WordAt _ (off (fb O c + BitVec.ofNat 64 64) 8) 8 _
      rw [show off (fb O c + BitVec.ofNat 64 64) 8 = fb O c + BitVec.ofNat 64 72 from addr_add _ _ _]
      exact cT_ptr hA (o := 72) (x := 48) (z := 48) (by decide) rfl
    · show st.data.dmem.get? (off (fb O c + BitVec.ofNat 64 48) i) =
        st.data.dmem.get? (off (fb O c + BitVec.ofNat 64 40) i)
      rw [off, off, addr_add, addr_add, ← cT_base0 hA st.data]
      exact (hA.m.known ⟨0, 48, 8, .var 60⟩ (by decide) i hi).trans
        (hA.m.known ⟨0, 40, 8, .var 60⟩ (by decide) i hi).symm
  · intro cc hc
    have hc' : cc < 137 := by rw [hk] at hc; exact hc
    have hnw : NoWrap (off (fb O c + BitVec.ofNat 64 37344) (8 * runRows * cc)) (8 * runRows) := by
      rw [show off (fb O c + BitVec.ofNat 64 37344) (8 * runRows * cc) =
        fb O c + BitVec.ofNat 64 (37344 + 256 * cc) by rw [off, addr_add]; simp only [runRows]]
      exact frame_nw' he hS (by simp only [runRows]; have : O.fsz = 72464 := rfl; omega)
    change KsAt st.data.dmem (off (fb O c + BitVec.ofNat 64 37344) (8 * runRows * cc)) _
    refine (ProverAsm.Layout.FillJob.Block.ksAt_iff (by simpa using hnw)).mpr fun i hi u hu => ?_
    simp only [List.length_replicate] at hi
    have hi' : i < 32 := by simpa only [runRows] using hi
    rw [List.getElem_replicate, off, addr_add, addr_add,
      show 37344 + (8 * runRows * cc + (8 * i + u)) = 37344 + 256 * cc + 8 * i + u by simp only [runRows]; omega]
    exact hPad cc hc' i hi' u hu
  · intro i hi
    have hi' : i < 137 := by rw [he.winLen, hn] at hi; exact hi
    obtain ⟨ht, ha⟩ := hArr i hi'
    have hwin : c.win i = c.a.windows[i] := by simp [Call.win, hi]
    rw [hwin] at ht ha
    refine ⟨?_, fun hne => ?_⟩
    · show WordAt _ (off (fb O c + BitVec.ofNat 64 80) (16 * i)) 1 _
      rw [off, addr_add]
      split_ifs at ht ⊢ <;> exact wordAt_usize ht (by decide) (by decide)
    · show UsizeAt _ (off (fb O c + BitVec.ofNat 64 80) (16 * i + 8)) _
      rw [off, addr_add, ← Nat.add_assoc]
      exact (ha hne).1
  -- the frame's bytes
  · intro p ⟨r, hr, hin⟩ hnc
    rw [hk] at hr
    simp only [fillEnvRegions, fillClosureRegions, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact frame_byte he hO (x := 2272) (by decide) (by dsimp only; decide) hin
    · exact frame_byte he hO (x := 40) (by decide) (by dsimp only; decide) hin
    · exact frame_byte he hO (x := 37344) (by decide) (by dsimp only; decide) hin
    · exact frame_byte he hO (x := 56) (by decide) (by dsimp only; decide) hin
    · exact frame_byte he hO (x := 80) (by decide) (by dsimp only; decide) hin
    · exact absurd hin hnc
    · exact frame_byte he hO (x := 64) (by decide) (by dsimp only; decide) hin
    · exact frame_byte he hO (x := 48) (by decide) (by dsimp only; decide) hin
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
  · have h := cT_usizeR hA (r := 10) (o := 0) (v := .lit 137) (by decide)
    rw [base10 hA rfl rfl st.data, show (off c.ctx 96 + BitVec.ofNat 64 0) = off c.ctx 96 from BitVec.add_zero _] at h
    rw [hn]; exact h
  -- the kit's head
  · have hrg : ∀ r v, cT.S.reg r = some v → st.data.regs.get64 r = v.eval (cT.envAt k g st.data) := hA.m.regs
    refine ⟨hA.pc, ?_, ?_, ?_, hlt, hI, hdf, fun r hr => ?_, .inr (.inr (.inr (List.cons_ne_nil _ _))),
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
    · simp only [keccakK, List.mem_singleton] at hr
      subst hr
      show st.data.regs.get64 .r12 = fb O c - 8#64 + BitVec.ofNat 64 (2272 + 8)
      rw [fb_off, hrg .r12 (.ptr 0 2272) rfl]
      show (cT.envAt k g st.data).base 0 + BitVec.ofInt 64 2272 = _
      rw [cT_base0 hA]
      rfl
    · have h13 : env'.regs .r13 = BitVec.ofNat 64 c.a.height := by
        rw [hz (.r13, .reg .r13) (List.mem_singleton_self _)]
        show st.data.regs.get64 .r13 = _
        rw [hrg .r13 (.var 60) rfl]
        exact h60
      show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env'.regs .r13) (env'.regs .r13)) (BitVec.ofNat 64 0) = _
      rw [h13, and64, ProverX64V3Clmul.Trace.eq_apply hh (by decide)]
      simp only [runRows]
      exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩

end

/-- **`KECCAK`'s dispatch**, lane B's kit at its site (`fillDisp_of keccakD keccakI` with `fillHead`), under `drain`'s
contract on a fill's job (`Sj` bytes of stack), the trampolines' and the futex wake's (`Sw`). -/
theorem keccakDisp [Host] {k : Nat} (hp : Placed code k) {c : Call} (he : Entry c) (hk : c.kind = .keccak)
    {Sr Sj Sw : Nat} (hSj : Sj + drainFrame + 8 ≤ c.S - O.fsz) (hSw : Sw + 8 ≤ c.S - O.fsz)
    (htb : c.sc.tbs 0 = c.tb) (hdrain : FillDrainSpec c.rt Sj c.sc.off c.cell)
    (hjob : FillJobSpec c.rt Sj c.sc.off c.cell) (hwake : FutexWakeSpec Sw) :
    FillDisp k O cT cD c (fun g d => AfterTls c Sr 63 g d ∧ KX c g d) := by
  have hS : O.fsz ≤ c.S := by have : O.fsz = 72464 := rfl; omega
  have hO : FrameNums O c := ⟨by decide, by decide, by omega⟩
  exact fillDisp_of keccakD keccakI hp he hO rfl (by decide) htb
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_self ..))))) (by rw [hk]; rfl)
    (v := keccakVtable) (by rw [hk]; simp [tableKinds, tableVtables, ProverAsm.Model.Witness.Tables.tables])
    (by decide) (shapeH fun q hq => by simp at hq; exact hq) (by decide)
    (fun w hw => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hw))))
    (res := 63) (fun _ _ h => h.1) hSj hSw hdrain hjob hwake fun _ _ hA => fillHead he hk hS hO hA

end

end ProverAsm.Layout.TableFill.Keccak
