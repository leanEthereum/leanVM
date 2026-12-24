module

public import ProverAsm.Layout.TableFill.Deref.Steps
public import ProverAsm.Layout.TableFill.Deref.Disp
public import ProverAsm.Layout.TableFill.HeadWords

/-!
# `DerefTable::fill`: the facts at `__tls_get_addr`'s return the dispatch kit asks

At `__tls_get_addr`'s return the frame holds the job's environment (`envWords` at `4288`, `arrayWords`, `padWords 448`)
and `filled` is set. `yOf`: the environment, in the frame from `fb`. `headCols`: `FillHead` and the kit's head
(`AtHeadK`) at any cut with `cT`'s words and registers, for any site laid out as `derefK` (`DerefLike`), from the
facts `TP` states. `Arith`'s fill has `DEREF`'s frame and words and its own site (`arithK`), so it uses `headCols` too.
`fillHead`: `DEREF`'s. `derefDisp`: `DEREF`'s dispatch from the kit's (`fillDisp_of derefD derefI`).
-/

namespace ProverAsm.Layout.TableFill.Deref

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout ProverX64V3Clmul.DispKit
open ProverAsm.Model.Witness.Tables (TableKind runRows)
open ProverAsm.Commit.X64 (InRange.exists)
open ProverX64V3Clmul.Witness.TableFill2 (code)

@[expose] public section

/-- **The job's environment in `DEREF`'s frame** from `fb`: its five words at `4288`, the height's word at `88`, the
padding block's copy at `448`, the rows' count's word at `184`, the closure at `432` and its slot at `176`, the
windows' array at `192`; the trace `ta`. -/
def yOf [Kraken.Labels] (O : Offs) (c : Call) (ta : BitVec 64) : FillEnv :=
  ⟨fb O c + BitVec.ofNat 64 4288, fb O c + BitVec.ofNat 64 88, fb O c + BitVec.ofNat 64 448,
    fb O c + BitVec.ofNat 64 184, fb O c + BitVec.ofNat 64 432, fb O c + BitVec.ofNat 64 192, c.ctx, ta,
    fb O c + BitVec.ofNat 64 176, 0⟩

/-- **A site laid out as `derefK`**: its frame, its environment's word, `IN_TASK`'s address after
`__tls_get_addr`, the count in R15, the environment in R12, `IN_TASK`'s address in RBP, the inline test on R14, its
slots. -/
structure DerefLike (K : DispSite) : Prop where
  fsz : K.fsz = 8192
  data : K.data = 4296
  itS : K.itS = .bin .add .W64 (.reg .rax) (.label inTaskDtpoffLabel)
  nS : K.nS = .reg .r15
  headRegs : K.headRegs = [(.r12, .lea 4296)]
  itRegs : K.itRegs = [.rbp]
  cI : K.cI = .cmp .eq .W64 (.bin .and .W64 (.reg .r14) (.reg .r14)) (.lit 0)
  zR : K.zR = [(.r14, .reg .r14)]
  slots : K.slots = [(32, 8, .lock), (24, 4, .zero)]
  nt : K.nt = none

theorem derefK_like : DerefLike derefK := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A table whose closure is `cols`' (`XOR`, `MUL`, `DEREF`): its claims, its bytes. -/
theorem cols_closure {kind : TableKind} (hk : kind = .deref ∨ ∃ x, kind = .arith x) (d : DataMem) (y : FillEnv) :
    (FillClosureAt d kind y ↔ WordAt d y.clo 8 y.cs.toNat ∧ WordAt d y.cs 8 y.ctx.toNat ∧
      WordAt d (off y.clo 8) 8 (off y.ta (traceRowsOff kind)).toNat) ∧
      fillClosureRegions kind y = [(y.clo, 16), (y.cs, 8)] := by
  rcases hk with rfl | ⟨x, rfl⟩ <;> exact ⟨Iff.rfl, rfl⟩

/-! ## `cT`'s words -/

theorem memW {w : Write} (h : w ∈ wordsW) : w ∈ cT.words :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ h))))
theorem memA {w : Write} (h : w ∈ arrayWords) : w ∈ cT.words :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
theorem memP {w : Write} (h : w ∈ padWords 448) : w ∈ cT.words :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
theorem memE {w : Write} (h : w ∈ envWords) : w ∈ cT.words :=
  List.mem_append_left _ (List.mem_append_right _ h)

section
variable [Host] {O : Offs} {c : Call} (he : Entry c) (hS : O.fsz ≤ c.S)
include he hS

/-- **`FillHead` and the kit's head** at a cut `B` with `cT`'s words and registers, for a site laid out as `derefK`
and a table whose closure is `cols`', from `TP`'s facts: `__tls_get_addr`'s return (`AfterTls`), the windows (ghosts
`100 + i`, `120 + i`, the height `60`), the trace's rows' count (`61`) and rows' word (`62`), the padding row's words
(`160 + j`) and the tasks' count (`64`). -/
theorem headCols (hO : FrameNums O c) (hfs : O.fsz = 8176) (hkind : c.kind = .deref ∨ ∃ x, c.kind = .arith x)
    {K : DispSite} (hK : DerefLike K) {k : Nat} {B : Cut2} (hsh : HeadShape O B) (hBw : B.words = cT.words)
    (hBi : B.i = K.head) (hrsp : B.S.reg .rsp = some (.ptr 0 8)) (hrax : B.S.reg .rax = some (.var 63))
    (hr14 : B.S.reg .r14 = some (.var 60)) (hr15 : B.S.reg .r15 = some (.var 64))
    (hr12 : B.S.reg .r12 = some (.ptr 0 4288)) {P : (Nat → BitVec 64) → MachineData → Prop} {Sr : Nat}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) B P g st)
    (hT : AfterTls c Sr 63 g st.data) (hW : WinsP ⟨100, 120, 140, 60⟩ c 15 none g)
    (h61 : g 61 = BitVec.ofNat 64 (fillRows c.kind c.a.trace)) {ta : BitVec 64}
    (hta : UsizeAt c.m0.dmem (off c.ctx 24) ta.toNat) (h62 : g 62 = BitVec.ofNat 64 (traceRowsOff c.kind) + ta)
    (hpad : ∀ j < 15, g (160 + j) = kWord (c.kind.padding.getD j 0))
    (h64 : g 64 = BitVec.ofNat 64 ((c.a.height + runRows - 1) / runRows)) :
    ∃ y, FillHead O K c y st.data ∧ y.data = K.e (kctx O c 0) ∧
      (c.a.height + runRows - 1) / runRows < 2 ^ 64 ∧
      ∀ w0 σc, HeadInv K (kctx O c w0) σc c.sc.lines st.data →
        AtHeadK K k (kctx O c w0) σc c.sc.lines ((c.a.height + runRows - 1) / runRows) st := by
  obtain ⟨-, -, -, -, -, hdf, h63⟩ := hT
  have hn : c.kind.nCommittedColumns = 15 := by
    rcases hkind with h | ⟨x, h⟩ <;> simp [h, TableKind.nCommittedColumns]
  have hcl := cols_closure hkind st.data.dmem (yOf O c ta)
  have h60 : g 60 = BitVec.ofNat 64 c.a.height := hW.1
  have hh : c.a.height < 2 ^ 64 := he.ctxAt.2.2.2.2.2.2.1
  have hlt : (c.a.height + runRows - 1) / runRows < 2 ^ 64 := by simp only [runRows]; omega
  have hlen : c.a.windows.length = 15 := he.winLen.trans hn
  have hKf : K.fsz = 8192 := hK.fsz
  have hmem : ∀ {w : Write}, w ∈ cT.words → w ∈ B.words := fun h => hBw ▸ h
  have hdata : off (fb O c + BitVec.ofNat 64 4288) = fun x => fb O c + BitVec.ofNat 64 (4288 + x) := by
    funext x; exact addr_add _ _ _
  have hitR : K.itRegs ≠ [] := by rw [hK.itRegs]; exact List.cons_ne_nil _ _
  have hreg : ∀ r v, B.S.reg r = some v → st.data.regs.get64 r = v.eval (B.envAt k g st.data) := hA.m.regs
  refine ⟨yOf O c ta, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, ?_, ?_, he.winsH, ?_⟩,
    by rw [DispSite.e, hK.data]; exact (fb_off (fb O c) 4288).symm, hlt, fun w0 σc hI => ?_⟩
  -- the environment
  · exact b_ptr hsh.rs hA (o := 4288) (x := 88) (z := 88) (hmem (memE (by decide))) rfl
  · show WordAt _ (off (fb O c + BitVec.ofNat 64 4288) 8) 8 _
    rw [hdata]; exact b_ptr hsh.rs hA (z := 448) (hmem (memE (by decide))) rfl
  · show WordAt _ (off (fb O c + BitVec.ofNat 64 4288) 16) 8 _
    rw [hdata]; exact b_ptr hsh.rs hA (z := 184) (hmem (memE (by decide))) rfl
  · show WordAt _ (off (fb O c + BitVec.ofNat 64 4288) 24) 8 _
    rw [hdata]; exact b_ptr hsh.rs hA (z := 432) (hmem (memE (by decide))) rfl
  · show WordAt _ (off (fb O c + BitVec.ofNat 64 4288) 32) 8 _
    rw [hdata]; exact b_ptr hsh.rs hA (z := 192) (hmem (memE (by decide))) rfl
  · have h := b_var hsh.rs hA (o := 88) (j := 60) (hmem (memW (by decide)))
    rwa [h60, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh] at h
  · have h := b_var hsh.rs hA (o := 184) (j := 61) (hmem (memW (by decide)))
    rwa [h61, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := he.rowsLe; omega)] at h
  · refine usizeAt_agree hta fun i hi => ?_
    have hm := usize_mapped hta i hi
    show st.data.dmem.get? (off c.ctx 24 + _) = c.m0.dmem.get? (off c.ctx 24 + _)
    rw [show off c.ctx 24 + BitVec.ofNat 64 i = off c.ctx (24 + i) from addr_add _ _ _] at hm ⊢
    exact reads_eq he hS hA hsh.rs hsh.al hsh.dirty (he.ctxReads _ (by omega)) hm
  · refine (hcl.1.mpr ⟨b_ptr hsh.rs hA (o := 432) (x := 176) (z := 176) (hmem (memW (by decide)))
      rfl, ?_, ?_⟩)
    · have h := b_usizeR hA (r := 0) (o := 176) (v := .ptr 1 0) (hmem (memW (by decide)))
      rw [b_base0 hsh.rs hA, show (Sym.ptr 1 0).eval (B.envAt k g st.data) = (B.envAt k g st.data).base 1 +
        BitVec.ofInt 64 0 from rfl, rsH_base (B := B) hsh.rs g st.data (r := 1) (j := 4) (n := 96) rfl,
        show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, show g 4 = c.ctx from hA.fixed.regs .rsi] at h
      exact wordAt_usize h le_rfl (BitVec.isLt _)
    · have h := b_var hsh.rs hA (o := 440) (j := 62) (hmem (memW (by decide)))
      rw [h62, BitVec.add_comm _ ta] at h
      show WordAt _ (off (fb O c + BitVec.ofNat 64 432) 8) 8 (off ta (traceRowsOff c.kind)).toNat
      rw [show off (fb O c + BitVec.ofNat 64 432) 8 = fb O c + BitVec.ofNat 64 440 from addr_add _ _ _]
      exact wordAt_usize h le_rfl (BitVec.isLt _)
  · intro cc hc
    replace hc : cc < 15 := hn ▸ hc
    have hnw : NoWrap (off (fb O c + BitVec.ofNat 64 448) (8 * runRows * cc)) (8 * runRows) := by
      rw [show off (fb O c + BitVec.ofNat 64 448) (8 * runRows * cc) = fb O c + BitVec.ofNat 64 (448 + 256 * cc)
        by rw [off, addr_add]; simp only [runRows]]
      exact frame_nw' he hS (by simp only [runRows]; omega)
    change KsAt st.data.dmem (off (fb O c + BitVec.ofNat 64 448) (8 * runRows * cc)) _
    refine (ProverAsm.Layout.FillJob.Block.ksAt_iff (by simpa using hnw)).mpr fun i hi u hu => ?_
    simp only [List.length_replicate] at hi
    rw [List.getElem_replicate]
    have hw := b_var hsh.rs hA (o := 448 + 256 * cc + 8 * i) (j := 160 + cc) (hmem (memP
      (List.mem_flatMap.mpr ⟨cc, List.mem_range.mpr hc, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩⟩)))
    have hb := ProverAsm.Bus.X64.bytes_of_usizeAt hw u hu
    rw [hpad cc hc, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hb
    rw [← hb, off, addr_add, addr_add, addr_add]
    simp only [runRows]
    congr 3
    omega
  · intro i hi
    have hi15 : i < 15 := by omega
    obtain ⟨hD1, hD2⟩ := hW.2.1 i hi15
    have hwin : c.win i = c.a.windows[i] := by simp [Call.win, hi]
    have hD1' : g (100 + i) = if c.a.windows[i].2 = 0 then 0#64 else 1#64 := by rw [← hwin]; exact hD1
    have hD2' : c.a.windows[i].2 ≠ 0 → g (120 + i) = c.a.windows[i].1 := fun h => by
      rw [← hwin] at h ⊢; exact (hD2 h).1
    have ht := b_var hsh.rs hA (o := 192 + 16 * i) (j := 100 + i) (hmem (memA
      (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi15, by simp⟩)))
    rw [hD1'] at ht
    refine ⟨?_, fun hne => ?_⟩
    · show WordAt _ (off (fb O c + BitVec.ofNat 64 192) (16 * i)) 1 _
      rw [off, addr_add]
      split_ifs at ht ⊢ <;> exact wordAt_usize ht (by decide) (by decide)
    · have ha := b_var hsh.rs hA (o := 200 + 16 * i) (j := 120 + i) (hmem (memA
        (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi15, by simp⟩)))
      rw [hD2' hne] at ha
      show UsizeAt _ (off (fb O c + BitVec.ofNat 64 192) (16 * i + 8)) _
      rw [off, addr_add, show 192 + (16 * i + 8) = 200 + 16 * i by omega]
      exact ha
  -- the frame's bytes
  · intro p ⟨r, hr, hin⟩ hnc
    rw [fillEnvRegions, hcl.2] at hr
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact frame_byte he hO (by rw [hK.fsz, hfs]) hK.slots (x := 4288) (by decide) (by dsimp only; omega) hin
    · exact frame_byte he hO (by rw [hK.fsz, hfs]) hK.slots (x := 88) (by decide) (by dsimp only; omega) hin
    · exact frame_byte he hO (by rw [hK.fsz, hfs]) hK.slots (x := 448) (by decide)
        (by dsimp only; rw [hn]; simp only [runRows]; omega) hin
    · exact frame_byte he hO (by rw [hK.fsz, hfs]) hK.slots (x := 184) (by decide) (by dsimp only; omega) hin
    · exact frame_byte he hO (by rw [hK.fsz, hfs]) hK.slots (x := 192) (by decide) (by dsimp only; rw [hn]; omega) hin
    · exact absurd hin hnc
    · exact frame_byte he hO (by rw [hK.fsz, hfs]) hK.slots (x := 432) (by decide) (by dsimp only; omega) hin
    · exact frame_byte he hO (by rw [hK.fsz, hfs]) hK.slots (x := 176) (by decide) (by dsimp only; omega) hin
  · intro r hr
    rw [fillEnvRegions, hcl.2] at hr
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact frame_nw' he hS (by dsimp only; omega)
    · exact frame_nw' he hS (by dsimp only; omega)
    · exact frame_nw' he hS (by dsimp only; rw [hn]; simp only [runRows]; omega)
    · exact frame_nw' he hS (by dsimp only; omega)
    · exact frame_nw' he hS (by dsimp only; rw [hn]; omega)
    · exact he.ctxNw
    · exact frame_nw' he hS (by dsimp only; omega)
    · exact frame_nw' he hS (by dsimp only; omega)
  · have h := b_usizeR hA (r := 10) (o := 0) (v := .lit 15) (hmem (List.mem_append_right _
      (List.mem_singleton_self _)))
    rw [base10 hA hsh.rs hsh.al st.data, show (off c.ctx 96 + BitVec.ofNat 64 0) = off c.ctx 96 from
      BitVec.add_zero _] at h
    show UsizeAt _ _ c.kind.nCommittedColumns
    rw [hn]; exact h
  -- the kit's head
  · refine ⟨by rw [← hBi]; exact hA.pc, ?_, ?_, ?_, hlt, hI, hdf, ?_, .inr (.inr (.inr hitR)),
      .inr fun env' hz => ?_, fun _ h ↦ by rw [hK.nt] at h; cases h⟩
    · show st.data.regs.get64 .rsp = fb O c - 8#64 + BitVec.ofNat 64 (8 + 8)
      rw [fb_off, hreg .rsp _ hrsp]
      show (B.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
      rw [b_base0 hsh.rs hA]
      rfl
    · rw [hK.itS]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rax) (Kraken.label! inTaskDtpoffLabel).toBitVec = c.tb + _
      rw [ProverX64V3Clmul.Trace.add_apply, hreg .rax _ hrax]
      show g 63 + _ = _
      rw [h63]
      rfl
    · rw [hK.nS]
      show st.data.regs.get64 .r15 = _
      rw [hreg .r15 _ hr15]
      exact h64
    · intro r hr
      rw [hK.headRegs, List.mem_singleton] at hr
      subst hr
      show st.data.regs.get64 .r12 = fb O c - 8#64 + BitVec.ofNat 64 (4288 + 8)
      rw [fb_off, hreg .r12 _ hr12]
      show (B.envAt k g st.data).base 0 + BitVec.ofInt 64 4288 = _
      rw [b_base0 hsh.rs hA]
      rfl
    · have h14 : env'.regs .r14 = BitVec.ofNat 64 c.a.height := by
        rw [hz (.r14, .reg .r14) (by rw [hK.zR]; exact List.mem_singleton_self _)]
        show st.data.regs.get64 .r14 = _
        rw [hreg .r14 _ hr14]
        exact h60
      rw [hK.cI]
      show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env'.regs .r14) (env'.regs .r14)) (BitVec.ofNat 64 0) = _
      rw [h14, and_self64, ProverX64V3Clmul.Trace.eq_apply hh (by decide)]
      simp only [runRows]
      exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩

end

section
variable [Host] {k : Nat} {c : Call} (he : Entry c) (hk : c.kind = .deref)
include he hk

/-- **`FillHead` and the kit's head at `cT`**, from `cT`'s words and `TP`. -/
theorem fillHead (hS : O.fsz ≤ c.S) (hO : FrameNums O c) {Sr : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 O.fsz (Out O c) (fun _ _ => False) cT (TP c Sr) g st) :
    ∃ y, FillHead O derefK c y st.data ∧ y.data = derefK.e (kctx O c 0) ∧
      (c.a.height + runRows - 1) / runRows < 2 ^ 64 ∧
      ∀ w0 σc, HeadInv derefK (kctx O c w0) σc c.sc.lines st.data →
        AtHeadK derefK k (kctx O c w0) σc c.sc.lines ((c.a.height + runRows - 1) / runRows) st := by
  obtain ⟨hT, hW, ⟨h61, ta, hta, h62⟩, hpad, h64⟩ := hA.p
  exact headCols he hS hO rfl (.inl hk) derefK_like
    ⟨rfl, rfl, rfl, fun q hq => by simp only [cT, List.mem_cons, List.not_mem_nil, or_false] at hq; exact hq⟩ rfl rfl
    rfl rfl rfl rfl rfl hA hT hW h61 hta h62 hpad h64

/-- **`DEREF`'s dispatch**, lane B's kit at its site (`fillDisp_of derefD derefI`, the head's facts `fillHead`),
under `drain`'s contract on a fill's job (`Sj` bytes of stack), the trampolines' and the futex wake's (`Sw`). -/
theorem derefDisp (hp : Placed code k) {Sr Sj Sw : Nat}
    (hSj : Sj + drainFrame + 8 ≤ c.S - O.fsz) (hSw : Sw + 8 ≤ c.S - O.fsz) (htb : c.sc.tbs 0 = c.tb)
    (hdrain : FillDrainSpec c.rt Sj c.sc.off c.cell) (hjob : FillJobSpec c.rt Sj c.sc.off c.cell)
    (hwake : FutexWakeSpec Sw) : FillDisp k O cT cD c (TP c Sr) := by
  have hS : O.fsz ≤ c.S := by have : O.fsz = 8176 := rfl; omega
  have hO : FrameNums O c := ⟨by decide, by decide, by omega⟩
  exact fillDisp_of derefD derefI hp he hO rfl (by decide) htb
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (by rw [hk]; rfl)
    (v := derefVtable) (by rw [hk]; simp [tableKinds, tableVtables, ProverAsm.Model.Witness.Tables.tables])
    (by decide)
    ⟨rfl, rfl, rfl, fun q hq => by simp only [cT, List.mem_cons, List.not_mem_nil, or_false] at hq; exact hq⟩
    (by decide) (fun w hw => memW (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hw))))
    (res := 63) (fun _ _ h => h.1) hSj hSw hdrain hjob hwake fun _ _ hA => fillHead he hk hS hO hA

end

/-- **`DerefTable::fill`'s contract** (`TableFillSpec`'s clause for `DEREF`), under `memcpy`'s and `__tls_get_addr`'s
contracts with `Sr` bytes of stack, `drain`'s on a fill's job and the trampolines' with `Sj`, and the futex wake's
with `Sw`. -/
theorem deref_spec [Host] {k : Nat} (hp : Placed code k) {rt : Runtime} {S Sr Sj Sw : Nat} (hSr : Sr + O.fsz ≤ S)
    (hSj : Sj + drainFrame + 8 ≤ S - O.fsz) (hSw : Sw + 8 ≤ S - O.fsz) {cell tb : BitVec 64} {off : Nat}
    (hmc : MemcpySpec Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr")
    (hdrain : FillDrainSpec rt Sj off cell) (hjob : FillJobSpec rt Sj off cell) (hwake : FutexWakeSpec Sw)
    (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (a : FillArgs) (htb : sc.tbs 0 = tb)
    (hoff : sc.off = off) :
    SpecOrStop (Kraken.label! derefVtable.fill) (TableFillPre rt S σ T pool wp cell tb sc .deref a)
      (TableFillPost rt S σ T pool wp cell tb sc .deref a) := by
  intro m hpre
  have hl : Kraken.label! derefVtable.fill = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  let c : Call := ⟨rt, S, σ, T, pool, wp, cell, tb, sc, .deref, a, m⟩
  have he : Entry c := Entry.of_pre hpre
  subst hoff
  exact run he rfl (show O.fsz ≤ S by omega) hp hSr hmc htls hplt
    (derefDisp he rfl hp hSj hSw htb hdrain hjob hwake)

end

end ProverAsm.Layout.TableFill.Deref
