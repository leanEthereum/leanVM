module

public import NativeRustcVmX64.Bus.VerifyBusBalance.Calls
public import NativeRustcVm.Bus.SideFits
public import NativeVm.Math.Layout
public import Bridge.NativeRustcVmX64.Code.Vm.AccumulateSide.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Fingerprints.Names

/-! # The three `accumulate_side` calls from `verify_bus_balance`

The caller's bus holds both writable regions: the forms at its start and an independent
scratch form at `busScratchOff`. All other arguments are read-only.
-/

namespace NativeRustcVmX64.Bus.VerifyBusBalance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyBusBalance
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVmX64.Bus.Gkr
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Bus NativeRustcVm.Layout

public section

/-- **A side's layout has a placement per block.** -/
theorem busLayout_tables_size (fw : Array Nat) (B : Array BusBlockW) :
    (busLayout fw B).tables.size = B.size := by
  have := (NativeVm.Math.Layout.stackOffsets_spec (fw ++ B.map (·.logRows))).2.1
  simp only [busLayout, Array.size_extract, Array.size_zipWith, this, Array.size_append,
    Array.size_map]
  omega

/-- The forms over bytes that stayed the same. -/
theorem FormsAt.of_same {d d' : Mem 64} {a : BitVec 64} {F : Array (Array FormW)}
    (h : FormsAt d a F) (hs : Same d d' a formsBytes) : FormsAt d' a F := by
  have hf : formBufBytes = lit% formBufBytes := rfl
  have hb : formsBytes = lit% busPointOff := busPointOff_eq
  refine ⟨h.size, h.row_size, fun t ht s hs' ↦ ?_⟩
  have h1 := h.row_size t ht
  have h2 := h.size
  exact NativeRustcVm.Tables.FormBufAt.of_same (h.forms t ht s hs')
    (hs.sub (by
      have hn : nTables = 6 := by decide +kernel
      rw [hn] at h2
      rw [hb, hf]
      omega))

/-- A block's bytes: sixteen. -/
theorem length_blocks (bl : List NativeRustcVm.Data.Block) :
    (bl.flatMap NativeRustcVm.Data.Block.bytes).length = 16 * bl.length :=
  NativeRustcVm.length_flatMap_const (fun b ↦ by
    simp [NativeRustcVm.Data.Block.bytes, NativeRustcVm.Data.natBytes,
      NativeRustcVm.length_wordBytes]) bl

theorem formsBytes_le : formsBytes ≤ busBytes := by
  have hf : formsBytes = lit% busPointOff := busPointOff_eq
  rw [hf, busBytes_eq]
  decide

end

public section
variable [Labels] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {pub : Vector UInt64 4} {m0 : MachineData}

/-- The bus's first `n` bytes for a callee. -/
theorem bus_inOk (h : VerifyBusBalancePre a s0 L pub m0) {d : MachineData} {c Nc n : Nat}
    (fr : St m0 c d) (hc : c ≤ 7024) (hle : 7072 - c + Nc ≤ NN) (hn : n ≤ busBytes) :
    InOk d (reg m0 .rcx) n Nc :=
  have hb := cal_out h fr hc hle (pre_bus h)
  ⟨⟨fun i hi ↦ hb.1 i (by omega), NativeRustcVm.NoWrap.mono hb.2.1 hn⟩,
    NativeRustcVm.Apart.mono hb.2.2.2.2.1 (Nat.le_refl _) (by omega) (Nat.le_refl _)
      (Nat.le_refl _)⟩

/-- The bus is apart from the frame's locals. -/
theorem bus_loc (h : VerifyBusBalancePre a s0 L pub m0) {n j l : Nat} (hn : n ≤ busBytes)
    (hjl : j + l ≤ 7072) : NativeRustcVm.Apart (reg m0 .rcx) n (loc m0 j) l :=
  NativeRustcVm.Apart.mono (apart_loc (pre_stack h) (pre_bus h).2.2.2.2.1 hjl) (Nat.le_refl _)
    (by omega) (Nat.le_refl _) (Nat.le_refl _)

/-- A local of the frame is apart from the read-only data. -/
theorem loc_ro (h : VerifyBusBalancePre a s0 L pub m0) {j l : Nat} (hjl : j + l ≤ 7072) :
    RodataApart (loc m0 j) l := fun t ↦
  (apart_loc (pre_stack h) ((pre_ro h) t).2.2 hjl).symm

end

@[expose] public section

/-- A read-only region that does not overlap either writable part of the bus. -/
def AccRead (m0 d : MachineData) (p : BitVec 64) (n : Nat) : Prop :=
  InOk d p n accumulateSideStack ∧ Apart p n (reg m0 .rcx) busBytes

/-- Only these parts of the bus and the call's local result can change. -/
def AccWrites (m0 : MachineData) (o : Nat) (q : BitVec 64) : Prop :=
  NativeRustcVm.InRange (loc m0 o) 32 q ∨
    NativeRustcVm.InRange (reg m0 .rcx) formsBytes q ∨
    NativeRustcVm.InRange (off (reg m0 .rcx) busScratchOff) formBufBytes q

/-- The two `fingerprints` calls use the same local slots, with different values in them. -/
structure FpArgs (m0 d : MachineData) : Prop where
  out : reg d .rdi = loc m0 2192
  weights : reg d .rsi = loc m0 3880
  input : reg d .rdx = loc m0 2120
  inputIndex : reg d .rcx = loc m0 2024
  memory : reg d .r8 = loc m0 312
  memoryIndex : reg d .r9 = loc m0 2048
  bytecodeIndex : stackArg d 0 = loc m0 2072
  value : stackArg d 1 = loc m0 128
  pc : stackArg d 2 = loc m0 416
  inputCount : stackArg d 3 = loc m0 440
  memoryCount : stackArg d 4 = loc m0 464
  bytecodeCount : stackArg d 5 = loc m0 488

end

public section
variable [Labels] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {pub : Vector UInt64 4} {m0 : MachineData}

theorem accLocalIn (h : VerifyBusBalancePre a s0 L pub m0) {d : MachineData} (fr : St m0 0 d)
    {j n : Nat} (hj : 8 ≤ j) (hn : j + n ≤ 7024) : AccRead m0 d (loc m0 j) n :=
  ⟨cal_localIn h fr (by decide) le_acc hj (by omega), (bus_loc h (le_refl _) (by omega)).symm⟩

theorem accRodataIn (h : VerifyBusBalancePre a s0 L pub m0) {d : MachineData} (fr : St m0 0 d)
    (it : NativeRustcVm.Data.Item) {n : Nat} (hn : n ≤ it.bytes.length) :
    AccRead m0 d (rodataAddr it) n :=
  have hr := cal_ro h fr (by decide) le_acc it
  ⟨⟨⟨hr.1.mapped.mono hn, hr.2.1.mono hn⟩,
      hr.2.2.mono (Nat.le_refl _) (by omega) (Nat.le_refl _) (Nat.le_refl _)⟩,
    ((pre_busR h) it).symm.mono (Nat.le_refl _) (by omega) (Nat.le_refl _) (Nat.le_refl _)⟩

omit [Labels] in
/-- The machine word in a stack-argument slot is the corresponding local of the frame. -/
theorem stackArg_at {d : MachineData} {c i : Nat} {x : UInt64}
    (hsp : rspOf d = loc m0 c) (hw : NativeRustcVm.WordAt d.dmem (loc m0 (c + (8 + 8 * i))) x) :
    stackArg d i = x.toBitVec := by
  unfold stackArg
  rw [hsp, off_add, NativeRustcVm.wordOf_of_wordAt hw]

private theorem bus_scratch_toNat (h : VerifyBusBalancePre a s0 L pub m0) :
    (off (reg m0 .rcx) busScratchOff).toNat = (reg m0 .rcx).toNat + busScratchOff := by
  apply NativeRustcVm.toNat_add_ofNat
  have hN := (pre_bus h).2.1
  rw [busBytes_eq] at hN
  rw [busScratchOff_eq]
  change (reg m0 .rcx).toNat + lit% busBytes ≤ 2 ^ 64 at hN
  omega

private theorem accRead_ok (h : VerifyBusBalancePre a s0 L pub m0) {d : MachineData} {p : BitVec 64}
    {n : Nat} (hr : AccRead m0 d p n) (hfs : reg d .rsi = reg m0 .rcx)
    (hsc : reg d .rdx = off (reg m0 .rcx) busScratchOff) : AccInputOk d p n := by
  refine ⟨hr.1, ?_, ?_⟩
  · rw [hfs]
    exact NativeRustcVm.Apart.mono_right hr.2 (Nat.le_refl _) (Nat.add_le_add_left formsBytes_le _)
  · rw [hsc]
    exact NativeRustcVm.Apart.mono_right hr.2 (by rw [bus_scratch_toNat h]; omega)
      (by rw [bus_scratch_toNat h, busBytes, Nat.add_assoc])

end

public section
variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {pub : Vector UInt64 4} {m0 : MachineData}

/-- Invoke either fingerprint call with its actual local pointers. -/
theorem fpCall (h : VerifyBusBalancePre a s0 L pub m0)
    (hfp : Spec (Labels.label NativeRustcVmX64.Vm.Fingerprints.entryLabel) FingerprintsPre FingerprintsPost)
    {st : MachineState} {next : Int64} {R : MachineState → Prop} (fr : St m0 32 st.data)
    (hpc : st.pc = Labels.label NativeRustcVmX64.Vm.Fingerprints.entryLabel ∧ retOf st.data = next)
    (ha : FpArgs m0 st.data)
    (cont : ∀ m2, St m0 40 m2 → FingerprintsPost st.data m2 →
      NativeRustcVm.SameOutside st.data.dmem m2.dmem (fun q ↦
        NativeRustcVm.InRange (stackBelow st.data fingerprintsStack) fingerprintsStack q ∨
        NativeRustcVm.InRange (loc m0 2192) 96 q) →
      Kept st.data.dmem m2.dmem →
      (∀ r, calleeSaved r = true → m2.regs.get64 r = st.data.regs.get64 r) →
      Eventually (step1 Host.exe) R ⟨m2, next⟩) :
    Eventually (step1 Host.exe) R st := by
  have hS := pre_stack h
  have hle : 7072 - 32 + fingerprintsStack ≤ NN := le_fp
  have io {j n : Nat} (h1 : 40 ≤ j) (h2 : j + n ≤ 7072) : InOk st.data (loc m0 j) n fingerprintsStack :=
    cal_localIn h fr (by decide) hle h1 h2
  have eio (j : Nat) (h1 : 40 ≤ j) (h2 : j + 24 ≤ 7072) : EWArgOk st.data (loc m0 j) fingerprintsStack :=
    let hj := io h1 h2
    ⟨hj.1.1, hj.1.2, hj.2⟩
  have hsp8 : rspOf st.data + 8#64 = loc m0 40 := by rw [fr.frame.sp]; exact off_add _ _ _
  have hargs : ArgsOk st.data 6 := by
    refine ⟨?_, ?_⟩
    · rw [hsp8]
      exact (io (j := 40) (n := 48) (by decide) (by decide)).1.1
    · rw [fr.frame.sp, loc_toNat hS (by decide)]
      have := rsp_ge hS
      have := rsp_top hS
      have := N_ge
      omega
  have hread : ∀ i < 6, EWArgOk st.data (stackArg st.data i) fingerprintsStack := by
    intro i hi
    obtain rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    · rw [ha.bytecodeIndex]; exact eio 2072 (by decide) (by decide)
    · rw [ha.value]; exact eio 128 (by decide) (by decide)
    · rw [ha.pc]; exact eio 416 (by decide) (by decide)
    · rw [ha.inputCount]; exact eio 440 (by decide) (by decide)
    · rw [ha.memoryCount]; exact eio 464 (by decide) (by decide)
    · rw [ha.bytecodeCount]; exact eio 488 (by decide) (by decide)
  have hap : ∀ i < 6, Apart (loc m0 2192) 96 (stackArg st.data i) 24 := by
    intro i hi
    obtain rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    · rw [ha.bytecodeIndex]; exact loc_apart hS (by decide) (by decide) (by decide)
    · rw [ha.value]; exact loc_apart hS (by decide) (by decide) (by decide)
    · rw [ha.pc]; exact loc_apart hS (by decide) (by decide) (by decide)
    · rw [ha.inputCount]; exact loc_apart hS (by decide) (by decide) (by decide)
    · rw [ha.memoryCount]; exact loc_apart hS (by decide) (by decide) (by decide)
    · rw [ha.bytecodeCount]; exact loc_apart hS (by decide) (by decide) (by decide)
  refine callF h (c := 32) (Nc := fingerprintsStack) (lo := 2192) (len := 96)
    (X := NativeRustcVm.InRange (loc m0 2192) 96) (by decide) hle (by decide)
    (fun _ hq ↦ .inr hq) hfp fr hpc ?_ ?_ ?_
  · unfold FingerprintsPre
    rw [ha.out, ha.weights, ha.input, ha.inputIndex, ha.memory, ha.memoryIndex, hsp8]
    exact ⟨cal_stack h fr (by decide) hle, hargs,
      io (by decide) (by decide), io (by decide) (by decide), eio 2024 (by decide) (by decide),
      io (by decide) (by decide), eio 2048 (by decide) (by decide), hread, io (by decide) (by decide),
      loc_apart hS (by decide) (by decide) (by decide), loc_apart hS (by decide) (by decide) (by decide),
      loc_apart hS (by decide) (by decide) (by decide), loc_apart hS (by decide) (by decide) (by decide),
      loc_apart hS (by decide) (by decide) (by decide), loc_apart hS (by decide) (by decide) (by decide), hap⟩
  · intro d hd
    refine ⟨NativeRustcVm.SameOutside.mono hd.2.1 (fun _ hq ↦ ?_), hd.2.2⟩
    exact hq.elim (fun hq ↦ .inr (ha.out ▸ hq)) .inl
  · intro d fr' hpost hw hsv
    exact cont d fr' hpost hw hpost.2.2.2 hsv

/-- `accumulate_side` uses the caller's disjoint forms and scratch, and returns a cubic total. -/
theorem accCall (h : VerifyBusBalancePre a s0 L pub m0)
    (hacc : ∀ L rows bl F SL, Spec (Labels.label NativeRustcVmX64.Vm.AccumulateSide.entryLabel)
      (AccumulateSidePre L rows bl F SL) (AccumulateSidePost L rows bl F SL))
    {st : MachineState} {next : Int64} {R : MachineState → Prop} (fr : St m0 0 st.data)
    (hpc : st.pc = Labels.label NativeRustcVmX64.Vm.AccumulateSide.entryLabel ∧ retOf st.data = next)
    {side : Nat} (hside : side < 3) {it : NativeRustcVm.Data.Item}
    (hit : it.bytes = (sideBlocks side).flatMap NativeRustcVm.Data.Block.bytes)
    {o ol : Nat} (ho8 : 88 ≤ o) (ho : o + 32 ≤ 7024) (hol8 : 88 ≤ ol) (hol : ol + lit% busLayoutBytes ≤ 7024)
    {SL : BusLayoutW} (hSL : BusLayoutWAt st.data.dmem (loc m0 ol) SL)
    (hSLs : SL.tables.size = (sideBlocks side).length)
    {F : Array (Array FormW)} (hF : FormsAt st.data.dmem (reg m0 .rcx) F)
    (hfits : FitsUpTo F side)
    (x0 : reg st.data .rdi = loc m0 o) (x1 : reg st.data .rsi = reg m0 .rcx)
    (x2 : reg st.data .rdx = off (reg m0 .rcx) busScratchOff)
    (x3 : (reg st.data .rcx).toNat = side) (x4 : reg st.data .r8 = rodataAddr it)
    (x5 : (reg st.data .r9).toNat = (sideBlocks side).length)
    (a0 : stackArg st.data 0 = reg m0 .rsi) (a1 : stackArg st.data 1 = loc m0 ol)
    (hfp : 0 < (stackArg st.data 3).toNat →
      AccRead m0 st.data (stackArg st.data 2) (24 * (stackArg st.data 3).toNat))
    (hw : AccRead m0 st.data (stackArg st.data 4) (24 * (stackArg st.data 5).toNat))
    (hb : AccRead m0 st.data (stackArg st.data 6) 24)
    (hp : AccRead m0 st.data (stackArg st.data 7) (24 * (stackArg st.data 8).toNat))
    (a8 : (stackArg st.data 8).toNat < 64)
    (ht : AccRead m0 st.data (stackArg st.data 9) 24)
    {fps w pt : Array EW} {beta tree : EW}
    (hfps : (NativeRustcVm.ewsOf st.data.dmem (stackArg st.data 2)
      (stackArg st.data 3).toNat).toArray = fps)
    (hwv : slice st.data (stackArg st.data 4) (stackArg st.data 5) = w)
    (hbeta : NativeRustcVm.ewOf st.data.dmem (stackArg st.data 6) = beta)
    (hptv : slice st.data (stackArg st.data 7) (stackArg st.data 8) = pt)
    (htree : NativeRustcVm.ewOf st.data.dmem (stackArg st.data 9) = tree)
    (cont : ∀ m2, St m0 8 m2 →
      OptEWAt m2.dmem (loc m0 o) (some (accumulateSide F side (sideOf L side) SL fps w beta pt tree).2) →
      FormsAt m2.dmem (reg m0 .rcx) (accumulateSide F side (sideOf L side) SL fps w beta pt tree).1 →
      FitsUpTo (accumulateSide F side (sideOf L side) SL fps w beta pt tree).1 (side + 1) →
      NativeRustcVm.SameOutside st.data.dmem m2.dmem (fun q ↦
        NativeRustcVm.InRange (stackBelow st.data accumulateSideStack) accumulateSideStack q ∨ AccWrites m0 o q) →
      Kept st.data.dmem m2.dmem →
      (∀ r, calleeSaved r = true → m2.regs.get64 r = st.data.regs.get64 r) →
      Eventually (step1 Host.exe) R ⟨m2, next⟩) :
    Eventually (step1 Host.exe) R st := by
  have hS := pre_stack h
  have hen : 7072 - 0 + accumulateSideStack ≤ NN := le_acc
  have hbus := pre_bus h
  have hbn := hbus.2.1
  have hbn' := bus_scratch_toNat h
  have hsb : busScratchOff + formBufBytes ≤ busBytes := le_rfl
  have hbusIO := bus_inOk h fr (by decide) hen (le_refl busBytes)
  have hscIO : InOk st.data (off (reg m0 .rcx) busScratchOff) formBufBytes accumulateSideStack :=
    ⟨⟨NativeRustcVm.Mapped.sub hbusIO.1.1 hsb, NativeRustcVm.NoWrap.sub hbn hsb⟩,
      (NativeRustcVm.Apart.mono_right (NativeRustcVm.Apart.symm hbusIO.2)
        (by rw [hbn']; omega) (by rw [hbn', Nat.add_assoc]; exact Nat.add_le_add_left hsb _)).symm⟩
  have hscRO : RodataApart (off (reg m0 .rcx) busScratchOff) formBufBytes := fun i ↦
    (((pre_busR h) i).symm.mono_right (by rw [hbn']; omega)
      (by rw [hbn', Nat.add_assoc]; exact Nat.add_le_add_left hsb _)).symm
  have hfsRO : RodataApart (reg m0 .rcx) formsBytes := fun i ↦
    (((pre_busR h) i).symm.mono_right (le_refl _)
      (Nat.add_le_add_left formsBytes_le _)).symm
  have hargs : ArgsOk st.data 10 := by
    have hsp : rspOf st.data = loc m0 0 := fr.frame.sp
    have hsp8 : rspOf st.data + 8#64 = loc m0 8 := by rw [hsp]; exact off_add _ _ _
    refine ⟨?_, ?_⟩
    · rw [hsp8]
      exact (accLocalIn h fr (j := 8) (n := 80) (by decide) (by decide)).1.1.1
    · rw [hsp, loc_toNat hS (by decide)]
      have := rsp_ge hS
      have := rsp_top hS
      have := N_ge
      omega
  have hargs8 : rspOf st.data + 8#64 = loc m0 8 := by rw [fr.frame.sp]; exact off_add _ _ _
  obtain ⟨rows, hrs, -, hrw, hbb⟩ := (pre_lay h).rows
  have hrw' : NativeRustcVm.WordsAt st.data.dmem (off (reg m0 .rsi) 80)
      (rows.toList.map Nat.toUInt64) :=
    NativeRustcVm.Tables.WordsAt.of_same hrw ((lay_same h fr).sub (o := 80) (k := 48) (by decide))
      (by simp only [List.length_map, Array.length_toList, hrs]; decide +kernel)
  have hreadL : AccRead m0 st.data (reg m0 .rsi) layoutBytes :=
    ⟨cal_in h fr (by decide) hen (pre_layOk h), (pre_busL h).symm⟩
  have hbl : 1 ≤ (sideBlocks side).length ∧ ∀ x ∈ sideBlocks side,
      x.owner < nTables ∧ x.tuple < NativeRustcVm.Data.tuples.length := by
    obtain rfl | rfl | rfl : side = 0 ∨ side = 1 ∨ side = 2 := by omega
    all_goals exact ⟨by decide +kernel, by decide +kernel⟩
  have hreadB : AccRead m0 st.data (rodataAddr it) (16 * (sideBlocks side).length) :=
    accRodataIn h fr it (by rw [hit, length_blocks])
  have hrb := (cal_ro h fr (by decide) hen it).1
  rw [hit] at hrb
  have hf := fits_accumulateSide hside hfits L.tableLogHeights rows SL hSLs.ge
    (NativeRustcVm.ewsOf st.data.dmem (stackArg st.data 2) (stackArg st.data 3).toNat).toArray
    (slice st.data (stackArg st.data 4) (stackArg st.data 5))
    (NativeRustcVm.ewOf st.data.dmem (stackArg st.data 6))
    (slice st.data (stackArg st.data 7) (stackArg st.data 8))
    (NativeRustcVm.ewOf st.data.dmem (stackArg st.data 9))
  have hP : AccumulateSidePre L rows (sideBlocks side) F SL st.data := by
    simp only [AccumulateSidePre, accArgs]
    rw [x0, x3, x4, x5, a0, a1]
    refine ⟨cal_stack h fr (by decide) hen, cal_ro h fr (by decide) hen, hargs,
      hside, by rwa [x1], by rw [x1]; exact bus_inOk h fr (by decide) hen formsBytes_le,
      by rwa [x1], by rw [x2]; exact hscIO, by rw [x2]; exact hscRO, ?_,
      hbl.1, rfl, hbl.2, hrb, accRead_ok h hreadB x1 x2, lay_at h fr, hrs, hrw',
      accRead_ok h hreadL x1 x2, hSL, hSLs,
      accRead_ok h (accLocalIn h fr (by omega) (by rw [busLayoutBytes_eq]; omega)) x1 x2,
      fun hn ↦ accRead_ok h (hfp hn) x1 x2, accRead_ok h hw x1 x2, accRead_ok h hb x1 x2,
      a8, accRead_ok h hp x1 x2, accRead_ok h ht x1 x2, hf.1,
      accLocalIn h fr (by omega) ho |>.1, loc_ro h (by omega), ?_, ?_, ?_, ?_⟩
    · rw [x1, x2]
      have : formsBytes ≤ busScratchOff := by
        have hf : formsBytes = lit% busPointOff := busPointOff_eq
        rw [hf, busScratchOff_eq]
        decide
      exact .inl (by rw [hbn']; omega)
    · rw [x1]; exact (bus_loc h formsBytes_le (by omega)).symm
    · rw [x2]
      exact NativeRustcVm.Apart.mono_right (accLocalIn h fr (by omega) ho).2
        (by rw [hbn']; omega) (by rw [hbn', Nat.add_assoc]; exact Nat.add_le_add_left hsb _)
    · rw [hargs8, x1]; exact bus_loc h formsBytes_le (j := 8) (l := 80) (by decide)
    · rw [hargs8, x2]
      exact (NativeRustcVm.Apart.mono_right (accLocalIn h fr (j := 8) (n := 80) (by decide) (by decide)).2
        (by rw [hbn']; omega) (by rw [hbn', Nat.add_assoc]; exact Nat.add_le_add_left hsb _)).symm
  refine callF h (c := 0) (Nc := accumulateSideStack) (lo := o) (len := 32)
    (X := AccWrites m0 o) (by decide) hen ho ?_
    (hacc L rows (sideBlocks side) F SL) fr hpc hP ?_ ?_
  · intro q hq
    rcases hq with hq | hq | hq
    · exact .inr hq
    · exact .inl (.inr (.inl (inRange_mono hq formsBytes_le)))
    · exact .inl (.inr (.inl (inRange_of_off hbn hsb hq)))
  · intro d hd
    refine ⟨NativeRustcVm.SameOutside.mono hd.2.2.1 (fun q hq ↦ ?_), hd.2.2.2⟩
    rcases hq with hq | hq | hq | hq
    · exact .inr (.inl (x0 ▸ hq))
    · exact .inr (.inr (.inl (x1 ▸ hq)))
    · exact .inr (.inr (.inr (x2 ▸ hq)))
    · exact .inl hq
  · intro m2 fr2 hpost hs2 hcs2
    obtain ⟨h1, h2, -, hsv⟩ := hpost
    have e := sideOf_eq hbb side
    rw [x0, x3, e, hfps, hwv, hbeta, hptv, htree] at h1
    rw [x1, x3, e, hfps, hwv, hbeta, hptv, htree] at h2
    have hf' := hf.2
    rw [e, hfps, hwv, hbeta, hptv, htree] at hf'
    exact cont m2 fr2 h1 h2 hf' hs2 hsv.2 hcs2

end

end NativeRustcVmX64.Bus.VerifyBusBalance
