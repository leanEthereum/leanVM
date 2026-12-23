module

public import NativeRustcVmX64.Field.EWSquare.Exec
public import NativeRustcVmX64.Field.PtrFrame
public import NativeRustcVmX64.Field.LinSound
public import NativeRustcVm.Field.Square
public import NativeRustcVmX64.Spec.Field
public import Bridge.NativeRustcVmX64.Code.Vm.EWSquare.Names
public import Bridge.NativeRustcVmX64.Code.Vm.FieldKsquare.Names
public meta import NativeRustcVmX64.Field.Call
public meta import NativeRustcVmX64.Spec.Field

/-!
# `EW::square` on x86-64

The three limbs are read through RSI and squared by three calls to `ksquare`. The
epilogue writes the cubic square through the result pointer received in RDI.
-/

namespace NativeRustcVmX64.Field.EWSquare

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Field NativeRustcVmX64.Vm.EWSquare
open NativeVm.Model (EW ksquare)
open NativeRustcVm (EWAt ewOf ewAt_iff ewAt_of_mapped)

@[expose] public section

/-- The pushed registers' slots. -/
def slots : List (Reg64 × Nat) := [(.r15, 40), (.r14, 32), (.r12, 24), (.rbx, 16)]

/-- The callee-saved registers it uses. -/
def used : List Reg64 := slots.map Prod.fst

end

public section

/-- `a >> 63`: the sign bit. -/
theorem shr63 (a : BitVec 64) : a >>> 63 = if a.msb then 1#64 else 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.msb_eq_decide,
    show 64 - 1 = 63 from rfl]
  have := a.isLt
  by_cases h : 2 ^ 63 ≤ a.toNat
  · rw [decide_eq_true h]
    show a.toNat / 2 ^ 63 = 1
    omega
  · rw [decide_eq_false h]
    show a.toNat / 2 ^ 63 = 0
    omega

/-- An arithmetic shift right by `63`: the sign bit everywhere. -/
theorem sar63_apply (a : BitVec 64) :
    BinOp.apply .sar .W64 a (BitVec.ofNat 64 63) = if a.msb then BitVec.allOnes 64 else 0 := by
  have hc : shiftCount .W64 (BitVec.ofNat 64 63) = 63 := by native_decide
  simp only [BinOp.apply, low_W64, ext_W64, hc]
  by_cases h : a.msb
  · rw [BitVec.sshiftRight_eq_of_msb_true h, h, shr63, BitVec.msb_not, h]
    rfl
  · rw [Bool.not_eq_true] at h
    rw [BitVec.sshiftRight_eq_of_msb_false h, h, shr63, h]
    rfl

/-- **`times_x` as rustc computes it**: `a + a`, then `xor` the sign's mask of `0x1B`. -/
theorem timesX_apply (a : BitVec 64) :
    BinOp.apply .xor .W64 (BinOp.apply .add .W64 a a)
      (BinOp.apply .and .W32 (BinOp.apply .sar .W64 a (BitVec.ofNat 64 63)) (BitVec.ofNat 64 27)) =
      NativeRustcVm.Field.timesX a := by
  rw [Lin.xor_apply, Lin.add_apply, Lin.add_self, sar63_apply, NativeRustcVm.Field.timesX, shr63]
  cases a.msb <;> rfl

variable [Host] {k : Nat}

private theorem hb (hp : Placed code k) {ds : List Directive} {j : Nat} (h : ds.IsInfixAt code j)
    (hne : ds ≠ []) : ds.IsInfixAt Host.prog (k + j) := h.trans hp.1 hne

omit [Host] in
private theorem hlimbs {m0 m : MachineData} (g : Geo m0 48 ewSquareStack)
    (hm : Fr m0 m 48 ewSquareStack 8 used m) {p : BitVec 64}
    (ha : EWArgOk m0 p ewSquareStack) {ret : BitVec 64} :
    let E := ptrEnv m0 m 48 [(p, 24)] [] ret
    let x := ewOf m0.dmem p
    E.load 1 8 8 = x.c1.toBitVec ∧ E.load 1 16 8 = x.c2.toBitVec := by
  have hw := ewAt_of_mapped (d := m.dmem) (a := p) (fun i hi ↦ hm.kept _ (ha.1 i hi))
  rw [arg_ewOf g ha hm.same] at hw
  exact (loadEW (E := ptrEnv m0 m 48 [(p, 24)] [] ret) (r := 1) hw).2

/-- **`EW::square` writes the model's square through its result pointer.** -/
theorem ewSquare_spec (hp : Placed code k)
    (hksq : Spec (Labels.label NativeRustcVmX64.Vm.FieldKsquare.entryLabel) KsquarePre KsquarePost) :
    Spec (Labels.label NativeRustcVmX64.Vm.EWSquare.entryLabel) EWSquarePre EWSquarePost := by
  intro m0 ⟨hS, ho, ha⟩
  let a := reg m0 .rsi
  let p := reg m0 .rdi
  let x := ewOf m0.dmem a
  have g : Geo m0 48 ewSquareStack := ⟨hS, by native_decide, by decide⟩
  rw [show Labels.label NativeRustcVmX64.Vm.EWSquare.entryLabel =
    Host.addrOf (k + b0Offset) from hp.label entry_at]
  let E0 := ptrEnv m0 m0 48 [(a, 24)] [] (Host.addrOf (k + b0Offset + b0.length)).toBitVec
  have wf0 : E0.WF := ptr_wf_one g (fun _ h ↦ h) ha
  have hs0 : rspOf m0 = stackBelow m0 48 + BitVec.ofInt 64 48 := by
    simpa using (frame_rsp (m0 := m0) 48 0).symm
  have hM0 : Match E0 entryS m0 := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hs0, by change a = a + 0#64; rw [BitVec.add_zero], trivial⟩ trivial trivial trivial
  refine exec_then (hb hp b0_in_code (List.cons_ne_nil _ _)) run_b0 wf0 (fun _ _ ↦ rfl)
    hM0 fun c0 hc0 hpc0 ↦ ?_
  have hf0 : Live m0 c0.data 48 ewSquareStack 0 used slots :=
    Live.start g hc0 wf0.toWFRo rfl (by native_decide) (by native_decide) (by native_decide)
  have h0di : reg c0.data .rdi = x.c0.toBitVec :=
    (hc0.regs .rdi _ rfl).trans (loadEW (E := E0) (r := 1) (ewAt_of_mapped ha.1)).1
  have h0bx : reg c0.data .rbx = a :=
    (hc0.regs .rbx _ (show _ = some (.ptr 1 0) by rfl)).trans (show a + 0#64 = a by rw [BitVec.add_zero])
  have h0out : reg c0.data .r14 = p := hc0.regs .r14 _ rfl
  refine hf0.invoke g hpc0 (C := ksquareStack) (by native_decide) hksq (fun _ _ h ↦ h.2)
    fun m1 pc1 q1 f1 ↦ ?_
  have h1sq : reg m1.data .rax = (ksquare x.c0).toBitVec := by
    rw [q1.1, h0di, UInt64.ofBitVec_toBitVec]
  have h1bx := (q1.2.2.1 .rbx rfl).trans h0bx
  have h1out := (q1.2.2.1 .r14 rfl).trans h0out
  rw [Nat.add_assoc, b0_next] at pc1
  let E1 := ptrEnv m0 m1.data 48 [(a, 24)] [] (Host.addrOf (k + b1Offset + b1.length)).toBitVec
  have wf1 : E1.WF := ptr_wf_one g f1.1.kept ha
  have hM1 : Match E1 limbS m1.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨f1.1.sp, by change reg m1.data .rbx = a + 0#64; rwa [BitVec.add_zero], trivial⟩ trivial trivial trivial
  refine exec_at (hb hp b1_in_code (List.cons_ne_nil _ _)) run_b1 wf1 (fun _ _ ↦ rfl)
    pc1 hM1 fun c1 hc1 hpc1 ↦ ?_
  have hf1 : Live m0 c1.data 48 ewSquareStack 0 used slots :=
    f1.frameBlock g hc1 wf1.toWFRo (L := 8) rfl (by native_decide) (by native_decide) (by native_decide) (by native_decide)
  have h1di : reg c1.data .rdi = x.c1.toBitVec := (hc1.regs .rdi _ rfl).trans (hlimbs g f1.1 ha).1
  refine hf1.invoke g hpc1 (C := ksquareStack) (by native_decide) hksq (fun _ _ h ↦ h.2)
    fun m2 pc2 q2 f2 ↦ ?_
  have h2sq : reg m2.data .rax = (ksquare x.c1).toBitVec := by
    rw [q2.1, h1di, UInt64.ofBitVec_toBitVec]
  have h2sq0 := (q2.2.2.1 .r15 rfl).trans ((hc1.regs .r15 _ rfl).trans h1sq)
  have h2bx : reg m2.data .rbx = a :=
    (q2.2.2.1 .rbx rfl).trans ((hc1.regs .rbx _ (show _ = some (.ptr 1 0) by rfl)).trans
      (show a + 0#64 = a by rw [BitVec.add_zero]))
  have h2out := (q2.2.2.1 .r14 rfl).trans ((hc1.regs .r14 _ rfl).trans h1out)
  rw [Nat.add_assoc, b1_next] at pc2
  let E2 := ptrEnv m0 m2.data 48 [(a, 24)] [] (Host.addrOf (k + b2Offset + b2.length)).toBitVec
  have wf2 : E2.WF := ptr_wf_one g f2.1.kept ha
  have hM2 : Match E2 limbS m2.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨f2.1.sp, by change reg m2.data .rbx = a + 0#64; rwa [BitVec.add_zero], trivial⟩ trivial trivial trivial
  refine exec_at (hb hp b2_in_code (List.cons_ne_nil _ _)) run_b2 wf2 (fun _ _ ↦ rfl)
    pc2 hM2 fun c2 hc2 hpc2 ↦ ?_
  have hf2 : Live m0 c2.data 48 ewSquareStack 0 used slots :=
    f2.frameBlock g hc2 wf2.toWFRo (L := 8) rfl (by native_decide) (by native_decide) (by native_decide) (by native_decide)
  have h2di : reg c2.data .rdi = x.c2.toBitVec := (hc2.regs .rdi _ rfl).trans (hlimbs g f2.1 ha).2
  refine hf2.invoke g hpc2 (C := ksquareStack) (by native_decide) hksq (fun _ _ h ↦ h.2)
    fun m3 pc3 q3 f3 ↦ ?_
  have h3sq : reg m3.data .rax = (ksquare x.c2).toBitVec := by
    rw [q3.1, h2di, UInt64.ofBitVec_toBitVec]
  have h3sq0 := (q3.2.2.1 .r15 rfl).trans ((hc2.regs .r15 _ rfl).trans h2sq0)
  have h3sq1 := (q3.2.2.1 .r12 rfl).trans ((hc2.regs .r12 _ rfl).trans h2sq)
  have h3out := (q3.2.2.1 .r14 rfl).trans ((hc2.regs .r14 _ rfl).trans h2out)
  rw [Nat.add_assoc, b2_next] at pc3
  let E3 := ptrEnv m0 m3.data 48 [(p, 24)] [] (Host.addrOf (k + b3Offset + b3.length)).toBitVec
  have wf3 : E3.WF := ptr_wf_one g f3.1.kept ho
  have hM3 : Match E3 returnS m3.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨f3.1.sp, by change reg m3.data .r14 = p + 0#64; rwa [BitVec.add_zero], trivial⟩ trivial trivial trivial
  refine exec_at (hb hp b3_in_code (List.cons_ne_nil _ _)) run_b3 wf3 nofun pc3 hM3
    fun st hm hpc ↦ ?_
  obtain ⟨hret, hsp, hsame, hsv⟩ := f3.finish g ho hm hpc rfl (by native_decide) (by native_decide)
  refine .done _ ⟨hret, hsp, ewAt_iff.mpr ⟨?_, ?_, ?_⟩, hsame, hsv⟩
  · have hw := storeWord (r := 1) (o := 0) (v := .reg .r15) hm rfl (by native_decide) (by native_decide) h3sq0
    change NativeRustcVm.WordAt st.data.dmem (p + 0#64) (ksquare x.c0) at hw
    rw [BitVec.add_zero] at hw
    exact hw
  · exact storeWord (r := 1) (o := 8) (v := .reg .rax) hm rfl (by native_decide) (by native_decide) h3sq
  · refine storeWord (r := 1) (o := 16) (v := .bin .xor .W64 (.reg .r12) (.reg .rax))
      hm rfl (by native_decide) (by native_decide) ?_
    change BinOp.apply .xor .W64 (reg m3.data .r12) (reg m3.data .rax) = _
    rw [Lin.xor_apply]
    change m3.data.regs.get64 .r12 ^^^ reg m3.data .rax = _
    rw [h3sq1, h3sq]
    exact (UInt64.toBitVec_xor _ _).symm

end

end NativeRustcVmX64.Field.EWSquare
