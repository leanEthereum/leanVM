module

public import Bridge.VmAsm.Statement.BinaryArm
public import NativeRustcVmArm.Spec.Top
public import NativeRustcVmArm.Rodata.Items
public import NativeRustcVmArm.Basic
public import NativeRustcVmArm.Transcript.Stack
public import NativeVm.Equiv.Verify
public import NativeVm.Entry.Checked
public import NativeVm.Entry.Restrict
public import Elf.Arm.Frame

/-!
# The AArch64 end theorems from `leanvm_verify`'s contract

The caller's premises give `LeanvmVerifyPre`. Model equivalence gives the verdict of `verifyWith`.
Restriction preserves the caller's premises, and `Eventually.frame_restrict` extends a confined
run back to the original memory. The linked-ELF bridge supplies the placement of every function.
-/

namespace VmAsm.Arm

open NativeRustc NativeRustcArm VmAsm.Statement VmAsm.Statement.Arm NativeRustcVm.Data

public section

section Gathered

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

/-! ## The statement's premises and verdict, gathered

`Pre` gathers the premises `VerifyCorrect` and `VerifyConfined` take one by one, `allowedRegions`
the regions `VerifyConfined` keeps. -/

/-- The caller's memory and ABI obligations. X30 points outside the verifier's placed code,
so reaching it means returning to the caller, not stopping inside the verifier. -/
structure Pre [Host] (bytes : List UInt8) (bytecode : List UInt64) (pub : Vector UInt64 4)
    (a : NativeVm.Entry.Areas) (initState : MachineData) : Prop where
  entry : NativeVm.Entry.EntryPre initState.dmem (ctxOf initState) a bytes
    (NativeVm.Model.prepare bytecode) pub
  bytecodeLen : bytecode.length < 2 ^ 64
  stackOk : StackOk initState stackSize
  retOutside : ∀ F ∈ vmFunctions, ∀ k, Placed F.2 k →
    ∀ j < F.2.length, retOf initState ≠ Host.addrOf (k + j)
  tables : ∀ l ∈ NativeRustcVmArm.tableLabels,
    ReadOnlyBuf initState.dmem (Kraken.label! l).toBitVec (tableBytes l) initState
  callerApart : ∀ r ∈ callerRegions (ctxOf initState) a bytes.length
      (NativeVm.Model.prepare bytecode).length, 0 < r.2 →
    Apart r.1 r.2 (stackBottom initState stackSize) stackSize ∧
      ∀ t ∈ tableRegions, Apart r.1 r.2 t.1 t.2

/-- The caller's regions, the stack frame, and the read-only tables. -/
abbrev allowedRegions [Kraken.Labels] (bytes : List UInt8) (bytecode : List UInt64)
    (a : NativeVm.Entry.Areas) (initState : MachineData) : List (BitVec 64 × Nat) :=
  callerRegions (ctxOf initState) a bytes.length (NativeVm.Model.prepare bytecode).length ++
    (stackBottom initState stackSize, stackSize) :: tableRegions

end Gathered

/-- `leanvm_verify`'s contract on every host that places the verifier's functions. -/
@[expose] def LeanvmVerifySpec : Prop :=
  ∀ [Host], AllPlaced → ∀ a bytes words pub,
    Spec (Kraken.label! NativeRustcVmArm.Vm.LeanvmVerify.entryLabel)
      (NativeRustcVmArm.LeanvmVerifyPre a bytes words pub)
      (NativeRustcVmArm.LeanvmVerifyPost a bytes words pub)

/-- The public stack budget covers the verifier's stack. -/
theorem leanvmVerifyStack_le : NativeRustcVmArm.leanvmVerifyStack ≤ stackSize := by decide

theorem workAreaBytes_eq : NativeRustcVm.Top.workAreaBytes = 8 * workWords := by
  simp [NativeRustcVm.Top.workAreaBytes, NativeVm.Entry.workWords_val, workWords]

private theorem tableLabels_eq : NativeRustcVmArm.tableLabels = Item.all.map NativeRustcVmArm.itemLabel := rfl

private theorem mem_all (t : Item) : t ∈ Item.all := by cases t <;> simp [Item.all]

private theorem tableBytes_item (t : Item) : tableBytes (NativeRustcVmArm.itemLabel t) = t.bytes :=
  tableAt_of_dataAt (NativeRustcVmArm.Rodata.data_eq t)

private theorem itemLabel_mem (t : Item) : NativeRustcVmArm.itemLabel t ∈ NativeRustcVmArm.tableLabels := by
  rw [tableLabels_eq]
  exact List.mem_map_of_mem (mem_all t)

private theorem entryRegions_map (ctx : UInt64) (a : NativeVm.Entry.Areas) (L n : Nat) :
    (NativeRustcVm.Top.entryRegions ctx a L n).map (fun r ↦ (r.addr, r.size)) =
      callerRegions ctx a L n := rfl

/-- The placed entry returns the specification's verdict and preserves the caller's state outside
its stack and working area. -/
theorem verify_correct_of (hlv : LeanvmVerifySpec) : VerifyCorrect := by
  intro host hA bytes bytecode pub a s h₁ h₂ h₃ h₄ h₅ h₆
  have hpre : Pre bytes bytecode pub a s := ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
  let n := NativeRustcVmArm.leanvmVerifyStack
  have hn : n ≤ stackSize := leanvmVerifyStack_le
  have hN := hpre.stackOk.2.1
  have hsmall : (stackBottom s n).toNat = s.regs.SP.toNat - n :=
    NativeRustcVmArm.stackBelow_toNat (by omega)
  have hlarge : (stackBottom s stackSize).toNat = s.regs.SP.toNat - stackSize :=
    NativeRustcVmArm.stackBelow_toNat hN
  have hlo : (stackBottom s stackSize).toNat ≤ (stackBottom s n).toNat := by omega
  have hhi : (stackBottom s n).toNat + n ≤ (stackBottom s stackSize).toNat + stackSize := by
    omega
  have hmax := s.regs.SP.toNat_lt
  have hstack : StackOk s n := by
    refine ⟨hpre.stackOk.1, by omega, ?_⟩
    have hb : stackBottom s stackSize + BitVec.ofNat 64 (stackSize - n) = stackBottom s n := by
      apply BitVec.eq_of_toNat_eq
      rw [NativeRustcVm.toNat_add_ofNat (by omega), hsmall, hlarge]
      omega
    change NativeRustcVm.Mapped s.dmem (stackBottom s n) n
    rw [← hb]
    exact NativeRustcVm.Mapped.sub hpre.stackOk.2.2 (by omega)
  have hcall : ∀ x ∈ NativeRustcVm.Top.entryRegions (ctxOf s) a bytes.length
      (NativeVm.Model.prepare bytecode).length, 0 < x.size →
      Apart x.addr x.size (stackBottom s stackSize) stackSize ∧
        ∀ t ∈ tableRegions, Apart x.addr x.size t.1 t.2 := by
    intro x hx hpos
    refine hpre.callerApart (x.addr, x.size) ?_ hpos
    rw [← entryRegions_map]
    exact List.mem_map_of_mem hx
  have hpre' : NativeRustcVmArm.LeanvmVerifyPre a bytes (NativeVm.Model.prepare bytecode) pub s := by
    refine ⟨hstack, ?_, hpre.entry, ?_, ?_⟩
    · intro t
      have h := hpre.tables _ (itemLabel_mem t)
      rw [tableBytes_item] at h
      exact ⟨h.1, h.2.1, NativeRustcVm.Apart.mono_right h.2.2 hlo hhi⟩
    · intro x hx hpos
      exact NativeRustcVm.Apart.mono_right (hcall x hx hpos).1 hlo hhi
    · intro x hx hpos t
      refine (hcall x hx hpos).2 (NativeRustcVmArm.rodataAddr t, t.bytes.length) ?_
      refine List.mem_map.mpr ⟨NativeRustcVmArm.itemLabel t, itemLabel_mem t, ?_⟩
      rw [tableBytes_item]
      rfl
  refine Eventually.mono (hlv hA a bytes (NativeVm.Model.prepare bytecode) pub s hpre')
    fun f ⟨hpc, hv, hsame, hsaved⟩ ↦ ⟨hpc, ?_, ?_, hsaved⟩
  · rw [hv, NativeVm.Equiv.verify_eq bytecode pub bytes hpre.bytecodeLen]
    unfold NativeRustcVm.Top.Checks
    split <;> simp_all only [true_and, ↓reduceIte]
  · intro p hp
    apply hsame p
    rintro ⟨x, hx, hh⟩
    apply hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · left
      rw [← workAreaBytes_eq]
      exact hh
    · exact .inr (NativeRustcVmArm.Transcript.inRange_sub (by omega) hlo hhi hh)

private theorem pre_restrict [Host] {bytes : List UInt8} {bytecode : List UInt64}
    {pub : Vector UInt64 4} {a : NativeVm.Entry.Areas} {s : MachineData}
    (hpre : Pre bytes bytecode pub a s) :
    Pre bytes bytecode pub a { s with dmem := restrictMemory s.dmem (allowedRegions bytes bytecode a s) } := by
  have hstk : (stackBottom s stackSize, stackSize) ∈ allowedRegions bytes bytecode a s := by
    simp [allowedRegions]
  refine ⟨?_, hpre.bytecodeLen, ?_, hpre.retOutside, ?_, hpre.callerApart⟩
  · apply hpre.entry.restrict <;> simp [allowedRegions, callerRegions, NativeVm.Entry.ctxWords, ctxWords]
  · exact ⟨hpre.stackOk.1, hpre.stackOk.2.1, NativeRustcVm.Mapped.restrict hpre.stackOk.2.2 hstk⟩
  · intro l hl
    obtain ⟨hb, hw, ha⟩ := hpre.tables l hl
    refine ⟨NativeRustcVm.BytesAt.restrict hb ?_, hw, ha⟩
    apply List.mem_append_right
    apply List.mem_cons_of_mem
    exact List.mem_map_of_mem (f := fun l ↦ ((Kraken.label! l).toBitVec, (tableBytes l).length)) hl

/-- Correctness applies also after restricting memory to the contract regions. -/
theorem verify_confined_of (hc : VerifyCorrect) : VerifyConfined := by
  intro host hA bytes bytecode pub a s h₁ h₂ h₃ h₄ h₅ h₆
  have hp := pre_restrict (⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ : Pre bytes bytecode pub a s)
  exact ⟨fun addr hOut ↦ restrictMemory_outside s.dmem hOut,
    hc hA bytes bytecode pub a _ hp.entry hp.bytecodeLen hp.stackOk hp.retOutside hp.tables hp.callerApart⟩

private theorem frame_byte {d d' sub : Mem 64} {regions : List (BitVec 64 × Nat)}
    (hf : MemFrame (restrictMemory d regions) d sub d') (p : BitVec 64) :
    d'.get? p = (sub.get? p).or (d.get? p) := by
  cases h : sub.get? p with
  | none => exact hf.out p ((hf.dom p).mp h)
  | some b => exact hf.sub p b h

/-- An execution in restricted memory extends to the original memory with the same verdict. -/
theorem confined_implies_correct (h : VerifyConfined) : VerifyCorrect := by
  intro host hA bytes bytecode pub a s h₁ h₂ h₃ h₄ h₅ h₆
  have ⟨_, hev⟩ := h hA bytes bytecode pub a s h₁ h₂ h₃ h₄ h₅ h₆
  refine Eventually.mono (Eventually.frame_restrict hev) ?_
  intro st ⟨d₁', hf, hpc, hx, hsame, ⟨hregs, hsp, _⟩⟩
  refine ⟨hpc, hx, ?_, hregs, hsp, ?_⟩
  · intro p hp
    rw [frame_byte hf, hsame p hp]
    cases hr : (restrictMemory s.dmem (allowedRegions bytes bytecode a s)).get? p with
    | none => rfl
    | some b => exact (restrictMemory_sub _ _ p b hr).symm
  · intro p hp
    rw [frame_byte hf]
    cases d₁'.get? p with
    | none => exact hp
    | some _ => rfl


theorem verifyConfined_iff_verifyCorrect : VerifyConfined ↔ VerifyCorrect :=
  ⟨confined_implies_correct, verify_confined_of⟩

open VmAsm.Statement.BinaryArm NativeRustcArm.BinaryBridge in
/-- Checker's accepted layout gives the placements required by `VerifyConfined`. -/
theorem linked_of (hth : Theorems) : LinkedElfVerifyConfined := by
  intro elfBytes lay hok
  have ⟨hPlaced, hRodata⟩ := verifyArmElf_layout _ elfBytes lay hok
  let _ : Host := mkArmHost _ lay (verifyArmElf_structuralOk hok)
  refine ⟨fun j hj ↦ ?_, hth.verifyConfined hPlaced⟩
  have h := congrArg Int64.toBitVec (hRodata j (by simpa [vmArmElfSpec] using hj))
  simpa [vmArmElfSpec] using h

end

end VmAsm.Arm
