module

public import Bridge.VmAsm.Statement.BinaryX64
public import NativeRustcVmX64.Spec.Top
public import NativeRustcVmX64.Rodata.Items
public import NativeVm.Equiv.Verify
public import NativeVm.Entry.Restrict
public import Elf.X64.Frame
public import Elf.X64.Sym.Bytes

/-!
# The x86-64 end theorems from `leanvm_verify`'s contract

`verify_correct_of`: `VmAsm.Statement.X64.VerifyCorrect` from `leanvm_verify`'s contract on every
host placing the program's functions (`LeanvmVerifySpec`, `NativeRustcVmX64.Spec.Top`'s
`LeanvmVerifyPre`/`LeanvmVerifyPost`). The statement's premises give the contract's
(`returns_core`); `NativeVm.Equiv.verify_eq` turns the model's verdict into `verifyWith`'s; the run
in `stripZmmsDfHost` keeps the vector registers and the direction flag. `verify_confined_of`: the
confined statement is the correct one on the restricted state (`pre_restrict`), and conversely by
`Eventually.frame_restrict`. `linked_of`: the linked-ELF statement from the theorems.
-/

namespace VmAsm.X64

open NativeRustc NativeRustcX64 VmAsm.Statement VmAsm.Statement.X64 NativeRustcVm.Data

public section

section Gathered

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

/-! ## The statement's premises and verdict, gathered

`Pre` gathers the premises `VerifyCorrect` and `VerifyConfined` take one by one, `verdict` the value
they require in the return register, `allowedRegions` the regions `VerifyConfined` keeps. -/

/-- The verdict `leanvm_verify` must return: `0` when its entry checks fail, else `1` exactly
when `verifyWith` accepts the proof's bytes for the bytecode and the public input. -/
noncomputable def verdict (a : NativeVm.Entry.Areas) (bytes : List UInt8) (bytecode : List UInt64)
    (pub : Vector UInt64 4) : BitVec 64 :=
  open Classical in
  if NativeVm.Entry.CountsOk a bytes.length (NativeVm.Model.prepare bytecode).length ∧
      NativeVm.Entry.AreasOk a bytes.length then
    (if Id.run (verifyWith (m := Id) keccakF1600 (bytecode.map K.ofLane) pub bytes) then 1 else 0)
  else 0

/-- The premises of `leanvm_verify`'s theorems on a host and an entry state: the caller's
contract (`EntryPre`) for the context at RDI with the program area holding
`NativeVm.Model.prepare bytecode`; the ABI stack and the return address; the read-only tables at
their labels; the caller's regions apart from the stack and the tables; the `memcpy` and
`memset` GOT slots. -/
structure Pre [Kraken.Labels] (bytes : List UInt8) (bytecode : List UInt64) (pub : Vector UInt64 4)
    (a : NativeVm.Entry.Areas) (initState : MachineData) (retAddr : Int64) : Prop where
  entry : NativeVm.Entry.EntryPre initState.dmem (ctxOf initState) a bytes
    (NativeVm.Model.prepare bytecode) pub
  bytecodeLen : bytecode.length < 2 ^ 64
  stackOk : StackOk initState leanvmStackSizeX64
  retAddrAt : BytesAt initState.dmem (rspOf initState)
    (LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retAddr.toBitVec))
  tables : ∀ l ∈ NativeRustcVmX64.tableLabels,
    ReadOnlyBuf initState.dmem (Kraken.label! l).toBitVec (tableBytes l) initState
  callerApart : ∀ r ∈ callerRegions (ctxOf initState) a bytes.length
      (NativeVm.Model.prepare bytecode).length, 0 < r.2 →
    Apart r.1 r.2 (stackBottom initState leanvmStackSizeX64) (leanvmStackSizeX64 + retAddrSize) ∧
      ∀ t ∈ tableRegions, Apart r.1 r.2 t.1 t.2
  gotSlots : GotAt initState leanvmStackSizeX64
    (callerRegions (ctxOf initState) a bytes.length (NativeVm.Model.prepare bytecode).length ++
      tableRegions) ["memcpy", "memset"]

/-- The regions `leanvm_verify` may read: the caller's, the stack frame and the return address,
the tables, the two GOT slots. -/
abbrev allowedRegions [Kraken.Labels] (bytes : List UInt8) (bytecode : List UInt64)
    (a : NativeVm.Entry.Areas) (initState : MachineData) : List (BitVec 64 × Nat) :=
  callerRegions (ctxOf initState) a bytes.length (NativeVm.Model.prepare bytecode).length ++
    (stackBottom initState leanvmStackSizeX64, leanvmStackSizeX64 + retAddrSize) ::
      (tableRegions ++ [(gotAddr "memcpy", gotSlotSize), (gotAddr "memset", gotSlotSize)])

end Gathered

/-- `leanvm_verify`'s contract on every host placing the program's functions. -/
def LeanvmVerifySpec : Prop :=
  ∀ [Host], AllPlaced → ∀ a bytes words pub,
    Spec (Kraken.label! NativeRustcVmX64.Vm.LeanvmVerify.entryLabel)
      (NativeRustcVmX64.LeanvmVerifyPre a bytes words pub)
      (NativeRustcVmX64.LeanvmVerifyPost a bytes words pub)

theorem leanvmVerifyStack_eq : NativeRustcVmX64.leanvmVerifyStack = leanvmStackSizeX64 := rfl

theorem workAreaBytes_eq : NativeRustcVm.Top.workAreaBytes = 8 * workWords := by
  simp [NativeRustcVm.Top.workAreaBytes, NativeVm.Entry.workWords_val, workWords]

theorem tableLabels_eq : NativeRustcVmX64.tableLabels = Item.all.map NativeRustcVmX64.itemLabel :=
  rfl

theorem mem_all (t : Item) : t ∈ Item.all := by cases t <;> simp [Item.all]

theorem tableBytes_item (t : Item) : tableBytes (NativeRustcVmX64.itemLabel t) = t.bytes :=
  tableAt_of_dataAt (NativeRustcVmX64.Rodata.data_eq t)

theorem itemLabel_mem (t : Item) : NativeRustcVmX64.itemLabel t ∈ NativeRustcVmX64.tableLabels := by
  rw [tableLabels_eq]
  exact List.mem_map_of_mem (mem_all t)

theorem tableRegions_eq [Kraken.Labels] : tableRegions = NativeRustcVmX64.rodataAreas := by
  simp only [tableRegions, NativeRustcVmX64.rodataAreas, tableLabels_eq, List.map_map]
  congr 1
  funext t
  simp [tableBytes_item, NativeRustcVmX64.rodataAddr]

theorem entryRegions_map (ctx : UInt64) (a : NativeVm.Entry.Areas) (L n : Nat) :
    (NativeRustcVm.Top.entryRegions ctx a L n).map (fun r ↦ (r.addr, r.size)) =
      callerRegions ctx a L n := rfl

private theorem wordBytes_getElem_eq_byteOf (x : BitVec 64) {i : Nat} (hi : i < 8) :
    (LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec x))[i]'(by
      simp [LeanVM.Protocol.KeccakHash.wordBytes, hi]) = Sym.byteOf x i := by
  rw [Sym.byteOf_mod]
  simp only [LeanVM.Protocol.KeccakHash.wordBytes, List.getElem_map, List.getElem_range]
  apply UInt8.toNat_inj.mp
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofBitVec,
    UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]
  have hmod : (8 * i) % 64 = 8 * i := Nat.mod_eq_of_lt (by omega)
  simp [hmod]

theorem retOf_of_bytesAt {m : MachineData} {retAddr : Int64}
    (hRet : BytesAt m.dmem (rspOf m)
      (LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retAddr.toBitVec))) :
    retOf m = retAddr := by
  have hload : Mem.loadInt m.dmem (rspOf m) 8 = some (retAddr.toBitVec.toNat : Int) := by
    have h1 := Sym.loadInt_of_get? m.dmem (rspOf m) 8 (fun i => Sym.byteOf retAddr.toBitVec i) (by
      intro i hi
      have hb := hRet i (by simp [LeanVM.Protocol.KeccakHash.wordBytes, hi])
      rwa [wordBytes_getElem_eq_byteOf retAddr.toBitVec hi] at hb)
    have h2 := Sym.ofBytes_byteOf retAddr.toBitVec 0 8
    simp only [Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.div_one,
      Nat.mod_eq_of_lt retAddr.toBitVec.isLt] at h2
    rw [h1, h2]
  rw [retOf_of_loadInt hload, Int64.ofBitVec_toBitVec]

/-- **The statement's premises give `leanvm_verify`'s contract**, and its conclusion the
statement's, but for the vector registers and the direction flag. -/
theorem returns_core (hlv : LeanvmVerifySpec) [Host] (hA : AllPlaced) {bytes : List UInt8}
    {bytecode : List UInt64} {pub : Vector UInt64 4} {a : NativeVm.Entry.Areas}
    {s : MachineData} {r : Int64} (hpre : Pre bytes bytecode pub a s r) :
    Eventually (step1 Host.exe) (fun f ↦ f.pc = r ∧ rspOf f.data = rspOf s + 8#64 ∧
      reg f.data .rax = verdict a bytes bytecode pub ∧
      SameOutside s.dmem f.data.dmem (fun p ↦
        InRange a.work.toBitVec (8 * workWords) p ∨
          InRange (stackBottom s leanvmStackSizeX64) leanvmStackSizeX64 p) ∧
      Saved s f.data) ⟨s, Kraken.label! NativeRustcVmX64.Vm.LeanvmVerify.entryLabel⟩ := by
  have hS := leanvmVerifyStack_eq
  have hcall : ∀ x ∈ NativeRustcVm.Top.entryRegions (ctxOf s) a bytes.length
      (NativeVm.Model.prepare bytecode).length, 0 < x.size →
      Apart x.addr x.size (stackBottom s leanvmStackSizeX64) (leanvmStackSizeX64 + retAddrSize) ∧
        ∀ t ∈ tableRegions, Apart x.addr x.size t.1 t.2 := by
    intro x hx hpos
    refine hpre.callerApart (x.addr, x.size) ?_ hpos
    rw [← entryRegions_map]
    exact List.mem_map_of_mem hx
  have hpre' : NativeRustcVmX64.LeanvmVerifyPre a bytes (NativeVm.Model.prepare bytecode) pub s := by
    refine ⟨hS ▸ hpre.stackOk, ?_, hpre.entry, ?_, ?_, ?_⟩
    · rw [hS]
      intro t
      have h := hpre.tables _ (itemLabel_mem t)
      rw [tableBytes_item] at h
      exact h
    · intro x hx hpos
      rw [hS]
      exact (hcall x hx hpos).1
    · intro x hx hpos t
      refine (hcall x hx hpos).2 (NativeRustcVmX64.rodataAddr t, t.bytes.length) ?_
      rw [tableRegions_eq]
      exact List.mem_map_of_mem (mem_all t)
    · rw [hS, entryRegions_map, ← tableRegions_eq]
      exact hpre.gotSlots
  refine Eventually.mono (hlv hA a bytes (NativeVm.Model.prepare bytecode) pub s hpre')
    fun f ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨(retOf_of_bytesAt hpre.retAddrAt) ▸ h1, h2, ?_, ?_, h5⟩
  · rw [h3, NativeVm.Equiv.verify_eq bytecode pub bytes hpre.bytecodeLen]
    unfold verdict
    by_cases hc : NativeRustcVm.Top.Checks a bytes.length (NativeVm.Model.prepare bytecode).length
    · have hc' : NativeVm.Entry.CountsOk a bytes.length (NativeVm.Model.prepare bytecode).length ∧
          NativeVm.Entry.AreasOk a bytes.length := hc
      simp only [hc, hc', ↓reduceIte]
      split <;> rfl
    · have hc' : ¬(NativeVm.Entry.CountsOk a bytes.length (NativeVm.Model.prepare bytecode).length ∧
          NativeVm.Entry.AreasOk a bytes.length) := hc
      simp only [hc, hc', ↓reduceIte]
      rfl
  · intro p hp
    apply h4 p
    rintro ⟨x, hx, hh⟩
    apply hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · left
      rw [← workAreaBytes_eq]
      exact hh
    · right
      rw [← hS]
      exact hh

/-- No function of the program writes the vector registers or the direction flag. -/
theorem vmFunctions_noZmmsDf : vmFunctions.all (fun f ↦ f.2.all noZmmsDf) = true := by
  decide +kernel

theorem noZmmsDf_at (i : Nat) (h : i < vmFunctions.length) :
    vmFunctions[i].2.all noZmmsDf = true :=
  (List.all_eq_true.mp vmFunctions_noZmmsDf) _ (List.getElem_mem h)

theorem verify_correct_of (hlv : LeanvmVerifySpec) : VerifyCorrect := by
  intro host hA bytes bytecode pub a s r h₁ h₂ h₃ h₄ h₅ h₆ h₇
  have hpre : Pre bytes bytecode pub a s r := ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  have hA' : @AllPlaced (stripZmmsDfHost host) := fun i h ↦
    (hA i h).elim fun k hk ↦ ⟨k, hk.toStripZmmsDf (noZmmsDf_at i h)⟩
  have hL : @instLabelsOfHost (stripZmmsDfHost host) = @instLabelsOfHost host :=
    stripZmmsDfHost_labels host
  have hpre' : @Pre (@instLabelsOfHost (stripZmmsDfHost host)) bytes bytecode pub a s r :=
    hL.symm ▸ hpre
  have hstrip := @returns_core hlv (stripZmmsDfHost host) hA' bytes bytecode pub a s r hpre'
  have hlifted := Eventually.lift_stripZmmsDf hstrip
  rw [hL] at hlifted
  exact Eventually.mono hlifted fun _ ⟨⟨h1, h2, h3, h4, h5⟩, hz, hd⟩ ↦ ⟨h1, h2, h3, h4, h5, hz, hd⟩

/-- The premises hold on the entry state restricted to the regions `leanvm_verify` may read. -/
theorem pre_restrict [Kraken.Labels] {bytes : List UInt8} {bytecode : List UInt64}
    {pub : Vector UInt64 4} {a : NativeVm.Entry.Areas} {s : MachineData} {r : Int64}
    (hpre : Pre bytes bytecode pub a s r) :
    Pre bytes bytecode pub a
      { s with dmem := restrictMemory s.dmem (allowedRegions bytes bytecode a s) } r := by
  have hstk : (stackBottom s leanvmStackSizeX64, leanvmStackSizeX64 + retAddrSize) ∈
      allowedRegions bytes bytecode a s := by simp [allowedRegions]
  refine ⟨?_, hpre.bytecodeLen, ?_, ?_, ?_, hpre.callerApart, ?_⟩
  · apply hpre.entry.restrict <;> simp [allowedRegions, callerRegions, NativeVm.Entry.ctxWords, ctxWords]
  · exact ⟨hpre.stackOk.1, hpre.stackOk.2.1, NativeRustcVm.Mapped.restrict hpre.stackOk.2.2 hstk⟩
  · intro i hi
    have hi8 : i < 8 := by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi
    have haddr : rspOf s + BitVec.ofNat 64 i =
        stackBottom s leanvmStackSizeX64 + BitVec.ofNat 64 (leanvmStackSizeX64 + i) := by
      simp only [stackBottom]
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    show (restrictMemory s.dmem _).get? (rspOf s + BitVec.ofNat 64 i) = _
    rw [haddr, restrictMemory_inside s.dmem (n := leanvmStackSizeX64 + retAddrSize) hstk
      (by unfold retAddrSize; omega), ← haddr]
    exact hpre.retAddrAt i hi
  · intro l hl
    obtain ⟨hb, hw, ha⟩ := hpre.tables l hl
    refine ⟨NativeRustcVm.BytesAt.restrict hb ?_, hw, ha⟩
    apply List.mem_append_right
    apply List.mem_cons_of_mem
    apply List.mem_append_left
    exact List.mem_map_of_mem (f := fun l ↦ ((Kraken.label! l).toBitVec, (tableBytes l).length)) hl
  · refine ⟨?_, hpre.gotSlots.2⟩
    intro l hl
    obtain ⟨hb, hn, hs, ha⟩ := hpre.gotSlots.1 l hl
    refine ⟨NativeRustcVm.BytesAt.restrict hb ?_, hn, hs, ha⟩
    simp only [Int.toBytes_length]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> simp [allowedRegions]

theorem verify_confined_of (hc : VerifyCorrect) : VerifyConfined := by
  intro host hA bytes bytecode pub a s r h₁ h₂ h₃ h₄ h₅ h₆ h₇
  have hp := pre_restrict (⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ : Pre bytes bytecode pub a s r)
  dsimp only
  exact ⟨fun addr hOut ↦ restrictMemory_outside s.dmem hOut,
    hc hA bytes bytecode pub a _ r hp.entry hp.bytecodeLen hp.stackOk hp.retAddrAt hp.tables hp.callerApart hp.gotSlots⟩

private theorem frame_sameOutside {initDmem d₁' d₂ : Mem 64} {regs : List (BitVec 64 × Nat)}
    {P : BitVec 64 → Prop}
    (hframe : MemFrame (restrictMemory initDmem regs) initDmem d₁' d₂)
    (hsame : SameOutside (restrictMemory initDmem regs) d₁' P) :
    SameOutside initDmem d₂ P := by
  intro p hp
  cases hd0 : (restrictMemory initDmem regs).get? p with
  | none => exact hframe.out p hd0
  | some b =>
    have hsub := restrictMemory_sub initDmem regs p b hd0
    have hs := hsame p hp
    rw [hd0] at hs
    rw [hframe.sub p b hs, hsub]

private theorem frame_memKept {initDmem d₁' d₂ : Mem 64} {regs : List (BitVec 64 × Nat)}
    (hframe : MemFrame (restrictMemory initDmem regs) initDmem d₁' d₂) :
    Kept initDmem d₂ := by
  intro p hp
  cases hd0 : (restrictMemory initDmem regs).get? p with
  | none =>
    rw [hframe.out p hd0]
    exact hp
  | some b =>
    cases hd1 : d₁'.get? p with
    | none =>
      have hnone := (hframe.dom p).mp hd1
      rw [hd0] at hnone
      cases hnone
    | some b' =>
      rw [hframe.sub p b' hd1]
      rfl

theorem confined_implies_correct (h : VerifyConfined) : VerifyCorrect := by
  intro host hA bytes bytecode pub a s r h₁ h₂ h₃ h₄ h₅ h₆ h₇
  have ⟨_, hev⟩ := h hA bytes bytecode pub a s r h₁ h₂ h₃ h₄ h₅ h₆ h₇
  refine Eventually.mono (Eventually.frame_restrict hev) ?_
  intro st ⟨d₁', hframe, hpc, hrsp, hrax, hsame, ⟨hsavedRegs, _⟩, hzmms, hdf⟩
  exact ⟨hpc, hrsp, hrax, frame_sameOutside hframe hsame,
    ⟨hsavedRegs, frame_memKept hframe⟩, hzmms, hdf⟩


theorem verifyConfined_iff_verifyCorrect : VerifyConfined ↔ VerifyCorrect :=
  ⟨confined_implies_correct, verify_confined_of⟩

open VmAsm.Statement.BinaryX64 NativeRustcX64.BinaryBridge in
/-- **The linked-ELF statement from the theorems.** -/
theorem linked_of (hth : Theorems) : LinkedElfVerifyConfined := by
  intro elfBytes lay hok
  have ⟨hPlaced, hRodata, _⟩ := verifyX64Elf_layout _ elfBytes lay hok
  let _ : Host := mkX64Host _ lay (verifyX64Elf_structuralOk hok)
  refine ⟨fun j hj ↦ ?_, hth.verifyConfined hPlaced⟩
  have h := congrArg Int64.toBitVec (hRodata j (by simpa [vmX64ElfSpec] using hj))
  simpa [vmX64ElfSpec] using h

end

end VmAsm.X64
