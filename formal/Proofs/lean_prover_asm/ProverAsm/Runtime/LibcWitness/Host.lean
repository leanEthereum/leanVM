module

public import ProverAsm.Runtime.LibcWitness.Realloc
public import ProverAsm.Runtime.LibcWitness.Pool
public import ProverAsm.Heavy
public import Bridge.Elf.X64.BinaryBridge
import all Bridge.Elf.X64.BinaryBridge
public import Elf.X64.Linear
public import NativeRustcX64.Callees
public meta import Bridge.Elf.X64.BinaryBridge
public meta import Elf.X64.Frame
public meta import ProverAsm.Runtime.LibcWitness.Code
public meta import Bridge.NativeRustcX64.Code.Common.Memcpy
public meta import Bridge.NativeRustcX64.Code.Common.Memset
public import Bridge.ProverAsm.Statement.Runtime
public meta import Bridge.ProverAsm.Statement.Runtime.Setup
public meta import ProverAsm.Runtime.LibcWitness.Heap
public meta import ProverAsm.Runtime.LibcWitness.Confine

/-!
# The witness host

`host`: the `Host` that `mkX64Host` builds from `spec`, the witness's C library (`libc`), rustc's
`memcpy` and `memset`, and `TOPOLOGY` and `POOL` as read-only sections, at `lay`. No instruction
of it writes the vector registers or the direction flag (`host_dfKept`).
-/

public section

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime

/-- A host whose program writes neither the vector registers nor the direction flag keeps the
direction flag. -/
theorem dfKept_of_all [h : Host] (hall : h.prog.all noZmmsDf = true) : DfKept := by
  have e : stripZmmsDfHost h = h := by
    obtain ⟨prog, layout, had⟩ := h
    change prog.all noZmmsDf = true at hall
    have hp : stripProg zmmsDfKeep ⟨prog, layout, had⟩ = prog := by
      apply List.ext_getElem?
      intro i
      rw [stripProg, List.getElem?_map, @Host.exe_getElem? ⟨prog, layout, had⟩ i]
      cases hd : prog[i]? with
      | none => rfl
      | some d =>
        have hno : noZmmsDf d = true := List.all_eq_true.mp hall d (List.mem_of_getElem? hd)
        simp [stripWith, zmmsDfKeep, hno]
    have hl : ∀ q (_ : q = prog), HEq (stripLayout ⟨prog, layout, had⟩ q) layout := by
      intro q hq
      subst hq
      cases layout
      rfl
    have mk : ∀ {p p' : Program} {l : Kraken.Layout p} {l' : Kraken.Layout p'} {a a'},
        p = p' → HEq l l' → (Host.mk p l a : Host) = Host.mk p' l' a' := by
      intro p p' l l' a a' hpp hll
      subst hpp
      cases hll
      rfl
    exact mk hp (hl _ hp)
  exact e ▸ dfKept_stripZmmsDf h

/-- `lea d(b), r`, `mov r, d(b)`, `mov d(b), r`, `mov $i, r` and `call l`, 64 bits wide. -/
@[expose] def leaI (r b : Reg64) (d : Int64) : Instr := .regular .W64 .W64 (.lea (.low r .W64) ⟨some (.reg b), none, .int64 d⟩)
@[expose] def stI (b : Reg64) (d : Int64) (r : Reg64) : Instr :=
  .regular .W64 .W64 (.mov (.mem ⟨some (.reg b), none, .int64 d⟩) (.regOrMem (.reg (.low r .W64))))
@[expose] def ldI (r b : Reg64) (d : Int64) : Instr :=
  .regular .W64 .W64 (.mov (.reg (.low r .W64)) (.regOrMem (.mem ⟨some (.reg b), none, .int64 d⟩)))
@[expose] def immI (r : Reg64) (i : Int64) : Instr := .regular .W64 .W64 (.mov (.reg (.low r .W64)) (.imm (.int64 i)))
@[expose] def callI (l : Label) : Instr := .regular .W64 .W64 (.call (.rel (.sub (.label l) .after_current_instruction)))
@[expose] def retI : Instr := .regular .W64 .W64 .ret

/-- The code of the job that the witness host carries for the test with two workers (`TwoOnce.lean`), without its label. A
claim keeps the address of its task's word (RDI + 8 RSI) and the job's data in its frame, calls `malloc(64)` and stores the
pointer in that word; then it calls `Once::call` on the job's `Once` word (data + 16), with the closure `initCode`. -/
@[expose] def pairCode : List Instr := [
  .regular .W64 .W64 (.lea (.low .rax .W64) ⟨some (.reg .rdi), some ⟨.rsi, .W64⟩, .int64 0⟩),
  leaI .rsp .rsp (-24), stI .rsp 0 .rax, stI .rsp 8 .rdi, immI .rdi 64, callI "malloc",
  ldI .rcx .rsp 0, stI .rcx 0 .rax, ldI .rsi .rsp 8, leaI .rdi .rsi 16, leaI .rdx .rsi 32,
  callI "_RNvMs0_NtNtNtNtCs8ZKwes1zzDd_3std3sys4sync4once5futexNtB5_4Once4call",
  leaI .rsp .rsp 24, retI]

/-- The closure of the job's `Once`: it calls `malloc(64)` and stores the pointer in the shared value (data + 24). -/
@[expose] def initCode : List Instr := [
  leaI .rax .rdi 24, leaI .rsp .rsp (-8), stI .rsp 0 .rax, immI .rdi 64, callI "malloc",
  ldI .rcx .rsp 0, stI .rcx 0 .rax, leaI .rsp .rsp 8, retI]

/-- The job and its closure, after their labels. -/
def pairJob : List Directive := .label "libcw_pair_job" :: pairCode.map .instr
def pairInit : List Directive := .label "libcw_pair_init" :: initCode.map .instr

/-- **The code of the witness's dispatch site**, without its label; the setup returns to it. RBX holds the `Pool`'s address, R12 `2 ^ 63`,
R13, R14 and R15 the job's data, vtable and number of tasks. It resets the counter and `Pool::exited` and stores the job, opens the dispatch
(index 7), calls `drain`, closes the present count of `Pool::entry` (index 10) and waits until `Pool::exited` has the same count (indexes
11 to 14). Index 15 is after the wait. -/
@[expose] def siteCode : List Directive := [
  .instr (immI .rcx 0), .instr (stI .rbx 128 .rcx), .instr (stI .rbx 384 .rcx), .instr (stI .rbx 512 .r13), .instr (stI .rbx 520 .r14),
  .instr (stI .rbx 528 .r15), .instr (leaI .rdi .rbx 0), .instr (stI .rbx 256 .rcx), .instr (callI drainLabel), .instr (leaI .rax .r12 0),
  .instr (.regular .W64 .W64 (.lock (.xadd (.low .rax .W64)) ⟨some (.reg .rbx), none, .int64 256⟩)), .label "libcw_site_wait",
  .instr (ldI .rcx .rbx 384), .instr (.regular .W64 .W64 (.cmp (.reg (.low .rax .W64)) (.regOrMem (.reg (.low .rcx .W64))))),
  .instr (.regular .W64 .W64 (.jcc .nz "libcw_site_wait")), .instr retI]

def siteFn : List Directive := .label "libcw_site" :: siteCode

/-- The rest of std's statics that the two setups name (`spawnStatics`, `topoStatics`). -/
@[expose] def stdLabels : List Label := [spawnMinLabel, minStackDlsymLabel, envLockLabel, statxStateLabel,
  "_RNvNtNtNtCskADBYZwJmSU_4core2io5error12os_functions12OS_FUNCTIONS", "_RNvNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux9getrandom6DEVICE", "_RNvNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux9getrandom19GETRANDOM_AVAILABLE.0",
  "_RNvNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux9getrandom23GRND_INSECURE_AVAILABLE.0", keysDtpoffLabel]

/-- What the pool's setup and a worker's start read of the image. -/
@[expose] def imgLabels : List Label := [poolOnceVtableLabel, spawnHooksTlsIndexLabel, ".LCPI593_0", ".LCPI1071_0", poolNameTemplateLabel,
  minStackNameLabel, ".Lanon.0f363c1c2085502831f1e7e323c26323.194", ".Lanon.0f363c1c2085502831f1e7e323c26323.199", topoStrWriteTable,
  currentTlsIndexLabel, workerIdTlsIndexLabel, startVtableLabel, handleVtableLabel, hrkPathError,
  scratchDtpoffLabel]

/-- The witness's functions and sections. -/
def spec : X64ElfSpec where
  codeFns := [("libc", libc), (Common.Memcpy.entryLabel, Common.Memcpy.code),
    (Common.Memset.entryLabel, Common.Memset.code), ("libcw_pair_job", pairJob),
    ("libcw_pair_init", pairInit), ("libcw_site", siteFn)]
  rodataSecs := [(topologyLabel, List.replicate 24 0), (poolLabel, List.replicate 16 0),
    (globalPanicCountLabel, List.replicate 8 0), (workerIdDtpoffLabel, [])] ++ ((startLocals.take 1).map (·.1) ++ [currentDtpoffLabel] ++ (startLocals.drop 1 ++ startStatics).map (·.1) ++ stdLabels ++ imgLabels).map fun l ↦ (l, [])
  gotSyms := []
  hiddenSyms := []

/-- A layout of `spec`: every instruction, alignment and no-op 4 bytes, the functions at multiples of
`0x100000`, `WORKER_ID`'s `@DTPOFF` `0x80`, the offsets of `startLocals` from
`0x90`, `startStatics` from `0x9200`, `stdLabels` from `0x9300` (`KEYS`' offset is `0xD8`), `imgLabels` from `0xB000` (`SCRATCH`'s offset is `0`), `TOPOLOGY` at `topoW`, `POOL` at `poolW` and `GLOBAL_PANIC_COUNT` at `panicW`; the GOT
slots of `runtimeSyms`, `threadSyms` and `poolLibcSyms`, in their order, 8 bytes apart from `gotW`. -/
def lay : X64ElfLayout where
  codeAddrs := [0x100000, 0x200000, 0x300000, 0x400000, 0x500000, 0x600000]
  instrSizes := spec.codeFns.map fun f ↦ (f.2.filter NativeRustc.ElfWitness.sizedByLayout).map fun _ ↦ 4
  rodataAddrs := [0x8000, 0x8800, 0x9800, 0x80, 0x90, 0x98, 0xA0, 0xA8, 0xC8, 0x9200, 0x9208, 0x9218, 0x9220,
    0x9300, 0x9308, 0x9310, 0x9320, 0x9328, 0x9330, 0x9338, 0x9339, 0xD8,
    0xB000, 0xB040, 0xB060, 0xB070, 0xB080, 0xB0A0, 0xB100, 0xB200, 0xB300, 0xB340, 0xB360, 0xB380, 0xB3C0, 0xB400, 0]
  gotAddrs := (runtimeSyms ++ threadSyms ++ poolLibcSyms).zipIdx.map fun (l, j) ↦ (l, gotW.toNat + 8 * j)

theorem lay_structuralOk : lay.structuralOk spec = true := by
  apply structuralOk_of_linear <;> decide +kernel

/-- **The witness host.** -/
instance host : Host := mkX64Host spec lay lay_structuralOk

theorem host_all : host.prog.all noZmmsDf = true :=
  mkX64Host_prog_all spec lay lay_structuralOk noZmmsDf (by decide +kernel) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl)

/-- The host's program has only the instructions of `plainOp`: no `xchg`, no `lock` prefix. -/
theorem host_plain : host.prog.all plain = true :=
  mkX64Host_prog_all spec lay lay_structuralOk plain (by decide +kernel) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl)

theorem host_dfKept : DfKept := dfKept_of_all host_all

theorem host_libc : ∃ k, NativeRustcX64.Placed libc k :=
  (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).1 0 (by decide)

theorem host_memcpy : ∃ k, NativeRustcX64.Placed Common.Memcpy.code k :=
  (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).1 1 (by decide)

theorem host_memset : ∃ k, NativeRustcX64.Placed Common.Memset.code k :=
  (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).1 2 (by decide)

/-- The places of the job's and of its closure's first instructions in the program. -/
def jobAt : Nat := (host.prog.findIdx? (· = .label "libcw_pair_job")).getD 0 + 1
def initAt : Nat := (host.prog.findIdx? (· = .label "libcw_pair_init")).getD 0 + 1

theorem host_job : (∀ i < 14, host.prog[jobAt + i]? = pairCode[i]?.map .instr) ∧ Host.addrOf jobAt = 0x400000 ∧
    (∀ i < 9, host.prog[initAt + i]? = initCode[i]?.map .instr) ∧ Host.addrOf initAt = 0x500000 := by decide +kernel

/-- The place of the site's first instruction. -/
def siteAt : Nat := (host.prog.findIdx? (· = .label "libcw_site")).getD 0 + 1

theorem host_site : (∀ i < 16, host.prog[siteAt + i]? = siteCode[i]?) ∧ (∀ i < 16, Host.addrOf (siteAt + i) = Int64.ofNat (0x600000 + 4 * (i - if 11 < i then 1 else 0))) ∧
    Host.prog.findIdx? (· = .label "libcw_site_wait") = some (siteAt + 11) ∧
    ((Host.prog.findIdx? (· = .label drainLabel)).map fun i ↦ decide (Host.addrOf i ≠ Host.addrOf (siteAt + 8))) = some true := by decide +kernel

/-- `WORKER_ID`'s `@DTPOFF` in the witness host. -/
theorem host_wid : addrOf workerIdDtpoffLabel = 0x80#64 := by
  have := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).2.1 3 (by decide)
  unfold addrOf
  exact (congrArg Int64.toBitVec this).trans (by decide)

/-- A section's address. -/
theorem host_sec (i : Nat) (hi : i < spec.rodataSecs.length) :
    addrOf (spec.rodataSecs[i]'hi).1 = BitVec.ofNat 64 (lay.rodataAddrs.getD i 0) :=
  congrArg Int64.toBitVec ((X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).2.1 i hi)

/-- The offsets of the words that a worker writes when it starts. -/
theorem host_startLocals : ∀ l ∈ startLocals, ∃ o, 0x90 ≤ o ∧ o + l.2 ≤ 0x100 ∧ (o + l.2 ≤ 0x98 ∨ 0xA0 ≤ o) ∧ addrOf l.1 = BitVec.ofNat 64 o := by
  intro l hl
  simp only [startLocals, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact ⟨0x90, by decide, by decide, by decide, host_sec 4 (by decide)⟩
  · exact ⟨0xA0, by decide, by decide, by decide, host_sec 6 (by decide)⟩
  · exact ⟨0xA8, by decide, by decide, by decide, host_sec 7 (by decide)⟩
  · exact ⟨0xC8, by decide, by decide, by decide, host_sec 8 (by decide)⟩

/-- The statics that a worker writes when it starts. -/
theorem host_startStatics : ∀ l ∈ startStatics, ∃ a, 0x9200 ≤ a ∧ a + l.2 ≤ 0x9300 ∧ addrOf l.1 = BitVec.ofNat 64 a := by
  intro l hl
  simp only [startStatics, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact ⟨0x9200, by decide, by decide, host_sec 9 (by decide)⟩
  · exact ⟨0x9208, by decide, by decide, host_sec 10 (by decide)⟩
  · exact ⟨0x9218, by decide, by decide, host_sec 11 (by decide)⟩
  · exact ⟨0x9220, by decide, by decide, host_sec 12 (by decide)⟩

/-! ### std's statics that the setups name -/

theorem host_dlsym : addrOf minStackDlsymLabel = 0x9308#64 := host_sec 14 (by decide)
theorem host_envLock : addrOf envLockLabel = 0x9310#64 := host_sec 15 (by decide)
theorem host_avail : addrOf hrkAvail = 0x9338#64 := host_sec 19 (by decide)
theorem host_insecure : addrOf hrkInsecure = 0x9339#64 := host_sec 20 (by decide)
theorem host_device : addrOf "_RNvNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux9getrandom6DEVICE" = 0x9330#64 := host_sec 18 (by decide)
theorem host_spawnHooks : addrOf spawnHooksDtpoffLabel = 0xC8#64 := host_sec 8 (by decide)

/-- `ThreadId`'s `COUNTER`: the number of the next thread. -/
@[expose] def threadCounterLabel : Label := "_RNvNvMNtNtCs8ZKwes1zzDd_3std6thread2idNtB4_8ThreadId3new7COUNTER"

/-- Its address in the witness host. -/
abbrev ctrW : BitVec 64 := 0x9200#64

theorem host_counter : addrOf threadCounterLabel = ctrW := host_sec 9 (by decide)

theorem host_spawnMin : addrOf spawnMinLabel = 0x9300#64 := host_sec 13 (by decide)

/-- The statics that a worker's start writes. -/
theorem host_starts : startStatics.map (fun l ↦ (addrOf l.1, l.2)) =
    [(ctrW, 8), (0x9208#64, 16), (0x9218#64, 8), (0x9220#64, 8)] := by
  simp only [startStatics, List.map_cons, List.map_nil]
  exact congr (congrArg _ (congrArg (·, 8) (host_sec 9 (by decide)))) (congr (congrArg _ (congrArg (·, 16) (host_sec 10 (by decide))))
    (congr (congrArg _ (congrArg (·, 8) (host_sec 11 (by decide)))) (congrArg (fun a ↦ [(a, 8)]) (host_sec 12 (by decide)))))

theorem counter_mem [Kraken.Labels] (tb : BitVec 64) : (addrOf threadCounterLabel, 8) ∈ spawnStatics tb := by
  simp [spawnStatics, startStatics, threadCounterLabel]

/-- The GOT slots of `threadSyms`, after the runtime's. -/
theorem host_threadGot : ∀ l ∈ threadSyms, ∃ a, 0xA068 ≤ a ∧ a + 8 ≤ 0xA100 ∧ gotAddr l = BitVec.ofNat 64 a := by
  have hc : ∀ l ∈ threadSyms, ∃ j < 6, lay.lookupGot l = some (0xA068 + 8 * j) := by decide +kernel
  intro l hl
  obtain ⟨j, hj, h⟩ := hc l hl
  exact ⟨0xA068 + 8 * j, by omega, by omega,
    congrArg Int64.toBitVec ((X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).2.2 l _ h)⟩

theorem host_startVtable : addrOf startVtableLabel = 0xB380#64 := host_sec 33 (by decide)
theorem host_currentIdx : addrOf currentTlsIndexLabel = 0xB340#64 := host_sec 31 (by decide)
theorem host_hooksIdx : addrOf spawnHooksTlsIndexLabel = 0xB040#64 := host_sec 23 (by decide)
theorem host_handleVtable : addrOf handleVtableLabel = 0xB3C0#64 := host_sec 34 (by decide)

theorem host_inTask : addrOf inTaskDtpoffLabel = 0x90#64 := host_sec 4 (by decide)

theorem host_current : addrOf currentDtpoffLabel = 0x98#64 := host_sec 5 (by decide)

/-- What the threads' code reads of the image, by address. -/
theorem host_threadReads {q : BitVec 64} (h : ThreadGot q) : 0xA068 ≤ q.toNat ∧ q.toNat < 0xB400 := by
  rcases h with ⟨l, hl, h⟩ | h | h
  · obtain ⟨a, h1, h2, h3⟩ := host_threadGot l hl
    rw [h3, NativeRustcX64.Sym.inRange_iff (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat] at h
    omega
  · rw [host_startVtable, NativeRustcX64.Sym.inRange_iff (by decide)] at h
    simp only [BitVec.toNat_ofNat] at h
    omega
  · rw [host_handleVtable, NativeRustcX64.Sym.inRange_iff (by decide)] at h
    simp only [BitVec.toNat_ofNat] at h
    omega

/-- `__errno_location`'s GOT slot, the first of `threadSyms`. -/
theorem host_errnoGot : gotAddr "__errno_location" = 0xA068#64 :=
  (congrArg Int64.toBitVec ((X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).2.2 _ 0xA068 (by decide +kernel))).trans (by decide)

/-- No directive is at address `0` but the first ones, `SCRATCH`'s label among them. -/
theorem host_addr_ne : ∀ k < Host.prog.length, 8 ≤ k → Host.addrOf k ≠ 0 := by decide +kernel

theorem host_topo : addrOf topologyLabel = topoW := by
  have := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).2.1 0 (by decide)
  unfold addrOf
  exact (congrArg Int64.toBitVec this).trans (by decide)

theorem host_pool : addrOf poolLabel = poolW := by
  have := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).2.1 1 (by decide)
  unfold addrOf
  exact (congrArg Int64.toBitVec this).trans (by decide)

theorem host_panic : addrOf globalPanicCountLabel = panicW := by
  have := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).2.1 2 (by decide)
  unfold addrOf
  exact (congrArg Int64.toBitVec this).trans (by decide)

/-- All functions with a GOT slot, in the slots' order. -/
@[expose] def slotSyms : List Label := runtimeSyms ++ threadSyms ++ poolLibcSyms

/-- Each of them has its slot, 8 bytes apart from `gotW`. -/
theorem host_slots : ∀ l ∈ slotSyms, ∃ j < 28, slotSyms.getD j "" = l ∧ gotAddr l = BitVec.ofNat 64 (0xA000 + 8 * j) := by
  have hc : ∀ l ∈ slotSyms, ∃ j < 28, slotSyms.getD j "" = l ∧ lay.lookupGot l = some (0xA000 + 8 * j) := by decide +kernel
  intro l hl
  obtain ⟨j, hj, h1, h2⟩ := hc l hl
  exact ⟨j, hj, h1, congrArg Int64.toBitVec ((X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).2.2 l _ h2)⟩

theorem host_imgs : addrOf poolOnceVtableLabel = 0xB000#64 ∧ addrOf ".LCPI593_0" = 0xB060#64 ∧ addrOf ".LCPI1071_0" = 0xB070#64 ∧
    addrOf poolNameTemplateLabel = 0xB080#64 ∧ addrOf minStackNameLabel = 0xB0A0#64 ∧
    addrOf ".Lanon.0f363c1c2085502831f1e7e323c26323.194" = 0xB100#64 ∧ addrOf ".Lanon.0f363c1c2085502831f1e7e323c26323.199" = 0xB200#64 ∧
    addrOf topoStrWriteTable = 0xB300#64 ∧ addrOf workerIdTlsIndexLabel = 0xB360#64 ∧ addrOf hrkPathError = 0xB400#64 ∧
    addrOf scratchDtpoffLabel = 0#64 ∧ addrOf dtorsKeyLabel = 0x9208#64 :=
  ⟨host_sec 22 (by decide), host_sec 24 (by decide), host_sec 25 (by decide), host_sec 26 (by decide), host_sec 27 (by decide),
    host_sec 28 (by decide), host_sec 29 (by decide), host_sec 30 (by decide), host_sec 32 (by decide), host_sec 35 (by decide),
    host_sec 36 (by decide), host_sec 10 (by decide)⟩

/-- The runtime's GOT slots: the `j`-th of `runtimeSyms` at `gotW + 8 j`. -/
theorem host_got : ∀ l ∈ runtimeSyms,
    gotAddr l = gotW + BitVec.ofNat 64 (8 * runtimeSyms.idxOf l) := by
  have h := (X64ElfLayout.structuralOk_layout spec lay lay_structuralOk).2.2
  have hc : ∀ l ∈ runtimeSyms, (Int64.ofNat ((lay.lookupGot l).getD 0)).toBitVec =
      gotW + BitVec.ofNat 64 (8 * runtimeSyms.idxOf l) := by decide +kernel
  have hs : ∀ l ∈ runtimeSyms, (lay.lookupGot l).isSome = true := by decide +kernel
  intro l hl
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hs l hl)
  unfold gotAddr
  rw [h l a ha]
  have := hc l hl
  rwa [ha, Option.getD_some] at this

end ProverAsm.Runtime.LibcWitness

end
