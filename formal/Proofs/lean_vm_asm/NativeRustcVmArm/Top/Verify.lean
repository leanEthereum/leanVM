module

public import NativeRustcVmArm.Top.Verify.Exec
public import NativeRustcVmArm.Top.Seed
public import NativeRustcVmArm.Rodata.Keccak
public import NativeRustcVmArm.Transcript.Stack
public import NativeRustcVmArm.Field.Call
public import NativeRustcVm.Arrays.ReadLemmas
public import Bridge.NativeRustcVmArm.Code.Vm.Verify.Names
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyExecution.Names
public import NativeRustcVm.Transcript.Update
public meta import NativeRustcVmArm.Spec.Top
public meta import NativeRustcVmArm.Spec.Transcript

/-!
# `verify` on AArch64

**`verify_spec`**: rustc's `verify`, placed anywhere in the program, meets its contract
(`VerifyPre`, `VerifyPost`) given those of `seed`, `memcpy`, `memset` and `verify_execution`.
The 1072-byte frame holds the `TState` at SP + 8. `b0` seeds temporary lanes from the IV; `b1`
and `b2` copy them into the sponge and zero its counters and tag; `b3` installs the proof
slice and initializes the roots. The call runs the walk on this state. `b4` returns X0
when no proof byte remains, else `0`, the verdict of `Model.verifyProgram`.
-/

namespace NativeRustcVmArm.Top.Verify

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.Verify NativeVm.Model
open NativeRustcVm (wordsOf wordOf WordsAt WordAt BytesAt Region)
open NativeRustcVm.Transcript (SpongeAt TStateAt Footprint SliceAt InArea off off_off tstateBytes)
open NativeRustcVm.Top (workAreaBytes)

@[expose] public section

/-- The frame's base. The transcript starts eight bytes above it. -/
abbrev fr (m0 : MachineData) : BitVec 64 := m0.regs.SP.toBitVec - BitVec.ofNat 64 1072

/-- The public input's words at the entry. -/
def pubOf (m0 : MachineData) : Vector UInt64 4 :=
  Vector.ofFn fun i ↦ wordOf m0.dmem (m0.regs.X2.toBitVec + BitVec.ofNat 64 (8 * i.val))

/-- The program at the entry. -/
abbrev progE (m0 : MachineData) : NativeVm.Model.Program := progOf m0 m0.regs.X0 m0.regs.X1

/-- The transcript's first state: the seed's sponge, the proof's bytes, no root. -/
def start (p : NativeVm.Model.Program) (P : Vector UInt64 4) (bytes : List UInt8) : TState :=
  ⟨⟨seed p.iv P, #[], none⟩, bytes, #[]⟩

/-- The walk's run from the first state. -/
def run (m0 : MachineData) (bytes : List UInt8) : Option (Unit × TState) :=
  (verifyExecution (progE m0) (pubOf m0)).run (start (progE m0) (pubOf m0) bytes)

end

public section

theorem verifyStack_eq : verifyStack = 19200 := rfl
theorem verifyExecutionStack_eq : verifyExecutionStack = 18128 := rfl
theorem workAreaBytes_eq : workAreaBytes = 801568 := by
  rw [workAreaBytes, NativeVm.Entry.workWords_val]

set_option maxRecDepth 4000 in
theorem rc_apart {r S : Nat} (h1 : r + 192 ≤ S - 19200 ∨ S ≤ r) (h2 : 19200 ≤ S) :
    r + 192 ≤ S - 1712 ∨ S - 1712 + 640 ≤ r := by omega

theorem slotsIn : SlotsIn slots 992 1072 := by simp [SlotsIn, slots]

theorem wordsAt_pubOf {m0 : MachineData} (h : Mapped m0.dmem m0.regs.X2.toBitVec 32) :
    WordsAt m0.dmem m0.regs.X2.toBitVec (pubOf m0).toList := by
  refine NativeRustcVm.wordsAt_iff.mpr fun i hi ↦ ?_
  have hi4 : i < 4 := by simpa using hi
  simp only [pubOf, Vector.toList_ofFn, List.getElem_ofFn]
  exact NativeRustcVm.wordAt_of_mapped (NativeRustcVm.Mapped.sub h (by omega))

theorem pubOf_eq {m0 : MachineData} {P : Vector UInt64 4}
    (h : WordsAt m0.dmem m0.regs.X2.toBitVec P.toList) : P = pubOf m0 := by
  apply Vector.ext
  intro i hi
  have hw := NativeRustcVm.WordsAt.getElem h (i := i) (by simpa using hi)
  simp only [pubOf, Vector.getElem_ofFn]
  rw [NativeRustcVm.wordOf_of_wordAt hw]
  simp

/-- The IV of a program read in place: its first four words. -/
theorem iv_progOf (m : MachineData) (p n : UInt64) (hn : 4 ≤ n.toNat) :
    (progOf m p n).iv.toList = wordsOf m.dmem p.toBitVec 4 := by
  have hl : (wordsOf m.dmem p.toBitVec n.toNat).length = n.toNat := by simp [wordsOf]
  have g : ∀ i < 4, (progOf m p n).words.getD i 0 =
      wordOf m.dmem (p.toBitVec + BitVec.ofNat 64 (8 * i)) := fun i hi ↦ by
    simp only [progOf, Array.getD_eq_getD_getElem?, List.getElem?_toArray]
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some, NativeRustcVm.getElem_wordsOf]
  simp only [Program.iv, Vector.toList_mk, g 0 (by native_decide), g 1 (by native_decide),
    g 2 (by native_decide), g 3 (by native_decide)]
  simp [wordsOf, List.range_succ]

end

/-- `VerifyPre`'s addresses as numbers. -/
public structure Geo [Labels] (a : Region) (m0 : MachineData) : Prop where
  s : 19200 ≤ m0.regs.SP.toBitVec.toNat
  al : m0.regs.SP.toBitVec.toNat % 16 = 0
  sb : (m0.regs.SP.toBitVec - BitVec.ofNat 64 verifyStack).toNat = m0.regs.SP.toBitVec.toNat - 19200
  F : (fr m0).toNat = m0.regs.SP.toBitVec.toNat - 1072
  aS : a.addr.toNat + a.size ≤ m0.regs.SP.toBitVec.toNat - 19200 ∨
    m0.regs.SP.toBitVec.toNat ≤ a.addr.toNat
  aN : a.addr.toNat + a.size ≤ 2 ^ 64
  pS : m0.regs.X2.toBitVec.toNat + 32 ≤ m0.regs.SP.toBitVec.toNat - 19200 ∨
    m0.regs.SP.toBitVec.toNat ≤ m0.regs.X2.toBitVec.toNat
  pN : m0.regs.X2.toBitVec.toNat + 32 ≤ 2 ^ 64
  wS : m0.regs.X5.toBitVec.toNat + 801568 ≤ m0.regs.SP.toBitVec.toNat - 19200 ∨
    m0.regs.SP.toBitVec.toNat ≤ m0.regs.X5.toBitVec.toNat
  wN : m0.regs.X5.toBitVec.toNat + 801568 ≤ 2 ^ 64
  gS : m0.regs.X0.toBitVec.toNat + 8 * m0.regs.X1.toNat ≤ m0.regs.SP.toBitVec.toNat - 19200 ∨
    m0.regs.SP.toBitVec.toNat ≤ m0.regs.X0.toBitVec.toNat
  gN : m0.regs.X0.toBitVec.toNat + 8 * m0.regs.X1.toNat ≤ 2 ^ 64
  ap : a.addr.toNat + a.size ≤ m0.regs.X2.toBitVec.toNat ∨
    m0.regs.X2.toBitVec.toNat + 32 ≤ a.addr.toNat
  aw : a.addr.toNat + a.size ≤ m0.regs.X5.toBitVec.toNat ∨
    m0.regs.X5.toBitVec.toNat + 801568 ≤ a.addr.toNat
  pw : m0.regs.X2.toBitVec.toNat + 32 ≤ m0.regs.X5.toBitVec.toNat ∨
    m0.regs.X5.toBitVec.toNat + 801568 ≤ m0.regs.X2.toBitVec.toNat
  wg : m0.regs.X5.toBitVec.toNat + 801568 ≤ m0.regs.X0.toBitVec.toNat ∨
    m0.regs.X0.toBitVec.toNat + 8 * m0.regs.X1.toNat ≤ m0.regs.X5.toBitVec.toNat
  rcS : rcAddr.toNat + 192 ≤ m0.regs.SP.toBitVec.toNat - 19200 ∨
    m0.regs.SP.toBitVec.toNat ≤ rcAddr.toNat
  rcN : rcAddr.toNat + 192 ≤ 2 ^ 64
  hdr : 5 ≤ m0.regs.X1.toNat

public section

theorem geo_of [Labels] {a : Region} {bytes : List UInt8} {m0 : MachineData}
    (hpre : VerifyPre a bytes m0) : Geo a m0 := by
  obtain ⟨hst, hrod, hhdr, hn32, hq0, hlen, hbytes, hinA, hend, ⟨-, haN⟩, ⟨-, hpN⟩,
    ⟨-, hpubN⟩, ⟨-, hwN⟩, hdis, hdis', -⟩ := hpre
  have hS := verifyStack_eq
  have hsl := m0.regs.SP.toBitVec.isLt
  have hs : 19200 ≤ m0.regs.SP.toBitVec.toNat := by have := hst.2.1; rw [hS] at this; exact this
  have hsb : (stackBelow m0 verifyStack).toNat = m0.regs.SP.toBitVec.toNat - 19200 :=
    toNat_subAddr (by rw [hS]; omega)
  have hrc := hrod.rcAt
  have hrcN := hrc.2.1
  have hrcA := hrc.2.2
  unfold NativeRustcArm.Apart at hrcA
  unfold NativeRustcArm.NoWrap at hrcN
  rw [hsb, hS] at hrcA
  simp only [NativeRustcVm.disjoint_cons_iff, List.forall_mem_cons, List.mem_nil_iff,
    false_implies, implies_true, NativeRustcVm.disjoint_nil, and_true, NativeRustcVm.Apart, stackR,
    hS] at hdis hdis'
  have hsb' : (stackBelow m0 19200).toNat = m0.regs.SP.toBitVec.toNat - 19200 := by
    rw [← hS]; exact hsb
  rw [hsb'] at hdis hdis'
  obtain ⟨⟨hSa, hSpub, hSw⟩, ⟨hapub, haw⟩, hpubw⟩ := hdis
  obtain ⟨⟨-, hSp⟩, hwp⟩ := hdis'
  rw [workAreaBytes_eq] at hSw haw hpubw hwp hwN
  have haN' : a.addr.toNat + a.size ≤ 2 ^ 64 := haN
  have hpN' : m0.regs.X0.toBitVec.toNat + 8 * m0.regs.X1.toNat ≤ 2 ^ 64 := hpN
  have hpubN' : m0.regs.X2.toBitVec.toNat + 32 ≤ 2 ^ 64 := hpubN
  have hwN' : m0.regs.X5.toBitVec.toNat + 801568 ≤ 2 ^ 64 := hwN
  exact ⟨hs, hst.1, hsb, toNat_subAddr (by omega), by omega, haN', by omega, hpubN', by omega,
    hwN', by omega, hpN', by omega, by omega, by omega, by omega, by omega, hrcN, hhdr⟩

end

public section
variable [Labels]

/-- After `seed`: the body of the frame, the arguments in the callee-saved registers, and the
seed's lanes in the temporary. -/
structure SA (m0 d : MachineData) : Prop where
  body : Body m0 1072 slots (InStack m0 19200) d
  x19 : d.regs.X19 = m0.regs.X5
  x20 : d.regs.X20 = m0.regs.X2
  x21 : d.regs.X21 = m0.regs.X0
  x22 : d.regs.X22 = m0.regs.X1
  x23 : d.regs.X23 = m0.regs.X4
  x24 : d.regs.X24 = m0.regs.X3
  seed : WordsAt d.dmem (off (fr m0) 768) (seed (progE m0).iv (pubOf m0)).toList

/-- After `verify_execution`: the body of the frame, the memory changed only in the stack and the
working area, the walk's success in X0, its last state in the `TState`. -/
structure SB (a : Region) (bytes : List UInt8) (m0 d : MachineData) : Prop where
  body : Body m0 1072 slots (fun q ↦ InStack m0 19200 q ∨ InRange m0.regs.X5.toBitVec 801568 q) d
  ok : d.regs.X0 = okWord (run m0 bytes).isSome
  next : NextAt d.dmem (off (fr m0) 8) a (run m0 bytes)

end

public section

variable [Host] {k : Nat}

theorem hb0 (hp : Placed code k) : b0.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.Verify.b0Offset) :=
  b0_in_code.trans hp.1 (by simp [b0])
theorem hb1 (hp : Placed code k) : b1.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.Verify.b1Offset) :=
  b1_in_code.trans hp.1 (by simp [b1])
theorem hb2 (hp : Placed code k) : b2.IsInfixAt Host.prog (k + NativeRustcVmArm.Vm.Verify.b2Offset) :=
  b2_in_code.trans hp.1 (by simp [b2])
theorem hb3 (hp : Placed code k) : b3.IsInfixAt Host.prog (k + b3Offset) :=
  b3_in_code.trans hp.1 (by simp [b3])
theorem hb4 (hp : Placed code k) : b4.IsInfixAt Host.prog (k + b4Offset) :=
  b4_in_code.trans hp.1 (by simp [b4])

/-- **`verify` up to `seed`.** -/
theorem stageA (hp : Placed code k)
    (hseed : Spec (Labels.label NativeRustcVmArm.Vm.Seed.entryLabel) SeedPre SeedPost)
    {a : Region} {bytes : List UInt8} {m0 : MachineData} (hpre : VerifyPre a bytes m0) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + NativeRustcVmArm.Vm.Verify.b1Offset) ∧
      SA m0 st.data) ⟨m0, Host.addrOf (k + NativeRustcVmArm.Vm.Verify.b0Offset)⟩ := by
  have g := geo_of hpre
  have gs := g.s
  have gal := g.al
  have hss : seedStack = 640 := rfl
  obtain ⟨hst, hrod, -, -, -, -, -, -, -, -, ⟨hpM, -⟩, ⟨hpubM, -⟩, -, -, -, -⟩ := hpre
  have hsl := m0.regs.SP.toBitVec.isLt
  have hS := verifyStack_eq
  set F := fr m0 with hFdef
  have hF : F.toNat = m0.regs.SP.toBitVec.toNat - 1072 := g.F
  have hFm : Mapped m0.dmem F 1072 := by
    have hmap := hst.2.2
    exact Mapped.within hmap (by rw [g.sb]; omega) (by rw [g.sb]; omega) (by rw [g.sb, hF]; omega)
  have hpM32 : Mapped m0.dmem m0.regs.X0.toBitVec 32 := fun i hi ↦
    hpM i (by have := g.hdr; show i < 8 * m0.regs.X1.toNat; omega)
  have hpN32 : m0.regs.X0.toBitVec.toNat + 32 ≤ 2 ^ 64 := by have := g.gN; have := g.hdr; omega
  have hpF : F.toNat + 1072 ≤ m0.regs.X0.toBitVec.toNat ∨ m0.regs.X0.toBitVec.toNat + 32 ≤ F.toNat := by
    have := g.gS; have := g.hdr; omega
  -- `b0`: the prologue, the IV, `bl seed`.
  have hwf0 : (Env.ofMachine m0 [(F, 1072), (m0.regs.X0.toBitVec, 32)]).WF :=
    Env.wf_of ⟨⟨hFm, show F.toNat + 1072 ≤ 2 ^ 64 by omega⟩, ⟨hpM32, hpN32⟩, trivial⟩
      (List.pairwise_pair.mpr hpF)
  have hm0 : Match (Env.ofMachine m0 [(F, 1072), (m0.regs.X0.toBitVec, 32)]) entryS m0 :=
    match_ofMachine ⟨rfl, fun _ ↦ show F.toNat % 16 = 0 by have := g.al; omega, rfl,
      fun h ↦ absurd h (by native_decide), trivial⟩
      (show m0.regs.SP.toBitVec = F + BitVec.ofInt 64 1072 by
        rw [show BitVec.ofInt 64 1072 = BitVec.ofNat 64 1072 from rfl, hFdef, BitVec.sub_add_cancel])
      ⟨show (m0.regs.getXReg .X0).toBitVec = m0.regs.X0.toBitVec + BitVec.ofInt 64 0 by
        show m0.regs.X0.toBitVec = _; simp, trivial⟩
      trivial trivial trivial
  refine exec_then (hb0 hp) run_b0 hwf0 hm0 fun st1 hm1 hpc1 ↦ ?_
  have hb0m := b0_mem
  rw [after_eq run_b0] at hb0m
  have hw1 : ∀ q, Written (Env.ofMachine m0 [(F, 1072), (m0.regs.X0.toBitVec, 32)]) (after b0 entryS) q →
      F.toNat + 736 ≤ q.toNat ∧ q.toNat < F.toNat + 1072 := by
    intro q hq
    rw [after_eq run_b0] at hq
    exact written_sub (r := 0) rfl hb0m hq
  have hB1 : Body m0 1072 slots (InStack m0 19200) st1.data := by
    refine ⟨?_, fun p hp ↦ ?_, fun r hr hn ↦ ?_, fun q hq ↦ ?_, hm1.kept hwf0⟩
    · rw [hm1.sp]; show F + BitVec.ofInt 64 0 = F; simp
    · have hw := b0_slots p hp
      rw [after_eq run_b0] at hw
      have hsl' := slotsIn p hp
      exact hm1.bytesAt_write (r := 0) (b := F) (sz := 1072) rfl (by omega) hw
    · have hr' : r ∈ [XReg.X26, .X27, .X28] := by
        cases r <;> simp_all [calleeSaved, slots]
      have h := b0_regs r hr'
      rw [after_eq run_b0] at h
      exact UInt64.toBitVec_inj.mp (hm1.regs r _ h)
    · refine hm1.get?_mem0 hwf0 fun hw ↦ hq ?_
      have := hw1 q (by rw [after_eq run_b0]; exact hw)
      unfold InStack
      omega
  have hsame1 : SameOutside m0.dmem st1.data.dmem
      (fun q ↦ F.toNat + 736 ≤ q.toNat ∧ q.toNat < F.toNat + 1072) := fun q hq ↦
    hm1.get?_mem0 hwf0 fun hw ↦ hq (hw1 q (by rw [after_eq run_b0]; exact hw))
  have hiv1 : WordsAt st1.data.dmem (F + BitVec.ofNat 64 736) (progE m0).iv.toList := by
    have hw4 := NativeRustcVm.wordsAt_of_mapped (n := 4) hpM32
    rw [← iv_progOf m0 m0.regs.X0 m0.regs.X1 (by have := g.hdr; omega)] at hw4
    refine NativeRustcVm.wordsAt_iff.mpr fun q hq ↦ ?_
    have hq4 : q < 4 := by simpa using hq
    have hw := b0_words q hq4
    rw [after_eq run_b0] at hw
    have h := hm1.bytesAt_write (r := 0) (o := 736 + 8 * q) (n := 8) (b := F) (sz := 1072) rfl
      (by omega) hw
    have hl : (Sym.load 1 (8 * q) 8).eval (Env.ofMachine m0 [(F, 1072), (m0.regs.X0.toBitVec, 32)]) =
        (progE m0).iv.toList[q].toBitVec :=
      load_wordAt (hw4.getElem hq)
    rw [hl, ← wordBytes_byteOf, ← addr_add] at h
    exact h
  obtain ⟨a0, a1, a2, a19, a20, a21, a22, a23, a24⟩ := b0_args
  rw [after_eq run_b0] at a0 a1 a2 a19 a20 a21 a22 a23 a24
  have hX0 : st1.data.regs.X0.toBitVec = off F 768 := by
    have h := hm1.regs .X0 _ a0
    refine h.trans ?_
    rfl
  have hX1 : st1.data.regs.X1.toBitVec = F + BitVec.ofNat 64 736 := by
    have h := hm1.regs .X1 _ a1
    refine h.trans ?_
    show F + BitVec.ofInt 64 736 = _; rfl
  have hX2 : st1.data.regs.X2 = m0.regs.X2 := UInt64.toBitVec_inj.mp (hm1.regs .X2 _ a2)
  have hsp1 : st1.data.regs.SP.toBitVec = F := hB1.sp
  have hsbs : (stackBelow st1.data seedStack).toNat = m0.regs.SP.toBitVec.toNat - 1712 := by
    show (st1.data.regs.SP.toBitVec - BitVec.ofNat 64 640).toNat = _
    rw [hsp1, toNat_subAddr (by rw [hF]; have := g.s; omega), hF]; omega
  have hpub1 : WordsAt st1.data.dmem m0.regs.X2.toBitVec (pubOf m0).toList := by
    refine wordsAt_keep (wordsAt_pubOf hpubM) hsame1 (by simpa using g.pN) fun q hq ↦ ?_
    have := g.pS; have := g.s; simp only [Vector.length_toList]; omega
  have hrc := hrod.rcAt
  have hpre1 : SeedPre st1.data := by
    unfold SeedPre
    simp only [hX0, hX1, hX2, NativeRustcVm.Region.Ok]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨Mapped.kept hpubM hB1.kept, g.pN⟩, ⟨?_, ?_⟩,
      List.pairwise_pair.mpr ?_, List.pairwise_pair.mpr ?_, List.pairwise_pair.mpr ?_⟩
    · show st1.data.regs.SP.toBitVec.toNat % 16 = 0
      rw [hsp1, hF]; have := g.al; omega
    · show 640 ≤ st1.data.regs.SP.toBitVec.toNat
      rw [hsp1, hF]; have := g.s; omega
    · exact (Field.StackOk.mono (Transcript.StackOk.call (F := 1072) hst hB1.kept
        (by rw [hS]; native_decide) rfl (by
          show st1.data.regs.SP.toBitVec.toNat = m0.regs.SP.toBitVec.toNat - 1072
          rw [hsp1, hF])) (by rw [hS]; native_decide)).2.2
    · have hl : LeanVM.Parameters.keccakRC.length = 24 := rfl
      exact wordsAt_keep hrc.1 hsame1 (by have := g.rcN; rw [hl]; omega) fun q hq ↦ by
        have := g.rcS; have := g.s; rw [hl]; omega
    · exact hrc.2.1
    · have h1 := g.rcS
      have h2 := g.s
      unfold NativeRustcArm.Apart
      rw [hsbs, hss]
      exact rc_apart h1 h2
    · exact Mapped.kept (Mapped.within hFm (by omega) (by rw [toNat_addr (by omega), hF]; omega)
        (by rw [toNat_addr (by omega), hF]; omega)) hB1.kept
    · show (F + BitVec.ofNat 64 736).toNat + 32 ≤ 2 ^ 64
      rw [toNat_addr (by omega)]; omega
    · exact Mapped.kept (Mapped.within hFm (by omega) (by rw [toNat_addr (by omega)]; omega) (by rw [toNat_addr (by omega)]; omega)) hB1.kept
    · show (off F 768).toNat + 200 ≤ 2 ^ 64
      rw [toNat_addr (by omega)]; omega
    · show NativeRustcVm.Apart _ _ _ _
      unfold NativeRustcVm.Apart
      simp only [stackR, hsbs, toNat_addr (show F.toNat + 736 < 2 ^ 64 by omega), hF]
      show _ ∨ _; omega
    · show NativeRustcVm.Apart _ _ _ _
      unfold NativeRustcVm.Apart
      simp only [stackR, hsbs]
      show _ ∨ _; have := g.pS; have := g.s; omega
    · show NativeRustcVm.Apart _ _ _ _
      unfold NativeRustcVm.Apart
      simp only [stackR, hsbs, toNat_addr (show F.toNat + 768 < 2 ^ 64 by omega), hF]
      show _ ∨ _; omega
  refine call_then hpc1 hseed hpre1 fun st2 hpc2 hpost2 ↦ ?_
  obtain ⟨hout2, hs2, hsv2⟩ := hpost2
  simp only [hX0, hX1, hX2] at hout2 hs2
  have hB2 : Body m0 1072 slots (InStack m0 19200) st2.data := by
    refine hB1.call slotsIn (by show 1072 ≤ m0.regs.SP.toBitVec.toNat; have := g.s; omega) hs2 hsv2
      fun q hq ↦ ?_
    rcases hq with hq | hq
    · rw [NativeRustcVm.inRange_iff (by unfold NativeRustcVm.NoWrap; rw [toNat_addr (by omega)]; omega), toNat_addr (by omega)] at hq
      unfold InStack; have := g.s; omega
    · change NativeRustcVm.InRange (stackBelow st1.data seedStack) seedStack q at hq
      rw [NativeRustcVm.inRange_iff (by unfold NativeRustcVm.NoWrap; rw [hsbs]; omega), hsbs] at hq
      unfold InStack; have := g.s; omega
  have hseed2 := hout2 _ _ hiv1 hpub1
  rw [show k + NativeRustcVmArm.Vm.Verify.b0Offset + b0.length = k + NativeRustcVmArm.Vm.Verify.b1Offset from by rw [Nat.add_assoc, NativeRustcVmArm.Vm.Verify.b0_next]] at hpc2
  refine .done _ ⟨hpc2, hB2, ?_, ?_, ?_, ?_, ?_, ?_, hseed2⟩
  · exact (hsv2.1 .X19 rfl).trans (UInt64.toBitVec_inj.mp (hm1.regs .X19 _ a19))
  · exact (hsv2.1 .X20 rfl).trans (UInt64.toBitVec_inj.mp (hm1.regs .X20 _ a20))
  · refine (hsv2.1 .X21 rfl).trans (UInt64.toBitVec_inj.mp ((hm1.regs .X21 _ a21).trans ?_))
    show m0.regs.X0.toBitVec + BitVec.ofInt 64 0 = _; simp
  · exact (hsv2.1 .X22 rfl).trans (UInt64.toBitVec_inj.mp (hm1.regs .X22 _ a22))
  · exact (hsv2.1 .X23 rfl).trans (UInt64.toBitVec_inj.mp (hm1.regs .X23 _ a23))
  · exact (hsv2.1 .X24 rfl).trans (UInt64.toBitVec_inj.mp (hm1.regs .X24 _ a24))

private def argRegs : List XReg := [.X19, .X20, .X21, .X22, .X23, .X24]

omit [Host] in
private theorem mem_argRegs (r : XReg) : r ∈ argRegs ↔
    r = .X19 ∨ r = .X20 ∨ r = .X21 ∨ r = .X22 ∨ r = .X23 ∨ r = .X24 := by
  simp [argRegs]

omit [Host] in
private theorem copyArgs [Labels] {env : Env} {S S' : SState} {d d' : MachineData}
    (hm : Match env S d) (hm' : Match env S' d')
    (hk : ∀ r ∈ argRegs, S.reg r = some (.reg r) ∧ S'.reg r = some (.reg r)) :
    ∀ r ∈ argRegs, d'.regs.getXReg r = d.regs.getXReg r :=
  fun r hr ↦ Match.reg_eq hm hm' (hk r hr).1 (hk r hr).2

omit [Host] in
private theorem savedArgs {d d' : MachineData} (h : Saved d d') :
    ∀ r ∈ argRegs, d'.regs.getXReg r = d.regs.getXReg r :=
  fun r hr ↦ h.1 r (by cases r <;> simp_all [argRegs, calleeSaved])

omit [Host] in
private theorem protectedAcrossCopy (r : XReg) (hr : calleeSaved r = true)
    (hn : r ∉ slots.map (·.2)) : r ∈ calleeRegs.filter (· != .X25) := by
  cases r <;> simp [calleeSaved, slots] at hr hn
  all_goals exact List.mem_filter.mpr ⟨mem_calleeRegs rfl, rfl⟩

set_option maxHeartbeats 600000 in
/-- The frame's two memory calls initialize the sponge at SP + 8. -/
private theorem stageSponge (hp : Placed code k)
    (hmemcpy : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hmemset : Spec (Labels.label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    {a : Region} {bytes : List UInt8} {m0 : MachineData} (hpre : VerifyPre a bytes m0)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b1Offset)) (hSA : SA m0 st.data) :
    Eventually (step1 Host.exe) (fun u ↦ u.pc = Host.addrOf (k + b3Offset) ∧
      Body m0 1072 slots (InStack m0 19200) u.data ∧
      (∀ r ∈ argRegs, u.data.regs.getXReg r = st.data.regs.getXReg r) ∧
      SpongeAt u.data.dmem (off (fr m0) 8) (start (progE m0) (pubOf m0) bytes).sponge) st := by
  have g := geo_of hpre
  have hs := g.s
  have hal := g.al
  have hsl := m0.regs.SP.toBitVec.isLt
  let F := fr m0
  have hF : F.toNat = m0.regs.SP.toBitVec.toNat - 1072 := g.F
  have hFle : 1072 ≤ m0.regs.SP.toBitVec.toNat := by omega
  have hFs : F.toNat + 1072 ≤ 2 ^ 64 := by omega
  have hFm : Mapped m0.dmem F 1072 :=
    Mapped.within hpre.1.2.2 (by rw [g.sb, verifyStack_eq]; omega)
      (by rw [g.sb]; omega) (by rw [g.sb, verifyStack_eq]; omega)
  have hoff {o : Nat} (ho : o < 1072) : (off F o).toNat = F.toNat + o := toNat_addr (by omega)
  have hmap {d : MachineData} (h : Body m0 1072 slots (InStack m0 19200) d)
      {o n : Nat} (ho : o < 1072) (hn : o + n ≤ 1072) : Mapped d.dmem (off F o) n :=
    Mapped.kept (Mapped.within hFm hFs (by rw [hoff ho]; omega) (by rw [hoff ho]; omega)) h.kept
  let env (d : MachineData) := Env.ofMachine d [(F, 1072)]
  have hwf {d : MachineData} (h : Body m0 1072 slots (InStack m0 19200) d) : (env d).WF :=
    Env.wf_of ⟨⟨Mapped.kept hFm h.kept, hFs⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hmatch {d : MachineData} (h : Body m0 1072 slots (InStack m0 19200) d)
      {known : List (XReg × Sym)} (hr : AllOf (fun p ↦
        (d.regs.getXReg p.1).toBitVec = p.2.eval (env d)) known) :
      Match (env d) (init [(1072, true)] (.ptr 0 0) known) d :=
    match_ofMachine ⟨rfl, fun _ ↦ show F.toNat % 16 = 0 by omega, trivial⟩
      (show d.regs.SP.toBitVec = F + 0#64 by rw [h.sp, BitVec.add_zero]) hr trivial trivial trivial
  have hwrite {d : MachineData} {S : SState} {lo hi : Nat}
      (hh : hi ≤ 992) (hmem : ∀ w ∈ S.mem, w.r = 0 ∧ lo ≤ w.off ∧ w.off + w.n ≤ hi)
      {q : BitVec 64} (hq : Written (env d) S q) :
      InStack m0 19200 q ∧ (q.toNat < m0.regs.SP.toBitVec.toNat - 1072 + 992 ∨
        m0.regs.SP.toBitVec.toNat ≤ q.toNat) := by
    have hn := written_sub (r := 0) rfl hmem hq
    change F.toNat + lo ≤ q.toNat ∧ q.toNat < F.toNat + hi at hn
    unfold InStack
    omega
  have hcalled {d d' : MachineData} (h : Body m0 1072 slots (InStack m0 19200) d)
      (sv : Saved d d') {o n : Nat} (ho : o < 1072) (hn : o + n ≤ 992)
      (hch : SameOutside d.dmem d'.dmem (InRange (off F o) n)) :
      Body m0 1072 slots (InStack m0 19200) d' := by
    refine h.call slotsIn hFle hch sv fun q hq ↦ ?_
    rw [inRange_nat (by rw [hoff ho]; omega), hoff ho] at hq
    unfold InStack
    omega
  -- The copy includes the 25 lanes and three padding words. Only the lanes are read logically.
  have hm := hmatch hSA.body (known := []) trivial
  refine exec_at (hb1 hp) run_b1 (hwf hSA.body) hpc hm fun c1 hm1 hpc1 ↦ ?_
  have hB1 := hSA.body.block' slotsIn hFle hm hm1 (hwf hSA.body) rfl
    (after_eq run_b1 ▸ b1_keeps) protectedAcrossCopy
    (fun q hq ↦ hwrite (by native_decide) (after_eq run_b1 ▸ b1_mem) hq)
  have hreg1 := copyArgs hm hm1 (by
    intro r hr
    rcases (mem_argRegs r).mp hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩)
  have r10 : c1.data.regs.X0.toBitVec = off F 8 := hm1.regs .X0 (.ptr 0 8) rfl
  have r11 : c1.data.regs.X1.toBitVec = off F 768 := hm1.regs .X1 (.ptr 0 768) rfl
  have r12 : c1.data.regs.X2.toNat = 224 := congrArg BitVec.toNat (hm1.regs .X2 (.lit 224) rfl)
  have r125 : c1.data.regs.X25.toBitVec = off F 8 := hm1.regs .X25 (.ptr 0 8) rfl
  have hcp : MemcpyPre c1.data := by
    unfold MemcpyPre NoWrap Apart
    simp only [r10, r11, r12, hoff (o := 8) (by native_decide), hoff (o := 768) (by native_decide)]
    exact ⟨hmap hB1 (by native_decide) (by native_decide), hmap hB1 (by native_decide) (by native_decide),
      by omega, by omega, Or.inl (by omega)⟩
  let lanes := (seed (progE m0).iv (pubOf m0)).toList
  have hLen : lanes.length = 25 := Vector.length_toList
  have hSource : WordsAt c1.data.dmem (off F 768) lanes :=
    wordsAt_keep hSA.seed (hm1.sameOutside (hwf hSA.body)) (by rw [hoff (by native_decide), hLen]; omega)
      (fun q hq ↦ by
        have hn := written_sub (r := 0) rfl (after_eq run_b1 ▸ b1_mem) hq
        change F.toNat + 968 ≤ q.toNat ∧ q.toNat < F.toNat + 992 at hn
        rw [hoff (by native_decide), hLen]
        omega)
  refine call_then hpc1 hmemcpy hcp fun c2 hpc2 ⟨_, hcopied, hch2, hsv2⟩ ↦ ?_
  rw [r10, r11, r12] at hcopied
  rw [r10, r12] at hch2
  have hB2 := hcalled hB1 hsv2 (by native_decide) (by native_decide) hch2
  have hL2 : WordsAt c2.data.dmem (off F 8) lanes := by
    intro i hi
    have hi200 : i < 200 := by
      rw [NativeRustcVm.length_wordsBytes, hLen] at hi
      exact hi
    have h := hcopied i (by simp [NativeRustcArm.bytesOf]; omega)
    simp only [NativeRustcArm.bytesOf, List.getElem_map, List.getElem_range] at h
    rw [hSource i hi] at h
    exact h
  have hpcB2 : c2.pc = Host.addrOf (k + b2Offset) := hpc2.trans (by rw [Nat.add_assoc, b1_next])
  have hm2 := hmatch hB2 (known := [(.X25, .ptr 0 8)])
    ⟨congrArg UInt64.toBitVec (hsv2.1 .X25 rfl) |>.trans r125, trivial⟩
  refine exec_at (hb2 hp) run_b2 (hwf hB2) hpcB2 hm2 fun c3 hm3 hpc3 ↦ ?_
  have hB3 := hB2.block slotsIn hFle hm2 hm3 (hwf hB2) rfl (after_eq run_b2 ▸ b2_keeps)
    (fun q hq ↦ hwrite (by native_decide) (after_eq run_b2 ▸ b2_mem) hq)
  have hreg3 := copyArgs hm2 hm3 (by
    intro r hr
    rcases (mem_argRegs r).mp hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩)
  have r30 : c3.data.regs.X0.toBitVec = off F 240 := hm3.regs .X0 (.ptr 0 240) rfl
  have r31 : c3.data.regs.X1 = 0 := UInt64.toBitVec_inj.mp (hm3.regs .X1 (.lit 0) rfl)
  have r32 : c3.data.regs.X2.toNat = 112 := congrArg BitVec.toNat (hm3.regs .X2 (.lit 112) rfl)
  have hzero : MemsetPre c3.data := by
    unfold MemsetPre NoWrap
    simp only [r30, r32, hoff (o := 240) (by native_decide)]
    exact ⟨hmap hB3 (by native_decide) (by native_decide), by omega⟩
  have hL3 : WordsAt c3.data.dmem (off F 8) lanes :=
    wordsAt_keep hL2 (hm3.sameOutside (hwf hB2)) (by rw [hoff (by native_decide), hLen]; omega)
      (fun q hq ↦ by
        have hn := written_sub (r := 0) rfl (after_eq run_b2 ▸ b2_mem) hq
        change F.toNat + 232 ≤ q.toNat ∧ q.toNat < F.toNat + 240 at hn
        rw [hoff (by native_decide), hLen]
        omega)
  refine call_then hpc3 hmemset hzero fun c4 hpc4 ⟨_, hzeroed, hch4, hsv4⟩ ↦ ?_
  rw [r30, r31, r32] at hzeroed
  rw [r30, r32] at hch4
  have hB4 := hcalled hB3 hsv4 (by native_decide) (by native_decide) hch4
  refine .done _ ⟨hpc4.trans (by rw [Nat.add_assoc, b2_next]), hB4,
    fun r hr ↦ (savedArgs hsv4 r hr).trans
      ((hreg3 r hr).trans ((savedArgs hsv2 r hr).trans (hreg1 r hr))), ?_⟩
  have hL4 := wordsAt_keep hL3 hch4 (by rw [hoff (by native_decide), hLen]; omega) fun q hq ↦ by
    rw [inRange_nat (by rw [hoff (by native_decide)]; omega), hoff (by native_decide)] at hq
    rw [hoff (by native_decide), hLen]
    omega
  have hZ := wordsAt_zeros 14 hzeroed
  have hn := hZ.getElem (i := 12) (by native_decide)
  have hg := hZ.getElem (i := 13) (by native_decide)
  have hN : WordAt c4.data.dmem (off (off F 8) 328) 0 := by
    change WordAt c4.data.dmem (off (off F 240) (8 * 12)) 0 at hn
    rw [off_off] at hn ⊢
    exact hn
  have hG : WordAt c4.data.dmem (off (off F 8) 336) 0 := by
    change WordAt c4.data.dmem (off (off F 240) (8 * 13)) 0 at hg
    rw [off_off] at hg ⊢
    exact hg
  exact ⟨hL4, Nat.zero_le _, hN, fun i h ↦ absurd h (Nat.not_lt_zero i), hG⟩

/-- A word `b3` writes: the frame's eight bytes at `o` hold `v`'s value. -/
private theorem word_b3 {st2 st3 : MachineData} {F : BitVec 64}
    (hm : Match (Env.ofMachine st2 [(F, 1072)]) (after b3 bodyS) st3) {o : Nat} {v : Sym}
    (ho : o + 8 ≤ 1072) (h : ∀ i < 8, findWrite 0 (o + i) (after b3 bodyS).mem = some (v, i)) :
    WordAt st3.dmem (F + BitVec.ofNat 64 o) (UInt64.ofBitVec (v.eval (Env.ofMachine st2 [(F, 1072)]))) := by
  have hb := hm.bytesAt_write (r := 0) (o := o) (n := 8) (b := F) (sz := 1072) rfl ho h
  have e := wordBytes_byteOf (UInt64.ofBitVec (v.eval (Env.ofMachine st2 [(F, 1072)])))
  unfold WordAt
  rw [e]
  exact hb

set_option maxHeartbeats 1000000 in
/-- `b3` completes the transcript with the proof slice and empty roots, then calls the walk. -/
private theorem stageB (hp : Placed code k)
    (hve : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.VerifyExecution.entryLabel)
      (VerifyExecutionPre a s) (VerifyExecutionPost a s))
    {a : Region} {bytes : List UInt8} {m0 : MachineData} (hpre : VerifyPre a bytes m0)
    {dSeed : MachineData} (hSA : SA m0 dSeed)
    {st2 : MachineState} (hpc2 : st2.pc = Host.addrOf (k + b3Offset))
    (hB2 : Body m0 1072 slots (InStack m0 19200) st2.data)
    (hregs : ∀ r ∈ argRegs, st2.data.regs.getXReg r = dSeed.regs.getXReg r)
    (hSp2 : SpongeAt st2.data.dmem (off (fr m0) 8) (start (progE m0) (pubOf m0) bytes).sponge) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b4Offset) ∧
      SB a bytes m0 st.data) st2 := by
  obtain ⟨d2, pc2⟩ := st2
  dsimp only at hpc2 hregs hB2 hSp2
  have g := geo_of hpre
  have gs := g.s
  have gal := g.al
  have gsb := g.sb
  obtain ⟨hst, hrod, hhdr, hn32, hq0, hlen, hbytes, hinA, hend, ⟨haM, -⟩, ⟨hpM, -⟩,
    ⟨hpubM, -⟩, ⟨hwM, -⟩, -, -, hapR⟩ := hpre
  have hsl := m0.regs.SP.toBitVec.isLt
  have hS := verifyStack_eq
  have hVE := verifyExecutionStack_eq
  have hwab := workAreaBytes_eq
  set F := fr m0 with hFdef
  have hF : F.toNat = m0.regs.SP.toBitVec.toNat - 1072 := g.F
  have hFm : Mapped m0.dmem F 1072 :=
    Mapped.within hst.2.2 (by rw [gsb]; omega) (by rw [gsb]; omega) (by rw [gsb, hF]; omega)
  have ht : (off F 8).toNat = F.toNat + 8 := toNat_addr (by omega)
  have aS := g.aS
  have aN := g.aN
  have pS := g.pS
  have pN := g.pN
  have wS := g.wS
  have wN := g.wN
  have gS := g.gS
  have gN := g.gN
  have ap := g.ap
  have aw := g.aw
  have pw := g.pw
  have wg := g.wg
  have hdr := g.hdr
  have x19 : d2.regs.X19 = m0.regs.X5 := (hregs .X19 (by simp [argRegs])).trans hSA.x19
  have x20 : d2.regs.X20 = m0.regs.X2 := (hregs .X20 (by simp [argRegs])).trans hSA.x20
  have x21 : d2.regs.X21 = m0.regs.X0 := (hregs .X21 (by simp [argRegs])).trans hSA.x21
  have x22 : d2.regs.X22 = m0.regs.X1 := (hregs .X22 (by simp [argRegs])).trans hSA.x22
  have x23 : d2.regs.X23 = m0.regs.X4 := (hregs .X23 (by simp [argRegs])).trans hSA.x23
  have x24 : d2.regs.X24 = m0.regs.X3 := (hregs .X24 (by simp [argRegs])).trans hSA.x24
  have hsp2 : d2.regs.SP.toBitVec = F := hB2.sp
  -- The remaining writes start immediately above the initialized sponge.
  have hwf2 : (Env.ofMachine d2 [(F, 1072)]).WF :=
    Env.wf_of ⟨⟨Mapped.kept hFm hB2.kept, show F.toNat + 1072 ≤ 2 ^ 64 by omega⟩, trivial⟩
      (List.pairwise_singleton _ _)
  have hm2 : Match (Env.ofMachine d2 [(F, 1072)]) bodyS d2 :=
    match_ofMachine ⟨rfl, fun _ ↦ show F.toNat % 16 = 0 by omega, trivial⟩
      (show d2.regs.SP.toBitVec = F + BitVec.ofInt 64 0 by rw [hsp2]; simp)
      trivial trivial trivial trivial
  refine exec_at (hb3 hp) run_b3 hwf2 hpc2 hm2 fun st3 hm3 hpc3 ↦ ?_
  have hw3 : ∀ q, Written (Env.ofMachine d2 [(F, 1072)]) (after b3 bodyS) q →
      F.toNat + 376 ≤ q.toNat ∧ q.toNat < F.toNat + 736 :=
    fun _ hq ↦ written_sub (r := 0) rfl b3_mem hq
  have hB3 : Body m0 1072 slots (InStack m0 19200) st3.data :=
    hB2.block slotsIn (by omega) hm2 hm3 hwf2 rfl (after_eq run_b3 ▸ b3_keeps)
      fun q hq ↦ by
        have := hw3 q (by rw [after_eq run_b3]; exact hq)
        unfold InStack; omega
  have hsp3 : st3.data.regs.SP.toBitVec = F := hB3.sp
  obtain ⟨a0, a1, a2, a3, a4⟩ := b3_args
  rw [after_eq run_b3] at a0 a1 a2 a3 a4
  have hX0 : st3.data.regs.X0.toBitVec = off F 8 := hm3.regs .X0 (.ptr 0 8) a0
  have hX1 : st3.data.regs.X1 = m0.regs.X0 := (UInt64.toBitVec_inj.mp (hm3.regs .X1 _ a1)).trans x21
  have hX2 : st3.data.regs.X2 = m0.regs.X1 := (UInt64.toBitVec_inj.mp (hm3.regs .X2 _ a2)).trans x22
  have hX3 : st3.data.regs.X3 = m0.regs.X2 := (UInt64.toBitVec_inj.mp (hm3.regs .X3 _ a3)).trans x20
  have hX4 : st3.data.regs.X4 = m0.regs.X5 := (UInt64.toBitVec_inj.mp (hm3.regs .X4 _ a4)).trans x19
  -- the first state
  have hbytes3 : NativeRustcVm.BytesAt st3.data.dmem m0.regs.X3.toBitVec bytes := by
    rcases Nat.eq_zero_or_pos bytes.length with h0 | h0
    · rw [List.length_eq_zero_iff.mp h0]; intro i hi; simp at hi
    · obtain ⟨hlo, hhi⟩ := hinA h0
      exact bytesAt_keep hbytes hB3.same (by omega) fun q hq ↦ by unfold InStack at hq; omega
  obtain ⟨z, w1, w2⟩ := b3_words
  have hz := word_b3 (after_eq run_b3 ▸ hm3) (by native_decide) z
  have hptr := word_b3 (after_eq run_b3 ▸ hm3) (by native_decide) w1
  have hlen' := word_b3 (after_eq run_b3 ▸ hm3) (by native_decide) w2
  have e24 : UInt64.ofBitVec ((Sym.reg .X24).eval (Env.ofMachine d2 [(F, 1072)])) =
      UInt64.ofBitVec m0.regs.X3.toBitVec := by
    show UInt64.ofBitVec d2.regs.X24.toBitVec = _; rw [x24]
  have e23 : UInt64.ofBitVec ((Sym.reg .X23).eval (Env.ofMachine d2 [(F, 1072)])) =
      bytes.length.toUInt64 := by
    show UInt64.ofBitVec d2.regs.X23.toBitVec = _
    rw [x23]
    apply UInt64.toNat.inj
    rw [UInt64.toNat_ofBitVec, Nat.toUInt64_eq, UInt64.toNat_ofNat', ← hlen,
      Nat.mod_eq_of_lt (m0.regs.X4.toNat_lt)]
    rfl
  rw [e24] at hptr
  rw [e23] at hlen'
  have htst : TStateAt st3.data.dmem (off F 8) a (start (progE m0) (pubOf m0) bytes) := by
    have hMap : Mapped st3.data.dmem (off F 8) 728 :=
      Mapped.kept (Mapped.within hFm (by omega) (by rw [ht]; omega) (by rw [ht]; omega)) hB3.kept
    have hfoot : Footprint st3.data.dmem (off F 8) a :=
      ⟨⟨hMap, by show (off F 8).toNat + 728 ≤ _; omega⟩, ⟨Mapped.kept haM hB3.kept, aN⟩,
        by show (off F 8).toNat + 728 ≤ _ ∨ _; omega⟩
    have hsp : SpongeAt st3.data.dmem (off F 8) (start (progE m0) (pubOf m0) bytes).sponge :=
      hSp2.frame (by show (off F 8).toNat + 368 ≤ _; omega) (fun q hq hIn ↦ by
        have hw := hw3 q (by rw [after_eq run_b3]; exact hq)
        have hI := (inRange_nat (by show (off F 8).toNat + 368 ≤ 2 ^ 64; omega)).mp hIn
        change (off F 8).toNat ≤ q.toNat ∧ q.toNat < (off F 8).toNat + 368 at hI
        omega) (hm3.sameOutside hwf2)
    have hSlice : SliceAt st3.data.dmem (off (off F 8) 368) a
        (start (progE m0) (pubOf m0) bytes).proof := by
      refine ⟨m0.regs.X3.toBitVec, hq0, ?_, ?_, hbytes3, hinA⟩
      · rw [off_off]; exact hptr
      · rw [off_off, off_off]; exact hlen'
    refine ⟨hfoot, hend, hsp, hSlice, Nat.zero_le _, ?_, fun i h ↦ absurd h (Nat.not_lt_zero i)⟩
    change WordAt st3.data.dmem (off (off F 8) 720) 0
    rw [off_off]
    exact hz
  have gsbB : (stackBelow m0 verifyStack).toNat = m0.regs.SP.toBitVec.toNat - 19200 := g.sb
  -- `verify_execution`'s precondition
  have hsameS : SameOutside m0.dmem st3.data.dmem
      (NativeRustcVm.InRange (stackBelow m0 verifyStack) verifyStack) := fun q hq ↦
    hB3.same q fun h ↦ hq (by
      rw [NativeRustcVm.inRange_iff (by unfold NativeRustcVm.NoWrap; rw [gsbB, hS]; omega), gsbB, hS]
      unfold InStack at h; omega)
  have hsbE : (stackBelow st3.data verifyExecutionStack).toNat = m0.regs.SP.toBitVec.toNat - 19200 := by
    show (st3.data.regs.SP.toBitVec - BitVec.ofNat 64 verifyExecutionStack).toNat = _
    rw [hsp3, hVE, toNat_subAddr (by omega), hF]; omega
  have hsbE' : (stackBelow st3.data 18128).toNat = m0.regs.SP.toBitVec.toNat - 19200 := hsbE
  have hpre3 : VerifyExecutionPre a (start (progE m0) (pubOf m0) bytes) st3.data := by
    unfold VerifyExecutionPre
    simp only [hX0, hX1, hX2, hX3, hX4]
    refine ⟨?_, ?_, hhdr, hn32, htst, rfl, ⟨Mapped.kept hpM hB3.kept, gN⟩,
      ⟨Mapped.kept hpubM hB3.kept, pN⟩, ⟨Mapped.kept hwM hB3.kept, by rw [hwab]; exact wN⟩,
      ?_, ?_, ?_⟩
    · have h := Transcript.StackOk.call (F := 1072) hst hB3.kept (by rw [hS]; native_decide) rfl (by
        show st3.data.regs.SP.toBitVec.toNat = m0.regs.SP.toBitVec.toNat - 1072
        rw [hsp3, hF])
      rwa [hS] at h
    · refine RodataAt.mono hrod hsameS (by unfold NativeRustcVm.NoWrap; rw [gsbB, hS]; omega) ?_ ?_
      · show (stackBelow m0 verifyStack).toNat ≤ (stackBelow st3.data verifyExecutionStack).toNat
        rw [gsbB, hsbE]
      · show (stackBelow st3.data verifyExecutionStack).toNat + verifyExecutionStack ≤
          (stackBelow m0 verifyStack).toNat + verifyStack
        rw [gsbB, hsbE, hS, hVE]; omega
    · simp only [NativeRustcVm.disjoint_cons_iff, List.forall_mem_cons, List.mem_nil_iff,
        false_implies, implies_true, NativeRustcVm.disjoint_nil, and_true, NativeRustcVm.Apart,
        stackR, hsbE', hVE, tstateBytes, hwab, ht]
      generalize m0.regs.SP.toBitVec.toNat = S at *
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> omega
    · simp only [NativeRustcVm.disjoint_cons_iff, List.forall_mem_cons, List.mem_nil_iff,
        false_implies, implies_true, NativeRustcVm.disjoint_nil, and_true, NativeRustcVm.Apart,
        stackR, hsbE', hVE, tstateBytes, hwab, ht]
      generalize m0.regs.SP.toBitVec.toNat = S at *
      refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> omega
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · intro t
        have h1 := hrod.apart t
        unfold NativeRustcVm.Apart at h1 ⊢
        rw [gsbB, hS] at h1
        show (off F 8).toNat + 728 ≤ _ ∨ _
        rw [ht, hF]
        omega
      all_goals exact hapR _ (by simp)
  refine call_then hpc3 (hve a _) hpre3 fun st4 hpc4 hpost4 ↦ ?_
  obtain ⟨hres4, hs4, hsv4⟩ := hpost4
  simp only [hX0, hX1, hX2, hX3, hX4] at hres4 hs4
  have hpub3 : WordsAt st3.data.dmem m0.regs.X2.toBitVec (pubOf m0).toList :=
    wordsAt_keep (wordsAt_pubOf hpubM) hB3.same (by simpa using pN) fun q hq ↦ by
      unfold InStack at hq; simp only [Vector.length_toList]; omega
  have hprog3 : progOf st3.data m0.regs.X0 m0.regs.X1 = progE m0 := by
    unfold progOf
    rw [NativeRustcVm.wordsOf_congr (d := m0.dmem) fun i hi ↦ hB3.same _ fun h ↦ by
      unfold InStack at h
      rw [NativeRustcVm.toNat_add_ofNat (by omega)] at h
      omega]
    rfl
  obtain ⟨hok4, hnext4⟩ := hres4 _ hpub3
  rw [hprog3] at hok4 hnext4
  have hB4 : Body m0 1072 slots
      (fun q ↦ InStack m0 19200 q ∨ InRange m0.regs.X5.toBitVec 801568 q) st4.data := by
    refine (hB3.mono fun _ h ↦ Or.inl h).call slotsIn
      (by show 1072 ≤ m0.regs.SP.toBitVec.toNat; omega) hs4 hsv4 fun q hq ↦ ?_
    simp only [NativeRustcVm.InAny, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left] at hq
    rcases hq with hq | hq | hq
    · change NativeRustcVm.InRange (off F 8) 728 q at hq
      rw [NativeRustcVm.inRange_iff (by unfold NativeRustcVm.NoWrap; omega), ht] at hq
      unfold InStack; omega
    · rw [hwab] at hq
      refine ⟨Or.inr hq, ?_⟩
      change NativeRustcVm.InRange m0.regs.X5.toBitVec 801568 q at hq
      rw [NativeRustcVm.inRange_iff (by unfold NativeRustcVm.NoWrap; omega)] at hq
      omega
    · change NativeRustcVm.InRange (stackBelow st3.data verifyExecutionStack) verifyExecutionStack q
        at hq
      rw [NativeRustcVm.inRange_iff (by unfold NativeRustcVm.NoWrap; rw [hsbE, hVE]; omega),
        hsbE, hVE] at hq
      unfold InStack; omega
  rw [Nat.add_assoc, b3_next] at hpc4
  exact .done _ ⟨hpc4, hB4, hok4, hnext4⟩

omit [Host] in
/-- `b4`'s verdict: `0` when bytes remain, else the walk's success. -/
theorem verdict_eq (x : BitVec 64) (b e : Bool) (hx : UInt64.ofBitVec x = okWord b) :
    UInt64.ofBitVec (if (!e) = true then 0#64 else UnOp.trunc.apply RegWidth.W32 x) =
      okWord (b && e) := by
  have hx' : x = (okWord b).toBitVec := congrArg UInt64.toBitVec hx
  subst hx'
  cases b <;> cases e <;> native_decide

/-- **`verify` meets its contract.** -/
theorem verify_spec (hp : Placed code k)
    (hseed : Spec (Labels.label NativeRustcVmArm.Vm.Seed.entryLabel) SeedPre SeedPost)
    (hmemcpy : Spec (Labels.label NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hmemset : Spec (Labels.label NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hve : ∀ a s, Spec (Labels.label NativeRustcVmArm.Vm.VerifyExecution.entryLabel)
      (VerifyExecutionPre a s) (VerifyExecutionPost a s))
    (a : Region) (bytes : List UInt8) :
    Spec (Labels.label NativeRustcVmArm.Vm.Verify.entryLabel) (VerifyPre a bytes)
      (VerifyPost bytes) := by
  intro m0 hpre
  unfold NativeRustcVmArm.Vm.Verify.entryLabel
  rw [hp.label NativeRustcVmArm.Vm.Verify.entry_at]
  refine Eventually.bind (stageA hp hseed hpre) fun stSeed ⟨hSeedPC, hSA⟩ ↦
    Eventually.bind (stageSponge hp hmemcpy hmemset hpre hSeedPC hSA) fun st2 ⟨hpc2, hB2, hregs, hSp2⟩ ↦
    Eventually.bind (stageB hp hve hpre hSA hpc2 hB2 hregs hSp2) fun st4 ⟨hpc4, hSB⟩ ↦ ?_
  have g := geo_of hpre
  have gs := g.s
  have gal := g.al
  have gsb : (stackBelow m0 verifyStack).toNat = m0.regs.SP.toBitVec.toNat - 19200 := g.sb
  have gsb' := g.sb
  have hS := verifyStack_eq
  have hwab := workAreaBytes_eq
  have hsl := m0.regs.SP.toBitVec.isLt
  have hF : (fr m0).toNat = m0.regs.SP.toBitVec.toNat - 1072 := g.F
  have hFm : Mapped m0.dmem (fr m0) 1072 :=
    Mapped.within hpre.1.2.2 (by rw [gsb']; omega) (by rw [gsb']; omega) (by rw [gsb', hF]; omega)
  obtain ⟨hB4, hok4, hnext4⟩ := hSB
  have hwf4 : (Env.ofMachine st4.data [(fr m0, 1072)]).WF :=
    Env.wf_of ⟨⟨Mapped.kept hFm hB4.kept, show (fr m0).toNat + 1072 ≤ 2 ^ 64 by omega⟩, trivial⟩
      (List.pairwise_singleton _ _)
  have hm4 : Match (Env.ofMachine st4.data [(fr m0, 1072)]) bodyS st4.data :=
    match_ofMachine ⟨rfl, fun _ ↦ show (fr m0).toNat % 16 = 0 by omega, trivial⟩
      (show st4.data.regs.SP.toBitVec = fr m0 + BitVec.ofInt 64 0 by rw [hB4.sp]; simp)
      trivial trivial trivial trivial
  refine exec_at (hb4 hp) run_b4 hwf4 hpc4 hm4 fun st5 hm5 hpc5 ↦ ?_
  obtain ⟨hr5, hmem5⟩ := b4_restores
  rw [after_eq run_b4] at hr5 hmem5
  obtain ⟨hsv, hret, hdm5⟩ := hB4.ret hm5 hwf4 (by simp [slots]) hr5 hmem5
  refine Eventually.done _ ⟨hpc5.trans hret, fun P hP ↦ ?_, fun q hq ↦ ?_, hsv⟩
  · rw [pubOf_eq hP]
    have hv : verifyProgram (progE m0) (pubOf m0) bytes =
        match run m0 bytes with
        | some ((), s) => s.proof.isEmpty
        | none => false := rfl
    rw [hv]
    have hx0 := b4_x0
    rw [after_eq run_b4] at hx0
    have hx := hm5.regs .X0 _ hx0
    simp only [Sym.eval, SBool.eval] at hx
    have hX := UInt64.toBitVec_inj.mp (hx.trans (UInt64.toBitVec_ofBitVec _).symm)
    have hok : UInt64.ofBitVec ((Env.ofMachine st4.data [(fr m0, 1072)]).regs XReg.X0) =
        okWord (run m0 bytes).isSome := hok4
    show st5.data.regs.getXReg .X0 = _
    rw [hX]
    revert hok hnext4
    rcases run m0 bytes with _ | ⟨⟨⟩, s⟩ <;> intro hnext4 hok
    · have := verdict_eq _ false (CmpOp.eq.apply RegWidth.W64
        ((Env.ofMachine st4.data [(fr m0, 1072)]).load 0 384 8) 0#64) hok
      rw [Bool.false_and] at this
      exact this
    · have ht := hnext4 () s rfl
      obtain ⟨-, -, hlenw, -, -⟩ := ht.proof.choose_spec
      rw [off_off, off_off] at hlenw
      have hl : (Env.ofMachine st4.data [(fr m0, 1072)]).load 0 384 8 =
          s.proof.length.toUInt64.toBitVec := load_wordAt hlenw
      have hl64 : s.proof.length < 2 ^ 64 := by
        obtain ⟨q', -, -, -, -, hin'⟩ := ht.proof
        rcases Nat.eq_zero_or_pos s.proof.length with h0 | h0
        · omega
        · have := hin' h0
          have := ht.proof_end
          omega
      have e : CmpOp.eq.apply RegWidth.W64
          ((Env.ofMachine st4.data [(fr m0, 1072)]).load 0 384 8) 0#64 = s.proof.isEmpty := by
        rw [hl]
        simp only [CmpOp.apply, low_W64]
        rw [Bool.eq_iff_iff, beq_iff_eq, List.isEmpty_iff, ← List.length_eq_zero_iff,
          ← BitVec.toNat_inj]
        simp only [UInt64.toNat_toBitVec, Nat.toUInt64_eq, UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt hl64, BitVec.toNat_ofNat, Nat.zero_mod]
      exact (verdict_eq _ true
        (CmpOp.eq.apply RegWidth.W64 ((Env.ofMachine st4.data [(fr m0, 1072)]).load 0 384 8)
          0#64) hok).trans (congrArg okWord ((Bool.true_and _).trans e))
  · simp only [NativeRustcVm.InAny, List.mem_cons, List.not_mem_nil, or_false,
      exists_eq_or_imp, exists_eq_left, not_or] at hq
    obtain ⟨hqw, hqs⟩ := hq
    rw [hdm5]
    refine hB4.same q fun h ↦ ?_
    rcases h with h | h
    · refine hqs ?_
      change NativeRustcVm.InRange (stackBelow m0 verifyStack) verifyStack q
      rw [NativeRustcVm.inRange_iff (by unfold NativeRustcVm.NoWrap; rw [gsb, hS]; omega), gsb, hS]
      unfold InStack at h; omega
    · exact hqw (by rw [hwab]; exact h)

end

end NativeRustcVmArm.Top.Verify
