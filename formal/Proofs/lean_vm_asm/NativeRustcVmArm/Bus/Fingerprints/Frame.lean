module

public import NativeRustcVmArm.Bus.Fingerprints.Exec
public import NativeRustcVmArm.Bus.Frame
public import NativeRustcVmArm.Field.EWMem
public import Bridge.NativeRustcVmArm.Code.Vm.Dot.Names

namespace NativeRustcVmArm.Bus.Fingerprints

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.Fingerprints
open NativeVm.Model NativeRustcVmArm.Ring
open NativeRustcVm (EWAt EWsAt WordAt ewOf ewsOf wordOf)

public section

abbrev slots : List (Nat × XReg) :=
  [(464, .X29), (472, .X30), (480, .X28), (488, .X27), (496, .X26), (504, .X25), (512, .X24),
    (520, .X23), (528, .X22), (536, .X21), (544, .X20), (552, .X19)]

abbrev keep : List XReg := []
abbrev N := fingerprintsStack
abbrev fb (m0 : MachineData) := base m0 560
abbrev loc (m0 : MachineData) (o : Nat) := fb m0 + BitVec.ofNat 64 o
abbrev out (m0 : MachineData) (o : Nat) := m0.regs.X0.toBitVec + BitVec.ofNat 64 o
abbrev Frame (m0 m : MachineData) := Fr m0 560 N slots keep (InRange m0.regs.X0.toBitVec 96) m
abbrev EntryFrame (m0 m : MachineData) := Fr m0 560 N slots keep (fun _ ↦ False) m
abbrev Goal (m0 : MachineData) (st : MachineState) := st.pc = retOf m0 ∧ FingerprintsPost m0 st.data

abbrev inp (m : MachineData) (p : UInt64) := ewOf m.dmem p.toBitVec
abbrev input (m : MachineData) := (ewsOf m.dmem m.regs.X2.toBitVec 3).toArray
abbrev mem (m : MachineData) := (ewsOf m.dmem m.regs.X4.toBitVec 3).toArray
abbrev wt (m : MachineData) (n : Nat) := (ewsOf m.dmem m.regs.X1.toBitVec n).toArray
abbrev stateTerms (m : MachineData) : List EW := [sepStateW, inp m (stackArg m 0), gpow 0]
abbrev inTerms (m : MachineData) : List EW :=
  [sepMemW, inp m m.regs.X3, inp m (stackArg m 8)] ++ (input m).toList
abbrev memTerms (m : MachineData) : List EW :=
  [sepMemW, inp m m.regs.X5, inp m (stackArg m 16)] ++ (mem m).toList
abbrev bcTerms (m : MachineData) : List EW := [sepBytecodeW, inp m m.regs.X6, inp m (stackArg m 24)]

abbrev Input (m : MachineData) (p : UInt64) (n : Nat) :=
  EWsOk m p.toBitVec n N ∧ Apart m.regs.X0.toBitVec 96 p.toBitVec (24 * n)

structure Pre (m : MachineData) : Prop where
  stack : StackOk m N
  arg : Readable m m.regs.SP.toBitVec 32
  output : EWsOk m m.regs.X0.toBitVec 4 N
  weights : Input m m.regs.X1 6
  input : Input m m.regs.X2 3
  inIndex : Input m m.regs.X3 1
  memory : Input m m.regs.X4 3
  memIndex : Input m m.regs.X5 1
  bcIndex : Input m m.regs.X6 1
  share : Input m m.regs.X7 1
  pc : Input m (stackArg m 0) 1
  inCount : Input m (stackArg m 8) 1
  memCount : Input m (stackArg m 16) 1
  bcCount : Input m (stackArg m 24) 1

theorem pre {m : MachineData} (h : FingerprintsPre m) : Pre m := by
  obtain ⟨hs, ha, ho, hi⟩ := h
  refine ⟨hs, ha, ho, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hi (m.regs.X1.toBitVec, 6) (List.Mem.head _)
  · exact hi (m.regs.X2.toBitVec, 3) (by simp)
  · exact hi (m.regs.X3.toBitVec, 1) (by simp)
  · exact hi (m.regs.X4.toBitVec, 3) (by simp)
  · exact hi (m.regs.X5.toBitVec, 1) (by simp)
  · exact hi (m.regs.X6.toBitVec, 1) (by simp)
  · exact hi (m.regs.X7.toBitVec, 1) (by simp)
  · exact hi ((stackArg m 0).toBitVec, 1) (by simp)
  · exact hi ((stackArg m 8).toBitVec, 1) (by simp)
  · exact hi ((stackArg m 16).toBitVec, 1) (by simp)
  · exact hi ((stackArg m 24).toBitVec, 1) (by simp)

@[simp] theorem len_inTerms (m : MachineData) : (inTerms m).length = 6 := by
  simp only [inTerms, List.length_append, List.length_cons, List.length_nil,
    NativeRustcVm.length_ewsOf]

@[simp] theorem len_memTerms (m : MachineData) : (memTerms m).length = 6 := by
  simp only [memTerms, List.length_append, List.length_cons, List.length_nil,
    NativeRustcVm.length_ewsOf]

theorem frame_le : 560 ≤ N := by unfold N fingerprintsStack; omega

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 560 := by decide

theorem hcallee : ∀ r ∈ keep, calleeSaved r = true := by decide

theorem nw {m : MachineData} (h : Pre m) : NoWrap (fb m) 560 :=
  base_noWrap (Nat.le_trans frame_le h.stack.2.1)

theorem inputBytes {m0 m : MachineData} {n : Nat} {p : UInt64}
    (h : Pre m0) (hf : Frame m0 m) (ha : Input m0 p n) :
    ∀ j < 24 * n, m.dmem.get? (p.toBitVec + BitVec.ofNat 64 j) = m0.dmem.get? (p.toBitVec + BitVec.ofNat 64 j) :=
  Bus.Fr.bytes_eq hf h.stack ha.1.1.2 ha.1.2 fun _ hj ↦
    Bus.not_inRange_of_apart ha.2.symm ha.1.1.2 h.output.1.2 hj

theorem argReg [Labels] {m0 m m' : MachineData} {p : UInt64} {n : Nat} {S : SState} {r : XReg}
    (hm : Match (Env.ofMachine m [(fb m0, 560), (p.toBitVec, n)]) S m')
    (h : S.reg r = some (.ptr 1 0)) : m'.regs.getXReg r = p := by
  apply UInt64.toBitVec_inj.mp
  simpa [Sym.eval, Env.base_ofMachine_eq] using hm.regs r (.ptr 1 0) h

theorem inputWord [Labels] {m0 m : MachineData} {p : UInt64} {n o : Nat}
    (h : Pre m0) (hf : Frame m0 m) (ha : Input m0 p n) (ho : o + 8 ≤ 24 * n) :
    (Sym.load 1 o 8).eval (Env.ofMachine m [(fb m0, 560), (p.toBitVec, 24 * n)]) =
      (wordOf m0.dmem (p.toBitVec + BitVec.ofNat 64 o)).toBitVec := by
  rw [Bus.load_r1, NativeRustcVm.wordOf_congr (d := m0.dmem) (d' := m.dmem) (fun i hi ↦ by
    rw [NativeRustcVm.addr_add_add]; exact inputBytes h hf ha _ (by omega))]

theorem argBlock [Host] {m0 m : MachineData} {p : UInt64} {n j : Nat} {r : XReg}
    {ds : List Directive} {S : SState} {x : Exit} {R : MachineState → Prop}
    {outs : BitVec 64 → Prop} (h : Pre m0) (hf : Fr m0 560 N slots keep outs m)
    (ha : EWsOk m0 p.toBitVec n N) (hr : m.regs.getXReg r = p)
    (hk : ds.IsInfixAt Host.prog j) (hx : exec ds (argS r (24 * n)) = some (S, x))
    (hsp : S.sp = .ptr 0 0) (hkeep : ∀ r ∈ keep, S.reg r = some (.reg r))
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 560 ∧
      ∀ p ∈ slots, w.off + w.n ≤ p.1 ∨ p.1 + 8 ≤ w.off)
    (cont : ∀ st, Fr m0 560 N slots keep outs st.data →
        Match (Env.ofMachine m [(fb m0, 560), (p.toBitVec, 24 * n)]) S st.data →
        SameOutside m.dmem st.data.dmem (InRange (fb m0) 560) →
        PcOk (Env.ofMachine m [(fb m0, 560), (p.toBitVec, 24 * n)]) x (Host.addrOf (j + ds.length)) st →
        Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf j⟩ := by
  have hwf := Bus.wf_frame2 h.stack frame_le hf.kept ha.1 ha.2
  have hm := Bus.match_frame2 (r := r) (n := 24 * n) h.stack frame_le rfl hf.sp
  rw [hr] at hm
  refine exec_then hk hx hwf hm fun st hm' hpc ↦ cont st
    (Bus.Fr.block hf h.stack.2.1 frame_le hm' hwf hsp hw hkeep slots_le) hm' ?_ hpc
  exact NativeRustcVm.SameOutside.mono (hm'.sameOutside hwf) fun _ hq ↦
    Written.inRange (r := 0) rfl (nw h) (fun w hw' ↦ ⟨(hw w hw').1, (hw w hw').2.1⟩) hq

/-- Read-only sub-block placement, indexed by its instruction range. -/
theorem splitBlock [Host] {b : List Directive} {i n : Nat}
    (h : b.IsInfixAt Host.prog i) (hn : (b.take n).length = n) :
    (b.take n).IsInfixAt Host.prog i ∧ (b.drop n).IsInfixAt Host.prog (i + n) := by
  rw [← List.take_append_drop n b] at h
  simpa only [hn] using h.append

theorem writeLoc [Labels] {m0 m m' : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState}
    (hm : Match (Env.ofMachine m ((fb m0, 560) :: rs)) S m') (o : Nat) (ho : o + 8 ≤ 560)
    {y : UInt64} {v : Sym} (hw : ∀ i < 8, findWrite 0 (o + i) S.mem = some (v, i))
    (e : v.eval (Env.ofMachine m ((fb m0, 560) :: rs)) = y.toBitVec) : WordAt m'.dmem (loc m0 o) y := by
  simpa only [e, UInt64.ofBitVec_toBitVec] using Bus.wordAt_write hm rfl ho hw

theorem keepLoc [Labels] {m0 m m' : MachineData} {rs : List (BitVec 64 × Nat)} {S : SState}
    (hm : Match (Env.ofMachine m ((fb m0, 560) :: rs)) S m') {o : Nat} {y : UInt64}
    (h : WordAt m.dmem (loc m0 o) y) (ho : o + 8 ≤ 560)
    (hw : ∀ i < 8, findWrite 0 (o + i) S.mem = none) : WordAt m'.dmem (loc m0 o) y :=
  Bus.wordAt_keep hm rfl ho hw h

theorem keepOutput {m0 m m' : MachineData} {o : Nat} {x : EW}
    (h : Pre m0) (hf : EWAt m.dmem (out m0 o) x) (ho : o + 24 ≤ 96)
    (hs : SameOutside m.dmem m'.dmem (InRange (fb m0) 560)) : EWAt m'.dmem (out m0 o) x := by
  have hN := h.stack.2.1
  refine NativeRustcVm.BytesAt.of_sameOutside hf hs fun i hi hq ↦ ?_
  rw [NativeRustcVm.length_ewBytes] at hi
  rw [NativeRustcVm.addr_add_add] at hq
  exact Bus.not_inRange_of_apart h.output.2 h.output.1.2 (Bus.stack_noWrap h.stack) (by omega)
    (Bus.frame_inRange hN frame_le hq)

end
end NativeRustcVmArm.Bus.Fingerprints
