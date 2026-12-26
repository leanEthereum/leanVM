module

public import ProverX64V3Clmul.Runtime.Common
public import NativeRustcX64.KeccakF.Bytes
public import ProverX64V3Clmul.Calib.Run
public meta import ProverX64V3Clmul.Calib.Run
public import Bridge.ProverX64V3Clmul.Code.Ntt.ScratchLineRefCell
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.ScratchLineRefCell

/-!
# `free` at a call site: the destructor of the NTT's thread-local scratch

`std::sys::thread_local::native::eager::destroy::<RefCell<Vec<ntt::scratch::Line>>>`, ingested as
`ProverX64V3Clmul.Ntt.ScratchLineRefCell`, runs when a thread exits: it marks the cell destroyed
(the byte at `p + 32` becomes `2`, `p` in RDI), then, if the vector's capacity (at `p + 8`) is not
zero, tail-calls `free` on its buffer (at `p + 16`) through `free`'s GOT slot.

`destroy_spec` proves the whole function under `FreeSpec` (`Runtime/Alloc.lean`), the contract it
uses: with capacity `0` it returns with the byte written and nothing else changed (`Saved`); else it
reaches `free` with the buffer in RDI, in a state `m1` with the byte written, and returns where
`free` returns, with `free`'s postcondition (`FreePost`) between `m1` and the return. Its
precondition (`DestroyPre`) takes the direction flag clear, which `free`'s needs: every step of the
host keeps it (`DfKept`).
-/

namespace ProverX64V3Clmul.Runtime.ScratchDestroy

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Ntt.ScratchLineRefCell
open ProverX64V3Clmul.Calib

@[expose] public section

/-- The state at entry: region 0 the return address at RSP, region 1 the 40 bytes of the cell at
RDI, region 2 `free`'s GOT slot, holding `free`'s address. -/
def entryS : SState :=
  (init [8, 40, 8] [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0)] [] [] [(.label "free@GOTPCREL", 2, 0)]).withKnownBytes
    2 0 8 (.label "free")

/-- The test of the capacity: the branch to the `ret` is taken when it is zero. -/
def capZero : SBool := .cmp .eq .W64 (.load 1 8 8) (.lit 0)

/-- The function's precondition, for the runtime `rt` with a stack budget `S`, its state `σ`, and the
cell's capacity `cap` and buffer `buf`, a live block of `n` bytes off the stack and the return
address unless `cap` is zero; no GOT slot of the runtime's is the cell's state byte, which the function
writes before it calls `free`. -/
def DestroyPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (n : Nat) (cap buf : BitVec 64)
    (m : MachineData) : Prop :=
  let p := reg m .rdi
  RtPre rt S σ m ∧ Mapped m.dmem p 40 ∧ NoWrap p 40 ∧ Apart p 40 (rspOf m) 8 ∧
    ¬ σ.own (p + 32#64) ∧ (∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ p + 32#64) ∧
    GotAt m 0 [(p, 40)] ["free"] ∧
    KeccakF.WordAt m.dmem (p + 8#64) cap ∧ KeccakF.WordAt m.dmem (p + 16#64) buf ∧
    (cap = 0 ∨ ((buf, n) ∈ σ.live ∧ Mapped m.dmem buf n ∧ NoWrap buf n ∧
      ∀ i < n, ¬ scratchRet m S (buf + BitVec.ofNat 64 i))) ∧ m.df = false

/-- The function's postcondition: with capacity `0`, the state byte written and nothing else changed;
else `free`'s postcondition from a state `m1` at `free`'s entry with the state byte written and the
buffer in RDI. -/
def DestroyPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (n : Nat)
    (cap buf : BitVec 64) (m m' : MachineData) : Prop :=
  let p := reg m .rdi
  (cap = 0 ∧ SameOutside m.dmem m'.dmem (InRange (p + 32#64) 1) ∧
      m'.dmem.get? (p + 32#64) = some 2 ∧ Saved m m') ∨
    (cap ≠ 0 ∧ ∃ m1 : MachineData, SameOutside m.dmem m1.dmem (InRange (p + 32#64) 1) ∧
      m1.dmem.get? (p + 32#64) = some 2 ∧ rspOf m1 = rspOf m ∧ Saved m m1 ∧ reg m1 .rdi = buf ∧
      FreePost rt S σ n m1 m')

end

set_option Elab.async false

sym_part head := exec b0 entryS
sym_part tail := exec b1 head.out
sym_part done := exec b2 head.out

public section

theorem head_exit : head.exit = .cond capZero label_1 := by decide +kernel

theorem tail_exit : tail.exit = .jump "free" := by decide +kernel

theorem done_exit : done.exit = .ret (.load 0 0 8) := by decide +kernel

theorem head_mem : head.out.mem = [⟨1, 32, 1, .lit 2⟩] := by decide +kernel

theorem tail_mem : tail.out.mem = [⟨1, 32, 1, .lit 2⟩] := by decide +kernel

theorem done_mem : done.out.mem = [⟨1, 32, 1, .lit 2⟩] := by decide +kernel

theorem tail_rdi : tail.out.reg .rdi = some (.load 1 16 8) := by decide +kernel

theorem tail_rsp : tail.out.reg .rsp = some (.ptr 0 0) := by decide +kernel

theorem done_rsp : done.out.reg .rsp = some (.ptr 0 ((0 + 8 : Nat) : Int)) := by decide +kernel

theorem tail_keeps : keeps entryS tail.out = true := by decide +kernel

theorem done_keeps : keeps entryS done.out = true := by decide +kernel

theorem label_1_eq : label_1Offset = b2Offset := by decide +kernel

theorem entry_eq : entryOffset = b0Offset := by decide +kernel

theorem stackBelow_zero (m : MachineData) : stackBelow m 0 = rspOf m := by
  simp [stackBelow]

theorem eq_of_inRange_one {a q : BitVec 64} (h : InRange a 1 q) : q = a := by
  unfold InRange at h
  bv_omega

variable [Kraken.Labels]

/-- What a block whose only write is the state byte leaves: memory changed only there, and the
byte `2`. -/
theorem state_byte {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) (hwf : env.WF)
    {p : BitVec 64} (hb : env.regions[1]? = some (p, 40)) (hmem : S.mem = [⟨1, 32, 1, .lit 2⟩]) :
    SameOutside env.mem0 m.dmem (InRange (p + 32#64) 1) ∧ m.dmem.get? (p + 32#64) = some 2 := by
  have hnw : NoWrap p 40 := hwf.noWrap 1 p 40 hb
  unfold NoWrap at hnw
  refine ⟨fun q hq ↦ hm.get?_mem0 hwf fun ⟨w, hw, b, sz, hbs, h1, h2⟩ ↦ hq ?_, ?_⟩
  · rw [hmem, List.mem_singleton] at hw
    subst hw
    rw [hb] at hbs
    cases hbs
    unfold InRange
    simp only at h1 h2
    bv_omega
  · have := hm.bytesAt_write hb (o := 32) (n := 1) (by decide) (v := .lit 2) fun i hi ↦ by
      rw [hmem]
      exact findWrite_head hi
    have h0 := this 0 (by simp)
    rw [BitVec.add_zero] at h0
    rw [h0]
    simp only [List.getElem_map, List.getElem_range, Sym.eval, byteOf]
    decide

end

public section

variable [Host] {k : Nat}

/-- **The destructor meets its contract**, using `free`'s (`FreeSpec`). -/
theorem destroy_spec (hp : Placed code k) (hdk : DfKept) {rt : Runtime} {S : Nat} (hfree : FreeSpec rt S)
    (σ : RtState) (n : Nat) (cap buf : BitVec 64) :
    Spec (Kraken.label! entryLabel) (DestroyPre rt S σ n cap buf) (DestroyPost rt S σ n cap buf) := by
  intro m ⟨hrt, hmap, hnw, hap, hown, hslot, hgot, hcap, hbuf, hlive, hdf⟩
  rw [hp.label entry_at, entry_eq]
  have hst0 : StackOk m 0 := Runtime.StackOk.mono hrt.1 (Nat.zero_le _)
  have hgl : ("free" : Label) ∈ ["free"] := List.mem_singleton_self _
  obtain ⟨-, hgnw, hgs, hga⟩ := hgot.1 "free" hgl
  have hgp := hga (reg m .rdi, 40) (List.mem_singleton_self _)
  let env := frameEnv m m 0 [(reg m .rdi, 40), (gotAddr "free", 8)]
  have hwf : env.WF := by
    refine Env.wf_of ⟨⟨hst0.2.2, frame_noWrap hst0⟩, ⟨hmap, hnw⟩, ⟨hgot.mapped hgl, hgnw⟩, trivial⟩ ?_
    have h01 : Apart (stackBelow m 0) (0 + 8) (reg m .rdi) 40 := by
      rw [stackBelow_zero]; exact Or.symm hap
    have h02 : Apart (stackBelow m 0) (0 + 8) (gotAddr "free") 8 := Or.symm hgs
    have h12 : Apart (reg m .rdi) 40 (gotAddr "free") 8 := Or.symm hgp
    refine .cons (fun e he ↦ ?_) (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
    · rcases List.mem_cons.mp he with rfl | he
      · exact h01
      · rw [List.mem_singleton] at he
        subst he
        exact h02
    · rw [List.mem_singleton] at he
      subst he
      exact h12
  have hm : Match env entryS m := by
    have hb := match_ofMachine (m := m)
      (regions := [(stackBelow m 0, 0 + 8), (reg m .rdi, 40), (gotAddr "free", 8)])
      (vars := fun _ ↦ 0) (ret := 0) (sregions := [8, 40, 8])
      (known := [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0)]) (labels := []) (bounds := [])
      (aliases := [(.label "free@GOTPCREL", 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
      ⟨((frame_rsp (m := m) 0 0).trans (BitVec.add_zero _)).symm, (BitVec.add_zero _).symm, trivial⟩
      trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    apply hb.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "free")
    intro i hi
    simpa only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval]
      using hgot.byte hgl hi
  have hb1 : env.regions[1]? = some (reg m .rdi, 40) := rfl
  have hk0 : b0.IsInfixAt Host.prog (k + b0Offset) := b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hcapE : (env.load 1 8 8) = cap := KeccakF.load_of_wordAt hcap
  refine df_then hdk (exec_then (R := fun st ↦ Match env head.out st.data ∧
      PcOk env head.exit (Host.addrOf (k + b0Offset + b0.length)) st) hk0 head.run hwf
    (fun _ h ↦ by rw [head_exit] at h; cases h) hm fun st h1 h2 ↦ .done _ ⟨h1, h2⟩)
    fun st ⟨hm1, hpc⟩ hdf1 ↦ ?_
  rw [head_exit] at hpc
  simp only [PcOk, capZero, SBool.eval, Sym.eval, CmpOp.apply, low_W64, hcapE] at hpc
  obtain ⟨hso1, hbyte1⟩ := state_byte hm1 hwf hb1 head_mem
  by_cases hc : cap = 0
  · -- The capacity is zero: return.
    replace hpc : st.pc = Kraken.label! label_1 := by
      split at hpc
      · exact hpc
      · rename_i h
        simp [hc] at h
    rw [hp.label label_1_at, label_1_eq] at hpc
    have hk2 : b2.IsInfixAt Host.prog (k + b2Offset) := b2_in_code.trans hp.1 (List.cons_ne_nil _ _)
    refine exec_at hk2 done.run hwf (fun _ h ↦ by rw [done_exit] at h; cases h) hpc hm1
      fun st' hm2 hpc2 ↦ .done _ ?_
    rw [done_exit] at hpc2
    obtain ⟨hso2, hbyte2⟩ := state_byte hm2 hwf hb1 done_mem
    refine ⟨?_, ?_, .inl ⟨hc, hso2, hbyte2, hm.saved hm2 hwf rfl done_keeps⟩⟩
    · simp only [PcOk] at hpc2
      rw [hpc2]
      exact load_ret hst0 fun _ _ ↦ rfl
    · show st'.data.regs.get64 .rsp = _
      rw [hm2.regs .rsp _ done_rsp]
      exact frame_rsp 0 8
  · -- Otherwise: on to `free`.
    replace hpc : st.pc = Host.addrOf (k + b1Offset) := by
      split at hpc
      · rename_i h
        simp at h
        exact absurd h hc
      · rw [hpc, Nat.add_assoc, b0_next]
    have hk1 : b1.IsInfixAt Host.prog (k + b1Offset) := b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
    refine df_then hdk (exec_at (R := fun st2 ↦ Match env tail.out st2.data ∧
        PcOk env tail.exit (Host.addrOf (k + b1Offset + b1.length)) st2) hk1 tail.run hwf
      (fun _ h ↦ by rw [tail_exit] at h; cases h) hpc hm1 fun st2 h1 h2 ↦ .done _ ⟨h1, h2⟩)
      fun st2 ⟨hm2, hpc2⟩ hdf2 ↦ ?_
    rw [tail_exit] at hpc2
    obtain ⟨hso2, hbyte2⟩ := state_byte hm2 hwf hb1 tail_mem
    have hsv2 : Saved m st2.data := hm.saved hm2 hwf rfl tail_keeps
    have hrsp2 : rspOf st2.data = rspOf m := by
      show st2.data.regs.get64 .rsp = _
      rw [hm2.regs .rsp _ tail_rsp]
      exact ((frame_rsp (m := m) 0 0).trans (BitVec.add_zero _))
    have hrdi2 : reg st2.data .rdi = buf := by
      show st2.data.regs.get64 .rdi = _
      rw [hm2.regs .rdi _ tail_rdi]
      exact KeccakF.load_of_wordAt hbuf
    have hpre : FreePre rt S σ n st2.data := by
      refine ⟨RtPre.of_same hrt hrsp2 hsv2.2 hso2 (fun q hq ↦ ?_)
        fun l hl i hi hq ↦ hslot l hl i hi (eq_of_inRange_one hq), ?_⟩
      · rw [eq_of_inRange_one hq]
        exact hown
      · rw [hrdi2]
        obtain ⟨hl, hbm, hbw, hboff⟩ := hlive.resolve_left hc
        exact .inr ⟨hl, fun i hi ↦ hsv2.2 _ (hbm i hi), hbw, fun i hi h ↦ hboff i hi (by unfold scratchRet at h ⊢; rwa [hrsp2] at h)⟩
    have hret : retOf st2.data = retOf m := retOf_congr hrsp2 fun j hj ↦ hso2 _ fun h ↦ by
      have e := eq_of_inRange_one h
      unfold Apart at hap
      unfold NoWrap at hnw
      have := hst0.2.1
      bv_omega
    refine (Spec.apply (hfree σ n) hpc2 ⟨hpre, hdf2.trans (hdf1.trans hdf)⟩).mono
      fun st3 ⟨h1, h2, h3, _⟩ ↦ ⟨?_, ?_, ?_⟩
    · rw [h1, hret]
    · rw [h2, hrsp2]
    · exact .inr ⟨hc, st2.data, hso2, hbyte2, hrsp2, hsv2, hrdi2, h3⟩

end

end ProverX64V3Clmul.Runtime.ScratchDestroy
