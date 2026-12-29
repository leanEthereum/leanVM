module

public import ProverX64V3Clmul.Shim.ProveExec.VecFree
public import ProverX64V3Clmul.Shim.Drop.Trace.Spec
import ProverX64V3Clmul.Shim.Drop.Trace.Caps
import ProverAsm.Runtime.Ranges
import ProverAsm.Heavy

/-!
# The drop of the trace in `cpu::prove_execution` (x86-64)

`trace_drop`, directives 2655 to 2658: the code puts the address of the frame's byte 536 in RDI and calls `drop_glue::<Trace>`, which gives the trace's blocks back.
The callee is the pinned code, by its proof `Drop.Trace.drop_caps_spec`, so no contract of the callee is assumed but `free`'s.

The state at 2655 is a hypothesis: at the frame's byte 536 a trace whose tables have at most as many chunks as their capacity (`CapOk`, which `TraceAt` gives by
`Drop.Trace.rowsOk_of`), its blocks live, off the 224 bytes, the stack and the GOT slots.
-/

namespace ProverX64V3Clmul.Shim.ProveExec

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverX64V3Clmul.Shim.Drop (wf_of_list)
open ProverX64V3Clmul.Shim.Drop.Trace (sl Runs)

public section

theorem arg2655 : Runs (sl peCode 2655 2) fr0 fun S' x => x = .fall ∧ S'.mem = [] ∧ S'.reg .rsp = some (.ptr 0 0) ∧ Keeps savedRegs S' ∧
    S'.reg .rdi = some (.ptr 0 536) := by
  decide +kernel

theorem dropCall_ok : callOk peCode 2657 (init [8] [(.rsp, .ptr 0 8)]) dropTraceLabel = true := by decide +kernel

section
variable [Host] {code : List Directive} {k S Sf i kt : Nat} {l : Label} {rt : Runtime} {σ : RtState} {st : MachineState}

/-- **A direct call** (`callq f`), from a state whose stack has `S + 8` bytes. -/
theorem dir_edge (hp : NativeRustcX64.Placed code k) (hok : callOk code i (init [8] [(.rsp, .ptr 0 8)]) l = true) (hs : StackOk st.data (S + 8))
    (hpc : st.pc = Host.addrOf (k + i)) : step1 Host.exe st (Edge k i l st.data) := by
  obtain ⟨m, pc⟩ := st
  subst hpc
  refine callOk_step hp hok (rs := []) (wf_of_list (fun x hx => ?_) (List.pairwise_singleton _ _)) ?_
  · rw [List.mem_singleton] at hx
    subst hx
    exact ⟨slot_mapped hs, slot_noWrap hs⟩
  · exact match_ofMachine (regions := [(rspOf m - 8#64, 8)]) ⟨rfl, trivial⟩ ⟨slot_rsp, trivial⟩ trivial trivial trivial

/-- **The trace's drop** (2655 to 2658): the trace at the frame's byte 536 is dropped, and its blocks are given back. A byte that is data memory, not the runtime's,
off the stack and in no block of the trace is as it was, and not the runtime's at 2658. -/
theorem trace_drop (hp : NativeRustcX64.Placed peCode k) (hpT : NativeRustcX64.Placed ProverX64V3Clmul.Execute.TraceTraceTrace.code kt) (hdk : DfKept)
    (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) (hpc : st.pc = Host.addrOf (k + 2655)) (hF : FrameOk st.data) (hrt : RtPre rt (S + 8) σ st.data)
    (hdf : st.data.df = false) (hT : Drop.Trace.CapOk st.data.dmem (rspOf st.data + 536#64))
    (hR : Regions σ st.data (S + 8) ((rspOf st.data + 536#64, 224) :: traceBlocks st.data.dmem (rspOf st.data + 536#64)))
    (hl : ∀ b ∈ traceBlocks st.data.dmem (rspOf st.data + 536#64), b ∈ σ.live) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 2658) ∧ rspOf s.data = rspOf st.data ∧ s.data.df = false ∧
      (∀ r ∈ savedRegs, s.data.regs.get64 r = st.data.regs.get64 r) ∧ ∃ σ', RtPre rt (S + 8) σ' s.data ∧
        σ'.live = (traceBlocks st.data.dmem (rspOf st.data + 536#64)).foldl List.erase σ.live ∧
        ∀ q, (st.data.dmem.get? q).isSome → ¬ σ.own q → ¬ scratchRet st.data (S + 8) q →
          ¬ InRegions (traceBlocks st.data.dmem (rspOf st.data + 536#64)) q → s.data.dmem.get? q = st.data.dmem.get? q ∧ ¬ σ'.own q) st := by
  -- the argument
  obtain ⟨S1, x1, hx1, rfl, hm1, hsp1, hk1, hdi⟩ := arg2655
  refine blkE hp hx1 (by decide) (by decide) nofun (wf_fr hF) (match_ofMachine ⟨rfl, trivial⟩ ⟨(BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial) hpc
    fun s1 M1 hpc1 => ?_
  have hd1 : s1.data.dmem = st.data.dmem := M1.dmem_eq (wf_fr hF) hm1
  have hr1 : rspOf s1.data = rspOf st.data := (M1.regs _ _ hsp1).trans (BitVec.add_zero _)
  have hg1 : ∀ r ∈ savedRegs, s1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => M1.regs _ _ (hk1 r hr)
  have hdi1 : reg s1.data .rdi = rspOf st.data + 536#64 := (M1.regs _ _ hdi).trans (ptr_eval (o := 536) (by decide))
  have hrt1 : RtPre rt (S + 8) σ s1.data := RtPre.of_same (W := fun _ => False) hrt hr1 (by rw [hd1]; exact fun _ h => h) (fun q _ => by rw [hd1])
    (fun _ h => h.elim) fun _ _ _ _ h => h
  have stk : ∀ {q}, scratchRet s1.data (S + 8) q ↔ scratchRet st.data (S + 8) q := by
    unfold scratchRet
    rw [hr1]
  have hs1 := hrt.1.1
  have hs2 := hrt.1.2.1
  have hs3 : (rspOf st.data - BitVec.ofNat 64 (S + 8)).toNat = (rspOf st.data).toNat - (S + 8) := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  generalize hTe : rspOf st.data + 536#64 = T at *
  -- the trace is off the stack
  have hoff : ∀ r ∈ (T, 224) :: traceBlocks st.data.dmem T, ∀ q, InRange r.1 r.2 q → ¬ scratchRet st.data (S + 8) q := fun r hr q hq hx => by
    obtain ⟨⟨hn, ha⟩, _, _⟩ := hR.1 r hr
    have h1 := (Runtime.inRange_iff hn).1 hq
    have h2 := (Runtime.inRange_iff (by omega)).1 hx
    unfold Apart at ha
    omega
  -- the call
  refine .step _ _ (dir_edge (S := S) hp dropCall_ok hrt1.1 hpc1) fun c e => ?_
  have edi : reg c.data .rdi = T := (e.args .rdi (by simp)).trans hdi1
  have hag : ∀ q, InRange T 224 q ∨ InRegions (traceBlocks st.data.dmem T) q → c.data.dmem.get? q = st.data.dmem.get? q := fun q hq => by
    have : ¬ scratchRet st.data (S + 8) q := by
      rcases hq with hq | ⟨b, hb, hq⟩
      · exact hoff _ List.mem_cons_self q hq
      · exact hoff b (List.mem_cons_of_mem _ hb) q hq
    rw [e.get hrt1.1 (fun hx => this (stk.1 hx)), hd1]
  obtain ⟨hTc, hbs⟩ := Drop.Trace.caps_moved (T' := T) hT (fun i hi => hag _ (.inl (ProverAsm.Runtime.inRange_add hi))) fun q hq => hag q (.inr hq)
  have hrtc := e.rtPre hrt1
  have hrc : (rspOf c.data - BitVec.ofNat 64 S).toNat = (rspOf st.data).toNat - (S + 8) := by
    rw [e.rsp, hr1, BitVec.sub_sub, show 8#64 + BitVec.ofNat 64 S = BitVec.ofNat 64 (S + 8) by rw [BitVec.ofNat_add, BitVec.add_comm], hs3]
  have hpre : Drop.Trace.DropCapPre rt S σ c.data := by
    unfold Drop.Trace.DropCapPre
    rw [edi, hbs]
    refine ⟨hrtc, e.df.trans (M1.df.trans hdf), hTc, fun j hj => ?_, ⟨fun r hr => ?_, hR.2⟩, fun b hb => ⟨hl b hb, ?_, ?_⟩⟩
    · refine e.kept _ ?_
      rw [hd1, ← hTe, BitVec.add_assoc, show (536#64 : BitVec 64) = BitVec.ofNat 64 536 from rfl, ← BitVec.ofNat_add]
      exact hF.1 _ (by omega)
    · obtain ⟨⟨hn, ha⟩, h2, h3⟩ := hR.1 r hr
      refine ⟨⟨hn, ?_⟩, h2, h3⟩
      unfold Apart at ha ⊢
      rw [hs3] at ha
      rw [hrc]
      omega
    · exact (hrtc.2.2.1.2.2 b (hl b hb)).1
    · exact (hrtc.2.2.1.2.2 b (hl b hb)).2.1
  refine (e.ret_of (Drop.Trace.drop_caps_spec Drop.Trace.facts1 hpT hdk hfree hS σ) hpre).mono fun s ⟨h1, h2, σ', post, hlive, hdf'⟩ => ?_
  simp only [edi, hbs] at post hlive
  refine ⟨h1, h2.trans hr1, hdf', fun r hr => ((post.1.1 r ?_).trans (e.saved r hr)).trans (hg1 r hr), σ',
    rtPre_free e hrt1 h2 (fun q ⟨b, hb, hq⟩ hx => hoff b (List.mem_cons_of_mem _ hb) q hq (stk.1 hx)) post, hlive, fun q q1 q2 q3 q4 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h <;> subst h <;> rfl
  · have := free_keep e hrt1.1 post (q := q) (by rw [hd1]; exact q1) q2 (fun hx => q3 (stk.1 hx)) q4
    rwa [hd1] at this

end

end

#guard_axioms dir_edge
#guard_axioms trace_drop

end ProverX64V3Clmul.Shim.ProveExec
