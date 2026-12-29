module

public import Elf.X64.Sym.Cfg.Step1
public import ProverX64V3Clmul.Shim.Drop.Trace.Spec
import ProverAsm.Heavy

/-!
# One call instruction as one machine step (x86-64)

A call through a GOT slot (`callq *malloc@GOTPCREL(%rip)`), or through a register that holds the callee's address, from a state whose stack has `S + 8`
bytes. `Edge`: the state at the callee's entry, with the return address pushed, RDI, RSI, RDX and the callee-saved registers as they were, and no other byte of memory
changed.

- `got_edge`, `reg_edge`: one `step1` reaches `Edge`, for a placed code whose directive passes `callOk`.
- `Edge.ret_of`: the callee's contract, applied there, gives the return to the next directive.
-/

namespace ProverX64V3Clmul.Shim.ProveExec

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Shim.Drop
open ProverX64V3Clmul.Shim.Drop.Trace (bytes_of_wordAt)

@[expose] public section

/-- The state at a callee's entry `l`, called by directive `i` of the code at `k` from the state `m`. -/
structure Edge [Host] (k i : Nat) (l : Label) (m : MachineData) (c : MachineState) : Prop where
  pc : c.pc = Kraken.label! l
  ret : retOf c.data = Host.addrOf (k + i + 1)
  rsp : rspOf c.data = rspOf m - 8#64
  df : c.data.df = m.df
  args : ∀ r ∈ [Reg64.rdi, .rsi, .rdx], c.data.regs.get64 r = m.regs.get64 r
  saved : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], c.data.regs.get64 r = m.regs.get64 r
  kept : Kept m.dmem c.data.dmem
  same : SameOutside m.dmem c.data.dmem (InRange (rspOf m - 8#64) 8)

/-- Directive `i` of `code` calls `l` from `S0`: the return address is the one write. -/
def callOk (code : List Directive) (i : Nat) (S0 : SState) (l : Label) : Bool :=
  match code[i]? with
  | some (.instr (.regular .W64 _ op)) =>
    match stepOp op S0 with
    | some (S', .call l') => decide (l' = l) && decide (S'.mem = [⟨0, 0, 8, .retAddr⟩]) &&
        decide (S'.reg .rsp = some (.ptr 0 0)) &&
        ([Reg64.rdi, .rsi, .rdx].all fun r => decide (S'.reg r = some (.reg r))) &&
        [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all fun r => (S0.reg r).isSome && decide (S'.reg r = S0.reg r)
    | _ => false
  | _ => false

/-- A call through the GOT slot `g` (region 1) of `l`; region 0 is the return address's slot. -/
def gotS (g l : Label) : SState :=
  (init [8, 8] [(.rsp, .ptr 0 8)] [] [] [(.label g, 1, 0)]).withKnownBytes 1 0 8 (.label l)

/-- A call through the register `r`, which holds `l`'s address. -/
def regS (r : Reg64) (l : Label) : SState := init [8] [(.rsp, .ptr 0 8), (r, .label l)]

end

public section

section
variable [Host] {code : List Directive} {k i S : Nat} {l g : Label} {rt : Runtime} {σ : RtState}
  {m : MachineData} {st c : MachineState}

theorem callOk_step (hp : Placed code k) {S0 : SState} (hok : callOk code i S0 l = true)
    {rs : List (BitVec 64 × Nat)}
    (hwf : (Env.ofMachine m ((rspOf m - 8#64, 8) :: rs) (fun _ => 0) (Host.addrOf (k + i + 1)).toBitVec).WF)
    (hm : Match (Env.ofMachine m ((rspOf m - 8#64, 8) :: rs) (fun _ => 0) (Host.addrOf (k + i + 1)).toBitVec) S0 m) :
    step1 Host.exe ⟨m, Host.addrOf (k + i)⟩ (Edge k i l m) := by
  unfold callOk at hok
  split at hok
  · rename_i w op hi
    split at hok
    · rename_i S' l' hs
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
      obtain ⟨⟨⟨⟨rfl, hmem⟩, hrsp⟩, hr⟩, hsv⟩ := hok
      have hdp : [Kraken.Directive.instr (.regular .W64 w op)].IsInfixAt Host.prog (k + i) :=
        List.isInfixAt_iff_getElem?.mpr fun j hj => by
          obtain rfl : j = 0 := by simpa using hj
          exact hp.1.getElem?_of hi rfl
      refine step1_mono (stepOp_step1 hdp hwf.toWFRo hm hs fun _ _ => rfl) fun st ⟨hm', hpc⟩ => ?_
      refine ⟨hpc.1, hpc.2, ?_, hm'.df, fun r hr' => hm'.regs _ _ (hr r hr'), fun r hr' => ?_, hm'.kept hwf,
        fun p hp' => ?_⟩
      · show st.data.regs.get64 .rsp = _
        rw [hm'.regs _ _ hrsp]
        exact BitVec.add_zero _
      · obtain ⟨h1, h2⟩ := hsv r hr'
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h1
        exact (hm'.regs _ _ (h2.trans hv)).trans (hm.regs _ _ hv).symm
      · refine hm'.get?_mem0 hwf fun ⟨w', hw', b, sz, hb, h1, h2⟩ => hp' ?_
        rw [hmem, List.mem_singleton] at hw'
        subst hw'
        cases hb
        have hnw := hwf.noWrap 0 _ _ rfl
        rw [Runtime.inRange_iff hnw]
        simp only [Nat.add_zero] at h1 h2
        exact ⟨h1, h2⟩
    · cases hok
  · cases hok

/-! ## The return address's slot -/

omit [Host] in
theorem slot_noWrap (h : StackOk m (S + 8)) : NoWrap (rspOf m - 8#64) 8 := by
  have h1 := h.1
  have h2 := h.2.1
  unfold NoWrap
  bv_omega

omit [Host] in
theorem slot_in (h : StackOk m (S + 8)) {p : BitVec 64} (hp : InRange (rspOf m - 8#64) 8 p) :
    scratchRet m (S + 8) p :=
  scratchRet_mono h (by omega : 8 ≤ S + 8) (by
    unfold scratchRet InRange at *
    show (p - (rspOf m - 8#64)).toNat < 8 + 8
    omega)

omit [Host] in
theorem slot_mapped (h : StackOk m (S + 8)) : Mapped m.dmem (rspOf m - 8#64) 8 := fun j hj =>
  (StackOk.mono h (by omega : 8 ≤ S + 8)).2.2 j (by omega)

omit [Host] in
/-- An area that shares no byte with the stack is apart from the return address's slot. -/
theorem slot_apart (h : StackOk m (S + 8)) {a : BitVec 64} {n : Nat} (hn : 0 < n) (hw : NoWrap a n)
    (ho : ∀ i < n, ¬ scratchRet m (S + 8) (a + BitVec.ofNat 64 i)) : Apart a n (rspOf m - 8#64) 8 :=
  apart_of_off hw (slot_noWrap h) hn (by decide) fun i hi hp => ho i hi (slot_in h hp)

omit [Host] in
/-- RSP, 8 bytes above the slot. -/
theorem slot_rsp : m.regs.get64 .rsp = rspOf m - 8#64 + BitVec.ofInt 64 8 :=
  (BitVec.sub_add_cancel (rspOf m) 8#64).symm

/-! ## The two forms of a call -/

/-- **A call through a GOT slot.** -/
theorem got_edge (hp : Placed code k) (hl : l ∈ runtimeSyms) (hg : gotLabel l = g)
    (hok : callOk code i (gotS g l) l = true) (h : RtPre rt (S + 8) σ st.data) (hpc : st.pc = Host.addrOf (k + i)) :
    step1 Host.exe st (Edge k i l st.data) := by
  obtain ⟨m, pc⟩ := st
  subst hpc
  subst hg
  obtain ⟨hs, -, -, -, hgs, hgo⟩ := h
  obtain ⟨hw, hnw, -⟩ := hgs.1 l hl
  refine callOk_step hp hok (rs := [(gotAddr l, 8)]) (wf_of_list (fun x hx => ?_) (List.pairwise_pair.mpr ?_)) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨slot_mapped hs, slot_noWrap hs⟩
    · exact ⟨hw.1, hnw⟩
  · exact Or.symm (slot_apart hs (Nat.zero_lt_succ 7) hnw (hgo l hl))
  · have hm := match_ofMachine (m := m) (regions := [(rspOf m - 8#64, 8), (gotAddr l, 8)]) (vars := fun _ => 0)
      (ret := (Host.addrOf (k + i + 1)).toBitVec) (sregions := [8, 8]) (known := [(.rsp, .ptr 0 8)]) (labels := [])
      (bounds := []) (aliases := [(.label (gotLabel l), 1, 0)]) ⟨rfl, rfl, trivial⟩ ⟨slot_rsp, trivial⟩ trivial trivial
      ⟨(BitVec.add_zero _).symm, trivial⟩
    exact hm.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label l) fun j hj => by
      rw [Nat.zero_add]; exact bytes_of_wordAt hw j hj

/-- **A call through a register.** -/
theorem reg_edge (hp : Placed code k) {r : Reg64} (hok : callOk code i (regS r l) l = true)
    (hs : StackOk st.data (S + 8)) (hr : st.data.regs.get64 r = (Kraken.label! l).toBitVec)
    (hpc : st.pc = Host.addrOf (k + i)) : step1 Host.exe st (Edge k i l st.data) := by
  obtain ⟨m, pc⟩ := st
  subst hpc
  refine callOk_step hp hok (rs := []) (wf_of_list (fun x hx => ?_) (List.pairwise_singleton _ _)) ?_
  · rw [List.mem_singleton] at hx
    subst hx
    exact ⟨slot_mapped hs, slot_noWrap hs⟩
  · exact match_ofMachine (regions := [(rspOf m - 8#64, 8)]) ⟨rfl, trivial⟩ ⟨slot_rsp, hr, trivial⟩ trivial trivial
      trivial

/-! ## The callee's side -/

/-- The callee's stack lies in the caller's. -/
theorem Edge.scratch_in (e : Edge k i l m c) (h : StackOk m (S + 8)) {p : BitVec 64} (hp : scratchRet c.data S p) :
    scratchRet m (S + 8) p := by
  have h1 := h.1
  have h2 := h.2.1
  unfold scratchRet InRange at *
  rw [e.rsp, BitVec.sub_sub, show 8#64 + BitVec.ofNat 64 S = BitVec.ofNat 64 (S + 8) by
    rw [BitVec.ofNat_add, BitVec.add_comm]] at hp
  omega

theorem Edge.rtPre (e : Edge k i l m c) (h : RtPre rt (S + 8) σ m) : RtPre rt S σ c.data :=
  RtPre.of_push h e.rsp e.kept e.same

/-- The callee's stack. -/
theorem Edge.stack (e : Edge k i l m c) (h : StackOk m (S + 8)) : StackOk c.data S := by
  have h1 := h.1
  have h2 := h.2.1
  refine ⟨by rw [e.rsp]; bv_omega, by rw [e.rsp]; bv_omega, fun j hj => e.kept _ ?_⟩
  rw [e.rsp, BitVec.sub_sub, show 8#64 + BitVec.ofNat 64 S = BitVec.ofNat 64 (S + 8) by
    rw [BitVec.ofNat_add, BitVec.add_comm]]
  exact h.2.2 j (by omega)

/-- Bytes off the caller's stack are the caller's at the callee's entry. -/
theorem Edge.get (e : Edge k i l m c) (h : StackOk m (S + 8)) {p : BitVec 64} (hp : ¬ scratchRet m (S + 8) p) :
    c.data.dmem.get? p = m.dmem.get? p := e.same p fun h' => hp (slot_in h h')

/-- **The return**: to the directive after the call, RSP the caller's. -/
theorem Edge.ret_of (e : Edge k i l m c) {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (hs : Spec (Kraken.label! l) P Q) (hP : P c.data) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + i + 1) ∧ rspOf s.data = rspOf m ∧ Q c.data s.data)
      c :=
  (Spec.apply hs e.pc hP).mono fun s ⟨h1, h2, h3⟩ =>
    ⟨h1.trans e.ret, by rw [h2, e.rsp]; exact BitVec.sub_add_cancel _ _, h3⟩

end

end

#guard_axioms got_edge
#guard_axioms reg_edge
#guard_axioms Edge.ret_of

end ProverX64V3Clmul.Shim.ProveExec
