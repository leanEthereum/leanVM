module

public import ProverX64V3Clmul.Shim.CpuProveCuts
public meta import ProverX64V3Clmul.Shim.CpuProveCuts
public import ProverAsm.Contract.Prove.Execution
public import ProverAsm.Runtime.X64.FinishGrow
public import Elf.X64.Sym.Cfg.Rt
public import Elf.X64.Sym.Cfg.RtKeep
public import ProverAsm.Runtime.LibcWitness.Bcmp
public import ProverAsm.Runtime.LibcWitness.Heap
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProve
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# `cpu::prove` from its callees' contracts

**`cpu_prove_spec`**: `cpu::prove` meets `CpuProveSpec` (`Shim/Contracts.lean`), from
`execute_with`'s and `prove_execution`'s contracts (`ExecuteWithSpec`, `ProveExecutionSpec`),
`memcpy`'s and `free`'s, the callees' stack `Sc` with `Sc + 1024 ≤ S`.

The walk, from cut to cut (`Shim/CpuProveCuts.lean`):

1. `entry`: a rate outside `1..=4` writes `InvalidRate` and returns; else the call of
   `execute_with` (`entry_step`) to `afterExec`, the run's facts `RunP` at its slot
   `376(%rsp)`;
2. `afterExec`: the call of `memcpy` (`afterExec_step`) to `afterCopy`, `RunP` at the copy
   `672(%rsp)`;
3. `afterCopy`: the niche test to `okRun` or `errRun` (`afterCopy_step`);
4. `okRun`: the run moved to `80(%rsp)`, the lanes' `Vec` to `376(%rsp)`, the call of
   `prove_execution` (`okRun_step`) to `tail 67`, the result's facts `FinP`;
5. `errRun`: `Execution`'s error copied to the result, the lanes' buffer freed when its capacity
   is not `0` (`errRun_step`), to `tail 96` or the return;
6. `tail`: the return (`tail_step`).
-/

namespace ProverX64V3Clmul.Shim.CpuProve

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch ProverAsm.Contract.Prove
open LeanVM.Protocol.Verifier LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open LeanVM.Extraction LeanVM.Parameters LeanVM.Semantics
open ProverX64V3Clmul.Prove.CpuProve (code)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub add_ofNat_sub inRange_nat toNat_off unm_of_kept
  wfro_of word_of_bytes word_at rtpost_mono)

set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

variable {Trace Block : Type}

/-! ## The walks -/

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

sym_walk wAfterExec := run code (jumpTable code) cuts afterExec.i afterExec.S

sym_walk wAfterCopy := run code (jumpTable code) cuts afterCopy.i afterCopy.S

sym_walk wOkRun := run code (jumpTable code) cuts okRun.i okRun.S

sym_walk wErrRun := run code (jumpTable code) cuts errRun.i errRun.S

sym_walk wTail67 := run code (jumpTable code) cuts (tail 67).i (tail 67).S

sym_walk wTail96 := run code (jumpTable code) cuts (tail 96).i (tail 96).S

/-! ## The function's memory -/

/-- The frame's base, the callees' RSP at their entry. -/
def base (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 frameSize

/-- The function's outer memory: the runtime's at the entry, the callees' stack below the frame. -/
def Out (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - frameSize) a

/-- No heap memory is dirty. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

/-- The regions of every cut: the frame, the result, the GOT slots of `memcpy` and `free`. -/
def frameRs [Kraken.Labels] (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(base m0, frameSize + 8), (reg m0 .rdi, 296), (gotAddr "memcpy", 8), (gotAddr "free", 8)]

/-- A byte the function owns at the entry: data memory, not outer memory. -/
def Ent (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬Out σ0 S m0 a

/-- The runtime at `σ1` in `d`: its invariant, its live blocks apart and mapped, its GOT slots
and the entry's threads, its memory what it owned at the entry or what was not data memory then. -/
def RtAt [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (σ1 : RtState)
    (d : MachineData) : Prop :=
  rt.Inv σ1 d.dmem ∧ LiveApart σ1 d.dmem ∧ (GotSlots σ1 d.dmem ∧ SameThreads σ0 σ1) ∧
    ∀ a, σ1.own a → σ0.own a ∨ Unm m0 a

/-- The model's run of `execute_with` on the program. -/
def runOf (C : Callees (EntryTypes Trace Block)) (x : Input)
    (program : ProverAsm.Model.Shim.Program) :
    Except (EntryTypes Trace Block).ExecError (Execution (EntryTypes Trace Block)) × Blocks :=
  C.executeWith program program.decoded.witness (x.input.word0, x.input.word1)

/-- **The run's facts**, `execute_with`'s result at the frame's region offset `off`: DF clear, the
rate in `1..=4`, the runtime at some `σ1`, every block live at the entry live, the run's and the
lanes' blocks handed out since the entry; the lanes' `Vec` the ghosts `20` to `22` (capacity,
buffer, length), its lanes the model's; the run or its error at `off`. -/
def RunP [Kraken.Labels] (XR : ExecRepr Trace Block) (C : Callees (EntryTypes Trace Block))
    (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (x : Input)
    (program : ProverAsm.Model.Shim.Program) (off : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  let a := base m0 + BitVec.ofNat 64 off
  d.df = false ∧ 1 ≤ (reg m0 .r9).toNat ∧ (reg m0 .r9).toNat ≤ 4 ∧
  ∃ σ1, RtAt rt σ0 m0 σ1 d ∧ KeepsLive σ0 σ1 ∧ ∃ ebl kbl, Owned σ0 m0 σ1 (ebl ++ kbl) ∧
    (g 22).toNat ≤ (g 20).toNat ∧ 200 * (g 20).toNat < 2 ^ 63 ∧
    XR.lanesAt d.dmem (g 21) (g 22).toNat (runOf C x program).2 ∧
    kbl = vecBlock 200 (g 20).toNat (g 21).toNat ∧
    match (runOf C x program).1 with
    | .ok e => fieldOf d.dmem a 0 ≠ 2 ^ 64 - 1 ∧ XR.execAt d.dmem a e ebl
    | .error e => fieldOf d.dmem a 0 = 2 ^ 64 - 1 ∧
      ResultAt (fun e : (EntryTypes Trace Block).ExecError ↦ e.pc)
        (fun e : (EntryTypes Trace Block).ExecError ↦ e.fault) (fun k ↦ fieldOf d.dmem a (k + 1))
        d.dmem (.error (.execution e)) ebl

/-- **The result's facts**: DF clear, the runtime at some `σ2`, every block live at the entry
live, the result `proveBytes` with its blocks handed out since the entry. -/
def FinP [Kraken.Labels] (C : Callees (EntryTypes Trace Block)) (rt : Runtime) (σ0 : RtState)
    (m0 : MachineData) (x : Input) (program : ProverAsm.Model.Shim.Program)
    (_g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ ∃ σ2, RtAt rt σ0 m0 σ2 d ∧ KeepsLivePos σ0 σ2 ∧ ∃ rbl,
    ResultAt (fun e : (EntryTypes Trace Block).ExecError ↦ e.pc)
      (fun e : (EntryTypes Trace Block).ExecError ↦ e.fault) (fieldOf d.dmem (reg m0 .rdi))
      d.dmem (proveBytes C x.prog x.input program program.decoded.witness (reg m0 .r9).toNat)
      rbl ∧ Owned σ0 m0 σ2 rbl

/-- The function's return, its contract's. -/
def Done [Kraken.Labels] (C : Callees (EntryTypes Trace Block)) (rt : Runtime) (S : Nat)
    (σ0 : RtState) (m0 : MachineData) (x : Input) (program : ProverAsm.Model.Shim.Program)
    (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
    CpuProvePostM C rt S σ0 x program (reg m0 .r9).toNat m0 st.data

/-! ## Ranges -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData}

/-- The function's writable bytes: the frame below the return address, the result. -/
def W0 (m0 : MachineData) (a : BitVec 64) : Prop :=
  InRange (base m0) frameSize a ∨ InRange (reg m0 .rdi) 296 a

/-- The frame's base, in numbers. -/
theorem base_toNat (hS0 : frameSize ≤ (rspOf m0).toNat) :
    (base m0).toNat = (rspOf m0).toNat - frameSize := rsp_sub hS0

/-- The stack's bytes, the return address's included, are data memory and not the runtime's. -/
theorem stack_ok (hpre : RtPre rt S σ0 m0) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - S ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a := by
  obtain ⟨⟨hS0, hS1, hmap⟩, -, -, hscr, -⟩ := hpre
  have hlo := rsp_sub (x := rspOf m0) hS0
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by omega) (by omega)
  refine ⟨hmap i hi, hscr _ ?_⟩
  unfold scratchRet InRange
  rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- A byte of the outer stack is on the call's stack. -/
theorem scratchRet_of_out (hS : frameSize ≤ S) {a : BitVec 64}
    (h : InRange (rspOf m0 - BitVec.ofNat 64 S) (S - frameSize) a) : scratchRet m0 S a := by
  unfold scratchRet
  unfold InRange at h ⊢
  omega

/-- **A caller's object is the function's**: data memory, not the runtime's, off the call's
stack. -/
theorem ent_of_obj (hS : frameSize ≤ S) {b : BitVec 64} {n : Nat} (hmap : Mapped m0.dmem b n)
    (hown : ∀ i < n, ¬σ0.own (b + BitVec.ofNat 64 i))
    (hoff : ∀ i < n, ¬scratchRet m0 S (b + BitVec.ofNat 64 i)) {i : Nat} (hi : i < n) :
    Ent σ0 S m0 (b + BitVec.ofNat 64 i) :=
  ⟨hmap i hi, fun h ↦ h.elim (hown i hi) fun h ↦ hoff i hi (scratchRet_of_out hS h)⟩

/-- A frame byte is the function's. -/
theorem ent_frame (hpre : RtPre rt S σ0 m0) (hS : frameSize ≤ S) {i : Nat}
    (hi : i < frameSize + 8) : Ent σ0 S m0 (base m0 + BitVec.ofNat 64 i) := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hpre
  have hb := base_toNat (m0 := m0) (by omega)
  have ht : (base m0 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - frameSize + i := by
    rw [toNat_add_ofNat _ _ (by omega), hb]
  obtain ⟨hm, ho⟩ := stack_ok hpre (a := base m0 + BitVec.ofNat 64 i) (by omega) (by omega)
  refine ⟨hm, fun h ↦ h.elim ho fun h ↦ ?_⟩
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h
  omega

/-- A frame byte is on the call's stack. -/
theorem scratchRet_frame (hpre : RtPre rt S σ0 m0) (hS : frameSize ≤ S) {i : Nat}
    (hi : i < frameSize + 8) : scratchRet m0 S (base m0 + BitVec.ofNat 64 i) := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hpre
  have hb := base_toNat (m0 := m0) (by omega)
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by omega), hb]
  omega

/-- A range off the call's stack is apart from the frame. -/
theorem apart_frame (hpre : RtPre rt S σ0 m0) (hS : frameSize ≤ S) {b : BitVec 64} {n : Nat}
    (hn : 0 < n) (hoff : ∀ i < n, ¬scratchRet m0 S (b + BitVec.ofNat 64 i)) :
    Apart (base m0) (frameSize + 8) b n := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hpre
  have hb := base_toNat (m0 := m0) (by omega)
  by_contra h
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart (by decide) hn h
  obtain ⟨j, hj, rfl⟩ := addr_of_range h3 h4
  apply hoff j hj
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- A range apart from the GOT slots is apart from slot `l`. -/
theorem apart_got {a : BitVec 64} {n : Nat} (hn : 0 < n) (hnw : NoWrap a n) (hg : GotApart a n) {l : Label}
    (hl : l ∈ runtimeSyms) (hnwg : NoWrap (gotAddr l) 8) : Apart a n (gotAddr l) 8 := by
  unfold Apart
  unfold NoWrap at hnw hnwg
  by_contra h
  by_cases hle : a.toNat ≤ (gotAddr l).toNat
  · apply hg l hl 0 (by decide)
    rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
    omega
  · apply hg l hl (a.toNat - (gotAddr l).toNat) (by omega)
    rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
    omega

omit [Kraken.Labels] in
theorem memcpy_mem : "memcpy" ∈ runtimeSyms := by decide

omit [Kraken.Labels] in
theorem free_mem : "free" ∈ runtimeSyms := by decide

/-- **The regions of every cut**: not wrapping, the function's, pairwise apart. -/
theorem frame_facts {PR : ProgramRepr} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl : List HeapBlock} {ρ : Nat} (hpre : CpuProvePre PR rt S σ0 x program bl ρ m0)
    (hS : frameSize ≤ S) :
    (∀ q ∈ frameRs m0, NoWrap q.1 q.2 ∧ ∀ i < q.2, Ent σ0 S m0 (q.1 + BitVec.ofNat 64 i)) ∧
      (frameRs m0).Pairwise fun q q' ↦ Apart q.1 q.2 q'.1 q'.2 := by
  obtain ⟨hrt, -, -, -, -, -, -, -, -, -, hobjs, hgap⟩ := hpre
  obtain ⟨⟨hS0, hS1, -⟩, -, -, -, ⟨hgs, -, hgpair⟩, hgoff⟩ := id hrt
  have hb := base_toNat (m0 := m0) (by omega)
  obtain ⟨hmr, hnwr, hor⟩ := hobjs _ (List.mem_cons_self ..)
  have hgot : ∀ l ∈ runtimeSyms, NoWrap (gotAddr l) 8 ∧ ∀ i < 8,
      Ent σ0 S m0 (gotAddr l + BitVec.ofNat 64 i) := fun l hl ↦
    ⟨(hgs l hl).2.1, fun i hi ↦ ent_of_obj hS (hgs l hl).1.1 (hgs l hl).2.2
      (fun j hj ↦ hgoff l hl j hj) hi⟩
  have hmf : Apart (gotAddr "memcpy") 8 (gotAddr "free") 8 :=
    Or.symm (List.pairwise_iff_forall_sublist.mp hgpair (by decide : ["free", "memcpy"].Sublist runtimeSyms))
  refine ⟨?_, ?_⟩
  · simp only [frameRs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨by unfold NoWrap; omega, fun i hi ↦ ent_frame hrt hS hi⟩,
      ⟨hnwr, fun i hi ↦ ent_of_obj hS hmr (fun j hj ↦ (hor j hj).1) (fun j hj ↦ (hor j hj).2) hi⟩,
      hgot _ memcpy_mem, hgot _ free_mem⟩
  · simp only [frameRs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    exact ⟨⟨apart_frame hrt hS (by decide) fun j hj ↦ (hor j hj).2,
        apart_frame hrt hS (by decide) fun j hj ↦ hgoff _ memcpy_mem j hj,
        apart_frame hrt hS (by decide) fun j hj ↦ hgoff _ free_mem j hj⟩,
      ⟨apart_got (by simp) hnwr hgap memcpy_mem (hgs _ memcpy_mem).2.1,
        apart_got (by simp) hnwr hgap free_mem (hgs _ free_mem).2.1⟩, hmf⟩

end

/-! ## The cuts' regions and the function's bytes -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {m0 : MachineData}
  {PR : ProgramRepr} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}
  {ρ : Nat}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 :=
  entryG m0 frameSize (gotLabs ["memcpy", "free"])

theorem entry_regions (m0 : MachineData) : entry.regions (g0 m0) = frameRs m0 := by
  show [(g0 m0 17, frameSize + 8), (g0 m0 5, 296), (g0 m0 18, 8), (g0 m0 19, 8)] = _
  have h18 : g0 m0 18 = gotAddr "memcpy" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]; rfl
  have h19 : g0 m0 19 = gotAddr "free" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]; rfl
  rw [h18, h19, g0, entryG_low (by decide), entryG_low (by decide)]
  show [(fixedG m0 frameSize 17, frameSize + 8), (fixedG m0 frameSize Reg64.rdi.idx, 296), _, _] = _
  rw [fixedG_reg]
  rfl

/-- **The regions of a cut past the entry** are `frameRs`. -/
theorem mk_regions {i ret : Nat} {regs : List (Reg64 × Sym)} {words : List Write}
    {dirty : List (Nat × Nat × Nat)} {O : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {rel : Option (BitVec 64 → Prop)}
    (hA : At2 k m0 frameSize O H (mk i regs words dirty ret) P g st rel) :
    (mk i regs words dirty ret).regions g = frameRs m0 := by
  have h18 := hA.m.labels (gotLabel "memcpy") 2 rfl
  have h19 := hA.m.labels (gotLabel "free") 3 rfl
  have hb2 : ((mk i regs words dirty ret).envAt k g st.data).base 2 = g 18 :=
    Env.base_eq (env := (mk i regs words dirty ret).envAt k g st.data) (b := g 18) (n := 8) rfl
  have hb3 : ((mk i regs words dirty ret).envAt k g st.data).base 3 = g 19 :=
    Env.base_eq (env := (mk i regs words dirty ret).envAt k g st.data) (b := g 19) (n := 8) rfl
  rw [hb2] at h18
  rw [hb3] at h19
  have h17 : g 17 = base m0 := by unfold base; rw [← hA.fixed.base]; bv_omega
  show [(g 17, frameSize + 8), (g 5, 296), (g 18, 8), (g 19, 8)] = _
  rw [h17, h18, h19, show g 5 = reg m0 .rdi from hA.fixed.regs .rdi]
  rfl

/-- The ranges a walk may write: the frame below the return address, the result. -/
def okq (q : Nat × Nat × Nat) : Bool :=
  (q.1 == 0 && decide (q.2.2 ≤ frameSize)) || (q.1 == 1 && decide (q.2.2 ≤ 296))

/-- A byte a walk wrote is the function's writable memory. -/
theorem inLim_w0 {env : Env} (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)}
    (hL : L.all okq = true) {a : BitVec 64} (h : InLim env L a)
    (hnw : NoWrap (base m0) (frameSize + 8)) (hnwr : NoWrap (reg m0 .rdi) 296) : W0 m0 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  rw [he] at hb
  unfold NoWrap at hnw hnwr
  rcases q with ⟨_ | _ | r, lo, hi⟩ <;> simp [okq] at hq' <;> simp [frameRs] at hb
  · obtain ⟨rfl, rfl⟩ := hb
    refine .inl ?_
    rw [inRange_iff (by omega)]
    simp only at h1 h2
    omega
  · obtain ⟨rfl, rfl⟩ := hb
    refine .inr ?_
    rw [inRange_iff (by omega)]
    simp only at h1 h2
    omega

/-- **The function's writable bytes are its own**: the function's, none of a GOT slot's, on the
scratch stack or the result. -/
theorem w0_facts (hpre : CpuProvePre PR rt S σ0 x program bl ρ m0) (hS : frameSize ≤ S)
    {a : BitVec 64} (h : W0 m0 a) :
    Ent σ0 S m0 a ∧ (∀ l ∈ runtimeSyms, ∀ i < 8, a ≠ gotAddr l + BitVec.ofNat 64 i) ∧
      (scratch m0 S a ∨ InRange (reg m0 .rdi) 296 a) := by
  obtain ⟨hrt, -, -, -, -, -, -, -, -, -, hobjs, hgap⟩ := id hpre
  obtain ⟨⟨hS0, hS1, -⟩, -, -, -, -, hgoff⟩ := id hrt
  have hb := base_toNat (m0 := m0) (by omega)
  obtain ⟨hmr, hnwr, hor⟩ := hobjs _ (List.mem_cons_self ..)
  rcases h with h | h
  · rw [inRange_iff (by omega)] at h
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := base m0) (n := frameSize) h.1 h.2
    refine ⟨ent_frame hrt hS (by omega), fun l hl j hj he ↦ hgoff l hl j hj ?_, .inl ?_⟩
    · rw [← he]
      exact scratchRet_frame hrt hS (by omega)
    · unfold scratch
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by omega),
        hb]
      omega
  · unfold NoWrap at hnwr
    have h' := (inRange_iff hnwr).mp h
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := reg m0 .rdi) (n := 296) h'.1 h'.2
    exact ⟨ent_of_obj hS hmr (fun j hj ↦ (hor j hj).1) (fun j hj ↦ (hor j hj).2) hi,
      fun l hl j hj he ↦ hgap l hl j hj (he ▸ h), .inr h⟩

/-- A byte the runtime owned or that was not data memory at the entry is not the function's. -/
theorem not_ent {a : BitVec 64} (h : σ0.own a ∨ Unm m0 a) (he : Ent σ0 S m0 a) : False := by
  rcases h with h | h
  · exact he.2 (.inl h)
  · have := he.1
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- `RtAt` across writes to the function's bytes, none of the runtime's GOT slots. -/
theorem RtAt.frame {σ1 : RtState} {d d' : MachineData} (hrt : RtAt rt σ0 m0 σ1 d)
    {W : BitVec 64 → Prop} (hso : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem)
    (hW : ∀ a, W a → ¬(σ0.own a ∨ Unm m0 a))
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬W (gotAddr l + BitVec.ofNat 64 i)) :
    RtAt rt σ0 m0 σ1 d' :=
  ⟨rt.inv_frame σ1 _ _ hrt.1 fun a ha ↦ hso a fun hw ↦ hW a hw (hrt.2.2.2 a ha),
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt.2.1 hk,
    ⟨ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hrt.2.2.1.1 hso hgot, hrt.2.2.1.2⟩, hrt.2.2.2⟩

/-- `RtAt` across a walk's writes. -/
theorem RtAt.walk (hpre : CpuProvePre PR rt S σ0 x program bl ρ m0) (hS : frameSize ≤ S)
    {σ1 : RtState} {d d' : MachineData} (hrt : RtAt rt σ0 m0 σ1 d)
    (hso : SameOutside d.dmem d'.dmem (W0 m0)) (hk : Kept d.dmem d'.dmem) :
    RtAt rt σ0 m0 σ1 d' :=
  hrt.frame hso hk (fun _ h hf ↦ not_ent hf (w0_facts hpre hS h).1)
    fun l hl i hi h ↦ (w0_facts hpre hS h).2.1 l hl i hi rfl

/-- The runtime at the entry. -/
theorem rtAt_entry (hrt : RtPre rt S σ0 m0) : RtAt rt σ0 m0 σ0 m0 :=
  ⟨hrt.2.1, hrt.2.2.1, ⟨hrt.2.2.2.2.1, rfl, rfl⟩, fun _ h ↦ .inl h⟩

/-- A callee's stack is the function's call stack. -/
theorem scratchRet_callee (hrt : RtPre rt S σ0 m0) (hS : Sc + frameSize ≤ S) {d : MachineData}
    (hd : rspOf d = base m0) {a : BitVec 64} (ha : scratchRet d Sc a) : scratchRet m0 S a := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hrt
  have hb := base_toNat (m0 := m0) (by omega)
  unfold scratchRet at ha ⊢
  rw [hd] at ha
  rw [inRange_iff (by rw [rsp_sub (by omega), hb]; omega), rsp_sub (by omega), hb] at ha
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- A callee's scratch stack is the function's outer memory. -/
theorem scratch_out (hrt : RtPre rt S σ0 m0) (hS : Sc + frameSize ≤ S) {d : MachineData}
    (hd : rspOf d = base m0) {a : BitVec 64} (ha : scratch d Sc a) : Out σ0 S m0 a := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hrt
  have hb := base_toNat (m0 := m0) (by omega)
  unfold scratch at ha
  rw [hd, inRange_iff (by rw [rsp_sub (by omega), hb]; omega), rsp_sub (by omega), hb] at ha
  refine .inr ?_
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- A byte the function owns at the entry is still data memory: no call releases it. -/
theorem ent_kept {d : MachineData} (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem) {a : BitVec 64}
    (h : Ent σ0 S m0 a) : (d.dmem.get? a).isSome :=
  hk.getRt (fun ho ↦ h.2 (.inl ho)) h.1

/-- **A callee's precondition**: entered at the frame's base, the runtime at `σ1`. -/
theorem rtpre_callee (hrt : RtPre rt S σ0 m0) (hS : Sc + frameSize ≤ S) {d : MachineData}
    (hd : rspOf d = base m0) (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem) {σ1 : RtState}
    (h1 : RtAt rt σ0 m0 σ1 d) : RtPre rt Sc σ1 d := by
  obtain ⟨⟨hS0, hS1, hmap⟩, -, -, -, -, hoff⟩ := id hrt
  have hb := base_toNat (m0 := m0) (by omega)
  have hlo := rsp_sub (x := rspOf m0) hS0
  refine ⟨⟨by rw [hd, hb]; omega, by rw [hd, hb]; omega, fun i hi ↦ ?_⟩, h1.1, h1.2.1,
    fun a ha ho ↦ ?_, h1.2.2.1.1, fun l hl i hi h ↦ hoff l hl i hi (scratchRet_callee hrt hS hd h)⟩
  · have := hk.getRt (stack_ok hrt (by rw [toNat_add_ofNat _ _ (by omega), hlo]; omega)
      (by rw [toNat_add_ofNat _ _ (by omega), hlo]; omega)).2 (hmap (S - frameSize - Sc + i) (by omega))
    have he : base m0 - BitVec.ofNat 64 Sc + BitVec.ofNat 64 i =
        rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - frameSize - Sc + i) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by rw [rsp_sub (by omega), hb]; omega), rsp_sub (by omega), hb,
        toNat_add_ofNat _ _ (by omega), hlo]
      omega
    rw [hd, he]
    exact this
  · have hs := scratchRet_callee hrt hS hd ha
    unfold scratchRet at hs
    rw [inRange_iff (by omega), hlo] at hs
    obtain ⟨hm, hno⟩ := stack_ok hrt (a := a) (by omega) (by omega)
    rcases h1.2.2.2 a ho with h | h
    · exact hno h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

end

/-! ## Words, the model, the runtime's blocks -/

section
variable [Kraken.Labels]

/-- A mapped word is the number its bytes spell. -/
theorem word_toNat {d : DataMem} {a : BitVec 64} (hmap : Mapped d a 8) :
    (word d a).toNat = wordOf d a 8 := by
  have hget : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) =
      some ((d.get? (a + BitVec.ofNat 64 i)).getD 0) := fun i hi ↦ by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hmap i hi)
    rw [hy]
    rfl
  unfold word
  rw [loadInt_of_get? d a 8 _ hget, Option.getD_some, ofBytes_natCast, BitVec.ofInt_natCast,
    ← LibcWitness.wordOf_eq_ofBytes, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (LibcWitness.wordOf_lt _ _)]

/-- The number in 8 bytes holding a value's bytes is the value. -/
theorem wordOf_of_bytes {d : DataMem} {a v : BitVec 64}
    (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf v i)) : wordOf d a 8 = v.toNat :=
  (LibcWitness.wordAt_of_byteOf fun i hi ↦ by
    simp only [List.length_map, List.length_range] at hi
    simp only [List.getElem_map, List.getElem_range]
    exact h i hi).2

/-- **A word a leaf wrote**, as a number. -/
theorem wordOf_at {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {r : Nat} {b : BitVec 64} {n off : Nat} {v : Sym} (hb : env.regions[r]? = some (b, n))
    (hoff : off + 8 ≤ n) (hw : ∀ t < 8, findWrite r (off + t) S.mem = some (v, t)) :
    wordOf m.dmem (b + BitVec.ofNat 64 off) 8 = (v.eval env).toNat :=
  wordOf_of_bytes fun t ht ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hm.mem r b n hb (off + t) (by omega)]
    unfold memByte
    rw [hw t ht]

/-- **A word the cut knows**, as a number. -/
theorem wordOf_known {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {w : Write} (hw : w ∈ S.known) (hn : w.n = 8) :
    wordOf env.mem0 (env.base w.r + BitVec.ofNat 64 w.off) 8 = (w.v.eval env).toNat :=
  wordOf_of_bytes fun t ht ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hm.known w hw t (by omega)

omit [Kraken.Labels] in
/-- Blocks handed out since a call are handed out since the entry, memory kept between. -/
theorem owned_up {σ σ' : RtState} {m0 d : MachineData}
    (hk : KeptRel (rtRel σ.own) m0.dmem d.dmem)
    {bl : List HeapBlock} (h : Owned σ d σ' bl) : Owned σ m0 σ' bl :=
  ⟨h.1, fun b hb ↦ ⟨(h.2 b hb).1, (h.2 b hb).2.1, fun i hi ↦
    ((h.2 b hb).2.2 i hi).elim .inl fun h ↦ hk.isNoneRt h⟩⟩

end

section
variable {C : Callees (EntryTypes Trace Block)} {prog : LeanIsaProgram} {input : PublicInput}
  {program : ProverAsm.Model.Shim.Program} {hints : (EntryTypes Trace Block).Hints} {ρ : Nat}

/-- `cpu::prove`'s bytes at a rate outside `1..=4`. -/
theorem proveBytes_rate (h : ¬(1 ≤ ρ ∧ ρ ≤ 4)) :
    proveBytes C prog input program hints ρ = .error (.invalidRate ρ) := by
  unfold proveBytes ProverAsm.Model.Orch.prove
  simp only [h, not_false_eq_true, ↓reduceIte]

/-- `cpu::prove`'s bytes on a run's error. -/
theorem proveBytes_err (hρ : 1 ≤ ρ ∧ ρ ≤ 4) {e : (EntryTypes Trace Block).ExecError}
    (he : (C.executeWith program hints (input.word0, input.word1)).1 = .error e) :
    proveBytes C prog input program hints ρ = .error (.execution e) := by
  unfold proveBytes ProverAsm.Model.Orch.prove
  simp only [hρ, and_self, not_true_eq_false, ↓reduceIte]
  change (C.4 program hints (input.word0, input.word1)).1 = _ at he
  simp only [he]

/-- `cpu::prove`'s bytes on a run: `prove_execution`'s. -/
theorem proveBytes_ok (hρ : 1 ≤ ρ ∧ ρ ≤ 4) {e : Execution (EntryTypes Trace Block)}
    (he : (C.executeWith program hints (input.word0, input.word1)).1 = .ok e) :
    proveBytes C prog input program hints ρ =
      proveExecBytes C prog input program e (C.executeWith program hints
        (input.word0, input.word1)).2 ρ := by
  unfold proveBytes ProverAsm.Model.Orch.prove proveExecBytes
  simp only [hρ, and_self, not_true_eq_false, ↓reduceIte]
  change (C.4 program hints (input.word0, input.word1)).1 = _ at he
  simp only [he]
  cases proveExecution C program e (C.executeWith program hints (input.word0, input.word1)).2
    (input.word0, input.word1) ρ with
  | error => simp only
  | ok r =>
    obtain ⟨S, _⟩ := r
    simp only
    cases transcriptBytes prog input S <;> rfl

end

/-- `x - 1 < 4`, as `x + (2^64 - 1)`, without `2^64`-sized arithmetic. -/
theorem dec_lt4 (x : BitVec 64) :
    (x + BitVec.ofNat 64 18446744073709551615).toNat < 4 ↔ 1 ≤ x.toNat ∧ x.toNat ≤ 4 := by
  by_cases h0 : x = 0#64
  · subst h0
    decide
  · have hx0 : x.toNat ≠ 0 := fun h ↦ h0 (BitVec.eq_of_toNat_eq (by simp [h]))
    have h1 : 1#64 ≤ x := by
      rw [BitVec.le_def, BitVec.toNat_ofNat]
      omega
    rw [show BitVec.ofNat 64 18446744073709551615 = -1#64 by decide, ← BitVec.sub_eq_add_neg,
      BitVec.toNat_sub_of_le h1, BitVec.toNat_ofNat]
    omega

/-- The rate's test: `rate - 1 < 4`. -/
theorem rate_spec [Kraken.Labels] {env : Env} :
    (SBool.cmp .ult .W64 (.bin .add .W64 (.var 9) (.lit 18446744073709551615)) (.lit 4)).eval env =
      decide (1 ≤ (env.vars 9).toNat ∧ (env.vars 9).toNat ≤ 4) := by
  -- rewrites, not a defeq check: the kernel's unfolding of the literals recurses too deep
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.ult,
    BitVec.toNat_ofNat]
  exact decide_eq_decide.mpr (dec_lt4 _)

/-! ## The entry -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {m0 : MachineData}
  {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {XR : ExecRepr Trace Block}
  {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat}

/-- The regions of an environment that are `frameRs` are the function's bytes. -/
theorem regions_ent (hpre : CpuProvePre PR rt S σ0 x program bl ρ m0) (hS : frameSize ≤ S)
    {rs : List (BitVec 64 × Nat)} (he : rs = frameRs m0) {r : Nat} {b : BitVec 64} {n : Nat}
    (h : rs[r]? = some (b, n)) : NoWrap b n ∧ ∀ i < n, Ent σ0 S m0 (b + BitVec.ofNat 64 i) := by
  rw [he] at h
  exact (frame_facts hpre hS).1 _ (List.mem_of_getElem? h)

theorem entry_wf (hpre : CpuProvePre PR rt S σ0 x program bl ρ m0) (hS : frameSize ≤ S) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  have he : (entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions m0
  obtain ⟨h1, h2⟩ := frame_facts hpre hS
  exact wfro_of (by rw [he]; exact fun q hq ↦ (h1 q hq).1)
    (by rw [he]; exact fun q hq i hi ↦ ((h1 q hq).2 i hi).1) (by rw [he]; exact h2)

/-- **The entry.** -/
theorem entry_at (hpre : CpuProvePre PR rt S σ0 x program bl ρ m0) (hS : frameSize ≤ S) :
    At2 k m0 frameSize (Out σ0 S m0) NoH entry (fun _ d ↦ d.df = false) (g0 m0)
      ⟨m0, Host.addrOf k⟩ :=
  At2.entry2 (rest := [(5, 296)]) (labs := gotLabs ["memcpy", "free"])
    (lw := gotWords 1 ["memcpy", "free"]) (ret := 23) (ro := gotRo 1 2) (entry_wf hpre hS)
    (entryGot_words (rest := [(5, 296)]) (syms := ["memcpy", "free"]) (ret := 23) (k := k)
      (fun l hl i hi ↦ (hpre.1.gotAt (by decide : ["free", "memcpy"].Sublist runtimeSyms)
        (areas := []) (fun _ h ↦ by cases h)).1.byte
        (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hl ⊢; exact hl.symm) hi))
    (fun _ _ _ hr i hi ↦ (regions_ent hpre hS (entry_regions m0) hr).2 i hi |>.2) hpre.2.1

/-- The frame's region in an environment whose regions are `frameRs`. -/
theorem region0 {env : Env} (he : env.regions = frameRs m0) :
    env.regions[0]? = some (base m0, frameSize + 8) := by rw [he]; rfl

/-- The result's region. -/
theorem region1 {env : Env} (he : env.regions = frameRs m0) :
    env.regions[1]? = some (reg m0 .rdi, 296) := by rw [he]; rfl

/-- The frame's base in such an environment. -/
theorem base0 {env : Env} (he : env.regions = frameRs m0) : env.base 0 = base m0 :=
  Env.base_eq (region0 he)

/-- A range of the frame's bytes is a range of region `0`. -/
theorem inLim_frame (hpre : CpuProvePre PR rt S σ0 x program bl ρ m0) (hS : frameSize ≤ S)
    {env : Env} (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)} {o n : Nat}
    (hq : (0, o, o + n) ∈ L) {a : BitVec 64} (h : InRange (base m0 + BitVec.ofNat 64 o) n a)
    (hn : 0 < n) (hon : o + n ≤ frameSize + 8) : InLim env L a := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hpre.1
  have hfs : frameSize = 1024 := rfl
  have hb := base_toNat (m0 := m0) (by omega)
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega)] at h
  exact ⟨_, hq, base m0, frameSize + 8, region0 he, show (base m0).toNat + o ≤ a.toNat by omega,
    show a.toNat < (base m0).toNat + (o + n) by omega⟩

/-- A byte a walk wrote is the function's writable memory. -/
theorem inLim_w0' (hpre : CpuProvePre PR rt S σ0 x program bl ρ m0) (hS : frameSize ≤ S)
    {env : Env} (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)}
    (hL : L.all okq = true) {a : BitVec 64} (h : InLim env L a) : W0 m0 a :=
  inLim_w0 he hL h ((frame_facts hpre hS).1 _ (List.mem_cons_self ..)).1
    ((frame_facts hpre hS).1 (reg m0 .rdi, 296) (by simp [frameRs])).1

/-- **A frame object of a callee**: `n` bytes from the frame's offset `o ≥ 8`, mapped, not
wrapping, not the runtime's, off the callee's stack. -/
theorem frame_obj (hpre : CpuProvePre PR rt S σ0 x program bl ρ m0) (hS : Sc + frameSize ≤ S)
    {d : MachineData} (hd : rspOf d = base m0) (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem) {σ1 : RtState}
    (h1 : ∀ a, σ1.own a → σ0.own a ∨ Unm m0 a) {o n : Nat} (ho : 8 ≤ o) (hn : 0 < n)
    (hon : o + n ≤ frameSize + 8) :
    Mapped d.dmem (base m0 + BitVec.ofNat 64 o) n ∧ NoWrap (base m0 + BitVec.ofNat 64 o) n ∧
      ∀ i < n, ¬σ1.own (base m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
        ¬scratchRet d Sc (base m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hpre.1
  have hfs : frameSize = 1024 := rfl
  have hb := base_toNat (m0 := m0) (by omega)
  have hent : ∀ i < n, Ent σ0 S m0 (base m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun i hi ↦ by rw [addr_add]; exact ent_frame hpre.1 (by omega) (by omega)
  refine ⟨fun i hi ↦ ent_kept hk (hent i hi), by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega,
    fun i hi ↦ ⟨fun h ↦ not_ent (h1 _ h) (hent i hi), fun h ↦ ?_⟩⟩
  unfold scratchRet at h
  rw [hd, addr_add, inRange_iff (by rw [rsp_sub (by omega), hb]; omega), rsp_sub (by omega), hb,
    toNat_add_ofNat _ _ (by omega), hb] at h
  omega

/-- **A caller's object of a callee**: off the function's stack, so off the callee's. -/
theorem caller_obj (hpre : CpuProvePre PR rt S σ0 x program bl ρ m0) (hS : Sc + frameSize ≤ S)
    {d : MachineData} (hd : rspOf d = base m0) (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem) {σ1 : RtState}
    (h1 : ∀ a, σ1.own a → σ0.own a ∨ Unm m0 a) {q : BitVec 64 × Nat}
    (hq : q ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)]) :
    Mapped d.dmem q.1 q.2 ∧ NoWrap q.1 q.2 ∧ ∀ i < q.2, ¬σ1.own (q.1 + BitVec.ofNat 64 i) ∧
      ¬scratchRet d Sc (q.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hmap, hnw, ho⟩ := hpre.2.2.2.2.2.2.2.2.2.2.1 q hq
  refine ⟨fun i hi ↦ hk.getRt (ho i hi).1 (hmap i hi), hnw, fun i hi ↦ ⟨fun h ↦ ?_, fun h ↦
    (ho i hi).2 (scratchRet_callee hpre.1 hS hd h)⟩⟩
  rcases h1 _ h with h | h
  · exact (ho i hi).1 h
  · have := hmap i hi
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- A byte off the function's stack is kept by writes to the frame. -/
theorem keep_off (hpre : CpuProvePre PR rt S σ0 x program bl ρ m0) (hS : frameSize ≤ S)
    {env : Env} (he : env.regions = frameRs m0) {d d' : DataMem} {L : List (Nat × Nat × Nat)}
    (hso : SameOutside d d' (InLim env L))
    (hL : L.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ frameSize)) = true) {a : BitVec 64}
    (ha : ¬scratchRet m0 S a) : d'.get? a = d.get? a := by
  refine hso a fun h ↦ ha ?_
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  obtain ⟨hr, hhi⟩ := hq'
  rw [hr, region0 he, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hpre.1
  have hfs : frameSize = 1024 := rfl
  have hbt := base_toNat (m0 := m0) (by omega)
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := base m0) (a := a) (n := frameSize) (by omega) (by omega)
  exact scratchRet_frame hpre.1 hS (by omega)

/-- **A `ret` leaf**: the return, DF clear, the runtime at `σ1`, `RtPostW` with the result as the
gift; the leaf wrote only the function's writable bytes. -/
theorem exit_rt (hpre : CpuProvePre PR rt S σ0 x program bl ρ m0) (hS : frameSize ≤ S)
    {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} {S' : SState} {lim : List (Nat × Nat × Nat)}
    (hA : At2 k m0 frameSize (Out σ0 S m0) NoH c P g st (rtRel σ0.own)) (hreg : c.regions g = frameRs m0)
    (hm : Match (c.envAt k g st.data) S' st'.data)
    (hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (c.envAt k g st.data)))
    (hok : exitOk frameSize c.toCut S' (.var 16) lim = true)
    (hL : (c.dirty ++ lim).all okq = true) (hdf : st.data.df = false) {σ1 : RtState}
    (hrt : RtAt rt σ0 m0 σ1 st.data) :
    st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ st'.data.df = false ∧
      RtPostW rt S σ0 σ1 (InRange (reg m0 .rdi) 296) m0 st'.data ∧
      SameOutside st.data.dmem st'.data.dmem (W0 m0) := by
  obtain ⟨h1, h2, h3, h4⟩ := hA.exit hm hpc hok
  have hwl : writesWithin S' lim = true := by
    simp only [exitOk, Bool.and_eq_true] at hok
    exact hok.2
  obtain ⟨hff, -⟩ := frame_facts hpre hS
  have hnw0 := (hff _ (List.mem_cons_self ..)).1
  have hnw1 := (hff (reg m0 .rdi, 296) (by simp [frameRs])).1
  have hW : ∀ {L : List (Nat × Nat × Nat)}, L.all okq = true → ∀ a,
      InLim (c.envAt k g st.data) L a → W0 m0 a := fun hL' a h ↦ inLim_w0 hreg hL' h hnw0 hnw1
  have hlimq : lim.all okq = true := by
    rw [List.all_eq_true] at hL ⊢
    exact fun q hq ↦ hL q (List.mem_append_right _ hq)
  have hso := (hm.sameOutside_within hA.wf hwl).mono (hW hlimq)
  have hrt' := hrt.walk hpre hS hso (hm.kept_ro hA.wf)
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hpre.1
  refine ⟨h1, h2, hm.df.trans hdf, ⟨⟨rtPost_saved h3 fun _ h ↦ h, hrt'.1, hrt'.2.1, h4.mono fun a h ↦ ?_,
    fun a ha ↦ ?_, hrt'.2.2.1⟩, fun a ha ↦ ?_⟩, hso⟩
  · rcases h with h | h | h | h
    · rcases (w0_facts hpre hS (hW hL a h)).2.2 with h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
    · exact h.elim
    · rcases h with h | h
      · exact .inl h
      · refine .inr (.inl ?_)
        unfold scratch
        unfold InRange at h ⊢
        omega
    · exact .inr (.inr (.inr h))
  · rcases hrt'.2.2.2 a ha with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · exact hrt'.2.2.2 a ha

/-- The ghosts at the entry: the rate's and the arguments'. -/
theorem g0_reg (r : Reg64) : g0 m0 r.idx = reg m0 r := by
  unfold g0
  rw [entryG_low (by cases r <;> decide)]
  exact fixedG_reg m0 frameSize r

/-- **The entry's walk**: a rate outside `1..=4` returns `InvalidRate`; else the call of
`execute_with`. -/
theorem entry_step (hp : Placed code k) (hex : ExecuteWithSpec PR C XR rt Sc x)
    (hS : Sc + frameSize ≤ S) (hpre : CpuProvePre PR rt S σ0 x program bl (reg m0 .r9).toNat m0) :
    Eventually (step1 Host.exe) (fun st' ↦ Done C rt S σ0 m0 x program st' ∨ AtAllocFailure st' ∨
      ∃ g', At2 k m0 frameSize (Out σ0 S m0) NoH afterExec (RunP XR C rt σ0 m0 x program 384) g' st' (rtRel σ0.own))
      ⟨m0, Host.addrOf k⟩ := by
  have hS1 : frameSize ≤ S := by omega
  have hA := (entry_at (k := k) hpre hS1).toRel (rel := rtRel σ0.own)
  have hreg : (entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions m0
  have hrate : ∀ {b : Bool}, (SBool.cmp .ult .W64 (.bin .add .W64 (.var 9)
      (.lit 18446744073709551615)) (.lit 4)).eval (entry.envAt k (g0 m0) m0) = b →
      b = decide (1 ≤ (reg m0 .r9).toNat ∧ (reg m0 .r9).toNat ≤ 4) := fun h ↦ by
    have h9 : (entry.envAt k (g0 m0) m0).vars 9 = reg m0 .r9 := g0_reg .r9
    rw [← h]
    simp only [rate_spec, h9]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨?_, ?_, trivial⟩
  · -- a rate outside `1..=4`: `InvalidRate`
    intro st' ⟨hm, hc, hpc⟩
    have hc1 : (SBool.not _).eval (entry.envAt k (g0 m0) m0) = true := hc.1
    simp only [SBool.eval, Bool.not_eq_true'] at hc1
    have hρ := of_decide_eq_false (hrate hc1).symm
    obtain ⟨h1, h2, hdf', hpost, -⟩ := exit_rt hpre hS1 hA hreg hm hpc
      (lim := [(0, 0, frameSize), (1, 0, 16)]) (by heavy_decide) (by heavy_decide) hA.p
      (rtAt_entry hpre.1)
    have hw := wordOf_at hm (region1 hreg) (off := 0) (v := .lit 9223372036854775808) (by decide)
      (by heavy_decide)
    refine .done _ (.inl ⟨h1, h2, σ0, hpost, hdf', fun _ h _ ↦ h, [], ?_,
      List.nodup_nil, fun _ h ↦ absurd h (List.not_mem_nil)⟩)
    rw [proveBytes_rate hρ]
    exact ⟨hw, rfl⟩
  · -- the call of `execute_with`
    intro st1 ⟨hm, hc, hpc⟩
    have hc1 : (SBool.not _).eval (entry.envAt k (g0 m0) m0) = false := hc.1
    simp only [SBool.eval, Bool.not_eq_false'] at hc1
    have hρ := of_decide_eq_true (hrate hc1).symm
    have hfs : frameSize = 1024 := rfl
    obtain ⟨⟨hS0, -, -⟩, -⟩ := id hpre.1
    have hb0 := base0 hreg
    have hrsp : rspOf st1.data = base m0 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) (by heavy_decide)]
      show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 0 = _
      rw [hb0]
      exact BitVec.add_zero _
    have hk1 : Kept m0.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk1r : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := Kept.toRel hk1
    have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, frameSize)]) (by heavy_decide)
    have hkeep : ∀ a, ¬scratchRet m0 S a → st1.data.dmem.get? a = m0.dmem.get? a :=
      fun a ha ↦ keep_off hpre hS1 hreg hso1 (by decide) ha
    have hrt1 : RtAt rt σ0 m0 σ0 st1.data := (rtAt_entry hpre.1).walk hpre hS1
      (hso1.mono fun a h ↦ inLim_w0' hpre hS1 hreg (by decide) h) hk1
    have hrdi : reg st1.data .rdi = base m0 + BitVec.ofNat 64 384 := by
      show st1.data.regs.get64 .rdi = _
      rw [hm.regs .rdi (.ptr 0 384) (by heavy_decide)]
      show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 384 = _
      rw [hb0]
      rfl
    have hr9 : reg st1.data .r9 = base m0 + BitVec.ofNat 64 8 := by
      show st1.data.regs.get64 .r9 = _
      rw [hm.regs .r9 (.ptr 0 8) (by heavy_decide)]
      show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 8 = _
      rw [hb0]
      rfl
    have hrsi : reg st1.data .rsi = reg m0 .rsi :=
      (hm.regs .rsi (.var Reg64.rsi.idx) (by heavy_decide)).trans (g0_reg .rsi)
    have hrdx : reg st1.data .rdx = reg m0 .rdx :=
      (hm.regs .rdx (.var Reg64.rdx.idx) (by heavy_decide)).trans (g0_reg .rdx)
    have hrcx : reg st1.data .rcx = reg m0 .rcx :=
      (hm.regs .rcx (.var Reg64.rcx.idx) (by heavy_decide)).trans (g0_reg .rcx)
    have hr8 : reg st1.data .r8 = reg m0 .r8 :=
      (hm.regs .r8 (.var Reg64.r8.idx) (by heavy_decide)).trans (g0_reg .r8)
    obtain ⟨-, -, hprog, hlive, hoffs, -, ⟨wbl, hwit, hwoff⟩, hlen, hpub, -, hobjs, -⟩ := id hpre
    have hoffO : ∀ q ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)], ∀ i < q.2,
        ¬scratchRet m0 S (q.1 + BitVec.ofNat 64 i) := fun q hq i hi ↦ ((hobjs q hq).2.2 i hi).2
    have hPre : ExecuteWithPre PR rt Sc σ0 x program bl st1.data := by
      refine ⟨rtpre_callee hpre.1 hS hrsp hk1r hrt1, hm.df.trans hA.p, ?_, hlive,
        fun b hb i hi h ↦ hoffs b hb i hi (scratchRet_callee hpre.1 hS hrsp h), ?_,
        ⟨wbl, fun d' hd' ↦ ?_, fun b hb i hi h ↦ hwoff b hb i hi (scratchRet_callee hpre.1 hS hrsp h)⟩,
        by rw [hrcx]; exact hlen, fun j hj ↦ ?_, ?_, ?_, fun q hq ↦ ?_⟩
      · rw [hrsi]
        exact ProgramRepr.programAt_copy hprog
          (fun i hi ↦ hkeep _ (hoffO _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) i hi)) fun b hb i hi ↦ hkeep _ (hoffs b hb i hi)
      · rw [hrdx]
        exact hwit _ fun b hb i hi ↦ hkeep _ (hwoff b hb i hi)
      · rw [hrdx]
        exact hwit d' fun b hb i hi ↦ (hd' b hb i hi).trans (hkeep _ (hwoff b hb i hi))
      · rw [hr8, ← hpub j hj]
        unfold fieldOf
        exact wordOf_congr fun t ht ↦ by
          rw [addr_add, hkeep _ (hoffO _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) _ (by omega))]
      · have hv := wordOf_at hm (region0 hreg) (off := 8 + 8 * 0) (v := .lit 0) (by decide)
          (by heavy_decide)
        rw [hr9]
        unfold fieldOf
        rw [addr_add, hv]
        rfl
      · have hv := wordOf_at hm (region0 hreg) (off := 8 + 8 * 2) (v := .lit 0) (by decide)
          (by heavy_decide)
        rw [hr9]
        unfold fieldOf
        rw [addr_add, hv]
        rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · rw [hrdi]
          exact frame_obj hpre hS hrsp hk1r (fun _ h ↦ .inl h) (o := 384) (n := 296) (by decide)
            (by decide) (by decide)
        · rw [hrsi]
          exact caller_obj hpre hS hrsp hk1r (fun _ h ↦ .inl h) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        · rw [hr8]
          exact caller_obj hpre hS hrsp hk1r (fun _ h ↦ .inl h) (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        · rw [hr9]
          exact frame_obj hpre hS hrsp hk1r (fun _ h ↦ .inl h) (o := 8) (n := 24) (by decide)
            (by decide) (by decide)
    refine Eventually.mono (At2.callS (Stp := AtAllocFailure) (H' := NoH) hA hm hpc
      (Pc := ExecuteWithPre PR rt Sc σ0 x program bl)
      (Qc := ExecuteWithPostM C XR rt Sc σ0 x program) (hex σ0 program bl) hPre rfl
      (σ := []) (res := []) (resM := [(0, 8, 20), (0, 16, 21), (0, 24, 22)]) (p := 4)
      (lim := [(0, 0, frameSize)]) (clim := [(0, 8, 32), (0, 384, 680)]) (cp := [])
      (Rc := fun a ↦ σ0.own a ∨ scratch st1.data Sc a ∨ (st1.data.dmem.get? a).isNone)
      (B := afterExec) (P' := RunP XR C rt σ0 m0 x program 384) (by heavy_decide) ?_)
      fun st2 h ↦ h.elim (fun h ↦ .inr (.inr ⟨_, h⟩)) fun h ↦ .inr (.inl h)
    intro st2 hq
    obtain ⟨σ', ⟨hpost, hown'⟩, hdf2, -, hkl, ebl, kbl, hvec, hO, hrun⟩ := hq
    have hk2 : KeptRel (rtRel σ0.own) m0.dmem st2.data.dmem :=
      hk1r.trans_rt hpost.keep (fun _ h ↦ h) fun _ h ↦ .inl h
    refine ⟨⟨hpost.2.2.2.1.mono fun a h ↦ ?_, fun a h ↦ ?_, fun r b n hr i hi h ↦ ?_,
        hpost.keep.map_rt (f := fun R a ↦ (σ0.own a ∨ scratch st1.data Sc a ∨
          (st1.data.dmem.get? a).isNone) ∧ (R a ∨ Unm m0 a)) fun _ h ↦ ⟨.inl h, .inl h⟩,
        hpost.1.1⟩,
      (fun c hc ↦ by cases hc), fresh2_none (by decide : afterExec.rs.length ≤ 4),
      (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq),
      fun a h ↦ .inl (covered_all (ex := exOf [] [(0, 8, 20), (0, 16, 21), (0, 24, 22)])
        (gC_gok _ _ _ _ _) (by heavy_decide) (h.elim id False.elim)), ?_⟩
    · -- the callee's footprint
      rcases h with h | h | h | h
      · exact .inr (.inl (.inl h))
      · exact .inr (.inl (.inr (.inl h)))
      · rcases h with h | h
        · rw [hrdi] at h
          exact .inl (inLim_frame hpre hS1 hreg (o := 384) (n := 296)
            (by decide) h (by decide) (by decide))
        · rw [hr9] at h
          exact .inl (inLim_frame hpre hS1 hreg (o := 8) (n := 24) (by decide) h (by decide)
            (by decide))
      · exact .inr (.inl (.inr (.inr h)))
    · rcases h with h | h | h
      · exact .inl (.inl h)
      · exact .inl (scratch_out hpre.1 hS hrsp h)
      · exact .inr (unm_of_kept hk1 h)
    · have he := (regions_ent hpre hS1 hreg hr).2 i hi
      rcases h with h | h | h
      · exact he.2 (.inl h)
      · exact he.2 (scratch_out hpre.1 hS hrsp h)
      · have := hk1 _ he.1
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
    · -- `RunP` at the slot
      rw [hr9] at hvec
      rw [hrdi] at hrun
      obtain ⟨hle, hcap, hlanes, hkbl⟩ := hvec
      have hf : ∀ j < 3, (word st2.data.dmem (base m0 + BitVec.ofNat 64 (8 + 8 * j))).toNat =
          fieldOf st2.data.dmem (base m0 + BitVec.ofNat 64 8) j := fun j hj ↦ by
        rw [word_toNat fun i hi ↦ by
          rw [addr_add]; exact ent_kept hk2 (ent_frame hpre.1 hS1 (by omega))]
        unfold fieldOf
        rw [addr_add]
      have h20 : (gC [] [] [(0, 8, 20), (0, 16, 21), (0, 24, 22)] (entry.envAt k (g0 m0) m0)
          st2.data 20).toNat = fieldOf st2.data.dmem (base m0 + BitVec.ofNat 64 8) 0 := by
        show (word st2.data.dmem ((entry.envAt k (g0 m0) m0).base 0 + BitVec.ofNat 64 8)).toNat = _
        rw [hb0]
        exact hf 0 (by decide)
      have h21 : (gC [] [] [(0, 8, 20), (0, 16, 21), (0, 24, 22)] (entry.envAt k (g0 m0) m0)
          st2.data 21).toNat = fieldOf st2.data.dmem (base m0 + BitVec.ofNat 64 8) 1 := by
        show (word st2.data.dmem ((entry.envAt k (g0 m0) m0).base 0 + BitVec.ofNat 64 16)).toNat = _
        rw [hb0]
        exact hf 1 (by decide)
      have h22 : (gC [] [] [(0, 8, 20), (0, 16, 21), (0, 24, 22)] (entry.envAt k (g0 m0) m0)
          st2.data 22).toNat = fieldOf st2.data.dmem (base m0 + BitVec.ofNat 64 8) 2 := by
        show (word st2.data.dmem ((entry.envAt k (g0 m0) m0).base 0 + BitVec.ofNat 64 24)).toNat = _
        rw [hb0]
        exact hf 2 (by decide)
      rw [← h21, ← h22, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hlanes
      rw [← h20, ← h21] at hkbl
      rw [← h20, ← h22] at hle
      rw [← h20] at hcap
      exact ⟨hdf2, hρ.1, hρ.2, σ', ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2,
        fun a ha ↦ (hown' a ha).imp_right (unm_of_kept hk1)⟩, hkl, ebl, kbl, owned_up hk1r hO,
        hle, hcap, hlanes, hkbl, hrun⟩

end

/-! ## Bytes across the walks -/

/-- The newest write covering a byte is one of the writes. -/
theorem findWrite_some {r i : Nat} {ws : List Write} {v : Sym} {t : Nat}
    (h : findWrite r i ws = some (v, t)) :
    ∃ w ∈ ws, w.r = r ∧ w.off ≤ i ∧ i < w.off + w.n ∧ w.v = v ∧ t = i - w.off := by
  induction ws with
  | nil => cases h
  | cons w ws ih =>
    unfold findWrite at h
    split at h
    · rename_i hw
      cases h
      exact ⟨w, List.mem_cons_self .., hw.1, hw.2.1, hw.2.2, rfl, rfl⟩
    · obtain ⟨w', hw', h'⟩ := ih h
      exact ⟨w', List.mem_cons_of_mem _ hw', h'⟩

/-- **A copy in a walk**: the leaf `S` wrote bytes `[dst, dst + n)` of region `rd` with the
words the cut knows at bytes `[src, src + n)` of region `rs`, which it did not write. -/
def copyOk (S : SState) (rd dst rs src n : Nat) : Bool :=
  (List.range n).all fun t ↦ findWrite rs (src + t) S.mem == none &&
    match findWrite rs (src + t) S.known with
    | some p => findWrite rd (dst + t) S.mem == some p
    | none => false

/-- A copy's bytes: the leaf's destination holds the cut's source, which the leaf kept. -/
theorem leaf_copy [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {rd dst rs src n : Nat} {bd bs : BitVec 64} {nd ns : Nat}
    (hd : env.regions[rd]? = some (bd, nd)) (hs : env.regions[rs]? = some (bs, ns))
    (hdn : dst + n ≤ nd) (hsn : src + n ≤ ns) (h : copyOk S rd dst rs src n = true) {t : Nat}
    (ht : t < n) :
    m.dmem.get? (bd + BitVec.ofNat 64 (dst + t)) = env.mem0.get? (bs + BitVec.ofNat 64 (src + t)) ∧
      m.dmem.get? (bs + BitVec.ofNat 64 (src + t)) =
        env.mem0.get? (bs + BitVec.ofNat 64 (src + t)) := by
  have hc := List.all_eq_true.mp h t (List.mem_range.mpr ht)
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨hnone, hk⟩ := hc
  have hsm := hm.mem rs bs ns hs (src + t) (by omega)
  unfold memByte at hsm
  rw [hnone] at hsm
  refine ⟨?_, hsm⟩
  rw [hm.mem rd bd nd hd (dst + t) (by omega)]
  unfold memByte
  split at hk
  · rename_i p hp
    rw [beq_iff_eq] at hk
    rw [hk]
    obtain ⟨v, i⟩ := p
    obtain ⟨w, hw, hwr, hlo, hhi, rfl, rfl⟩ := findWrite_some hp
    have := hm.known w hw (src + t - w.off) (by omega)
    rw [hwr, Env.base_eq hs, show w.off + (src + t - w.off) = src + t by omega] at this
    exact this.symm
  · cases hk

/-- A word read through a moved range. -/
theorem wordOf_move {d d' : DataMem} {a a' : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    ProverAsm.Runtime.wordOf d' a' n = ProverAsm.Runtime.wordOf d a n := by
  unfold ProverAsm.Runtime.wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [h i (List.mem_range.mp hi)]

/-- A field read through a moved range. -/
theorem fieldOf_move {d d' : DataMem} {a a' : BitVec 64} {N j : Nat}
    (h : ∀ i < N, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hj : 8 * j + 8 ≤ N) : fieldOf d' a' j = fieldOf d a j := by
  unfold fieldOf
  exact wordOf_move fun i hi ↦ by rw [addr_add, addr_add]; exact h _ (by omega)

/-- A field `8` bytes further is the next one. -/
theorem fieldOf_succ (d : DataMem) (a : BitVec 64) (o j : Nat) :
    fieldOf d (a + BitVec.ofNat 64 (o + 8)) j = fieldOf d (a + BitVec.ofNat 64 o) (j + 1) := by
  unfold fieldOf
  rw [addr_add, addr_add]
  congr 3
  omega

/-- The first field. -/
theorem fieldOf_zero (d : DataMem) (a : BitVec 64) : fieldOf d a 0 = wordOf d a 8 := by
  unfold fieldOf
  simp

/-- `Execution`'s error does not read memory past its fields. -/
theorem resultAt_exec {T : Types} {pcOf : T.ExecError → Nat}
    {faultOf : T.ExecError → ProverAsm.Model.Execute.Fault} {f : Nat → Nat} {d d' : DataMem}
    {e : T.ExecError} {bl : List HeapBlock}
    (h : ResultAt pcOf faultOf f d (.error (.execution e)) bl) :
    ResultAt pcOf faultOf f d' (.error (.execution e)) bl := by
  simpa only [ResultAt] using h

/-- Blocks handed out since a call are handed out since the entry. -/
theorem owned_trans {σ0 σ1 σ2 : RtState} {m0 d : MachineData}
    (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem) (h1 : ∀ a, σ1.own a → σ0.own a ∨ Unm m0 a) {bl : List HeapBlock}
      (h : Owned σ1 d σ2 bl) :
    Owned σ0 m0 σ2 bl :=
  ⟨h.1, fun b hb ↦ ⟨(h.2 b hb).1, (h.2 b hb).2.1, fun i hi ↦
    ((h.2 b hb).2.2 i hi).elim (h1 _) fun h ↦ hk.isNoneRt h⟩⟩

/-- Some of the blocks handed out. -/
theorem owned_sub {σ σ' : RtState} {m : MachineData} {bl bl' : List HeapBlock}
    (h : Owned σ m σ' bl) (hs : bl'.Sublist bl) : Owned σ m σ' bl' :=
  ⟨h.1.sublist hs, fun b hb ↦ h.2 b (hs.subset hb)⟩

/-- A byte of a block handed out since the entry was the runtime's or not data memory then. -/
theorem owned_fr {σ0 σ1 : RtState} {m0 : MachineData} {bl : List HeapBlock}
    (h : Owned σ0 m0 σ1 bl) {b : HeapBlock} (hb : b ∈ bl) {i : Nat} (hi : i < b.2) :
    σ0.own (b.1 + BitVec.ofNat 64 i) ∨ Unm m0 (b.1 + BitVec.ofNat 64 i) :=
  (h.2 b hb).2.2 i hi

/-- A block live at the entry is none handed out since. -/
theorem not_mem_owned {σ0 σ1 : RtState} {m0 : MachineData} (hla : LiveApart σ0 m0.dmem)
    {b : HeapBlock} (hb : b ∈ σ0.live) {bl : List HeapBlock} (hO : Owned σ0 m0 σ1 bl) :
    b ∉ bl := fun hm ↦ by
  obtain ⟨hpos, -, hfr⟩ := hO.2 b hm
  rcases hfr 0 hpos with h | h
  · exact hla.1 b hb 0 hpos h
  · have := (hla.2.2 b hb).1 0 hpos
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

section
variable [Host] {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {m0 : MachineData}

/-- A byte of the function's call stack was neither the runtime's nor unmapped. -/
theorem stack_not_fr (hrt : RtPre rt S σ0 m0) {a : BitVec 64} (h : scratchRet m0 S a) :
    ¬(σ0.own a ∨ Unm m0 a) := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hrt
  unfold scratchRet at h
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h
  obtain ⟨hm, ho⟩ := stack_ok hrt (a := a) (by omega) (by omega)
  rintro (h | h)
  · exact ho h
  · unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at hm
    cases hm

/-- A byte of a callee's stack is on the function's. -/
theorem scratch_ret (hrt : RtPre rt S σ0 m0) (hS : Sc + frameSize ≤ S) {d : MachineData}
    (hd : rspOf d = base m0) {a : BitVec 64} (h : scratch d Sc a) : scratchRet m0 S a :=
  scratchRet_callee hrt hS hd (by unfold scratch at h; unfold scratchRet InRange at *; omega)

end

/-! ## Facts across the cuts -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {m0 : MachineData}
  {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {XR : ExecRepr Trace Block}
  {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {ρ : Nat}

/-- A frame range of a walk's is on the call stack. -/
theorem inLim_stack (hpre : CpuProvePre PR rt S σ0 x program bl ρ m0) (hS : frameSize ≤ S)
    {env : Env} (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)}
    (hL : L.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ frameSize + 8)) = true) {a : BitVec 64}
    (h : InLim env L a) : scratchRet m0 S a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  obtain ⟨hr, hhi⟩ := hq'
  rw [hr, region0 he, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hpre.1
  have hfs : frameSize = 1024 := rfl
  have hbt := base_toNat (m0 := m0) (by omega)
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := base m0) (a := a) (n := frameSize + 8) (by omega)
    (by omega)
  exact scratchRet_frame hpre.1 hS hi

/-- **A byte off the call stack, data memory and not the runtime's at the entry, is the entry's at
a cut before the result is written.** -/
theorem stable (hpre : CpuProvePre PR rt S σ0 x program bl ρ m0) (hS : frameSize ≤ S)
    {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 frameSize (Out σ0 S m0) NoH c P g st (rtRel σ0.own))
    (hreg : c.regions g = frameRs m0)
    (hd : c.dirty.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ frameSize + 8)) = true)
    {a : BitVec 64} (hmap : (m0.dmem.get? a).isSome) (hown : ¬σ0.own a)
    (hoff : ¬scratchRet m0 S a) : st.data.dmem.get? a = m0.dmem.get? a := by
  refine hA.frame a fun h ↦ ?_
  rcases h with h | h | h | h
  · exact hoff (inLim_stack hpre hS hreg hd h)
  · exact h
  · rcases h with h | h
    · exact hown h
    · exact hoff (scratchRet_of_out hS h)
  · unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at hmap
    cases hmap

/-- **A byte the runtime owned or that was not data memory**, kept by a leaf's writes to the
function's writable bytes. -/
theorem leaf_keep_fr (hpre : CpuProvePre PR rt S σ0 x program bl ρ m0) (hS : frameSize ≤ S)
    {env : Env} (he : env.regions = frameRs m0) {S' : SState} {d : MachineData}
    (hm : Match env S' d) (hwf : env.WFRo) {L : List (Nat × Nat × Nat)}
    (hw : writesWithin S' L = true) (hL : L.all okq = true) {a : BitVec 64}
    (ha : σ0.own a ∨ Unm m0 a) : d.dmem.get? a = env.mem0.get? a :=
  hm.sameOutside_within hwf hw a fun h ↦ not_ent ha (w0_facts hpre hS (inLim_w0' hpre hS he hL h)).1

/-- **A byte off the call stack**, kept by a leaf's writes to the frame. -/
theorem leaf_keep (hpre : CpuProvePre PR rt S σ0 x program bl ρ m0) (hS : frameSize ≤ S)
    {env : Env} (he : env.regions = frameRs m0) {S' : SState} {d : MachineData}
    (hm : Match env S' d) (hwf : env.WFRo) {L : List (Nat × Nat × Nat)}
    (hw : writesWithin S' L = true)
    (hL : L.all (fun q ↦ q.1 == 0 && decide (q.2.2 ≤ frameSize + 8)) = true) {a : BitVec 64}
    (ha : ¬scratchRet m0 S a) : d.dmem.get? a = env.mem0.get? a :=
  hm.sameOutside_within hwf hw a fun h ↦ ha (inLim_stack hpre hS he hL h)

/-- A result byte is in a walk's range over region `1`. -/
theorem inLim_res {env : Env} (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)}
    (hq : (1, 0, 296) ∈ L) (hnw : NoWrap (reg m0 .rdi) 296) {a : BitVec 64}
    (h : InRange (reg m0 .rdi) 296 a) : InLim env L a := by
  rw [inRange_iff hnw] at h
  exact ⟨_, hq, reg m0 .rdi, 296, region1 he, by simp only; omega, by simp only; omega⟩

/-- A frame byte is the function's: not the runtime's nor unmapped at the entry. -/
theorem frame_not_fr (hpre : CpuProvePre PR rt S σ0 x program bl ρ m0) (hS : frameSize ≤ S)
    {a : BitVec 64} (h : InRange (base m0) (frameSize + 8) a) : ¬(σ0.own a ∨ Unm m0 a) := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hpre.1
  have hbt := base_toNat (m0 := m0) (by omega)
  have hfs : frameSize = 1024 := rfl
  rw [inRange_iff (by omega)] at h
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := base m0) (a := a) (n := frameSize + 8) h.1 h.2
  exact fun hf ↦ not_ent hf (ent_frame hpre.1 hS hi)

end

/-- `RunP` in memory with the same bytes and DF. -/
theorem RunP.congr [Kraken.Labels] {XR : ExecRepr Trace Block}
    {C : Callees (EntryTypes Trace Block)} {rt : Runtime} {σ0 : RtState} {m0 : MachineData}
    {x : Input} {program : ProverAsm.Model.Shim.Program} {off : Nat} {g : Nat → BitVec 64}
    {d d' : MachineData}
    (h : RunP XR C rt σ0 m0 x program off g d) (hdf : d'.df = d.df) (hdm : d'.dmem = d.dmem) :
    RunP XR C rt σ0 m0 x program off g d' := by
  simp only [RunP, RtAt, hdf, hdm] at h ⊢
  exact h

/-- `RunP` reads ghosts `20` to `22` only. -/
theorem RunP.ghosts [Kraken.Labels] {XR : ExecRepr Trace Block}
    {C : Callees (EntryTypes Trace Block)} {rt : Runtime} {σ0 : RtState} {m0 : MachineData}
    {x : Input} {program : ProverAsm.Model.Shim.Program} {off : Nat} {g g' : Nat → BitVec 64}
    {d : MachineData} (h20 : g' 20 = g 20) (h21 : g' 21 = g 21) (h22 : g' 22 = g 22)
    (h : RunP XR C rt σ0 m0 x program off g d) : RunP XR C rt σ0 m0 x program off g' d := by
  unfold RunP at h ⊢
  rw [h20, h21, h22]
  exact h

/-- The niche test of `execute_with`'s result. -/
theorem niche_spec [Kraken.Labels] {env : Env} :
    (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551615)).eval env =
      decide ((env.vars 30).toNat = 2 ^ 64 - 1) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  by_cases h : (env.vars 30).toNat = 2 ^ 64 - 1
  · have he : env.vars 30 = 18446744073709551615#64 := BitVec.eq_of_toNat_eq (by simp [h])
    simp [he]
  · have he : env.vars 30 ≠ 18446744073709551615#64 := fun he ↦ h (by rw [he]; rfl)
    rw [beq_eq_false_iff_ne.mpr he, decide_eq_false h]

/-! ## `memcpy` and the niche test -/

/-- `memcpy`'s copy's words: ghosts `30` to `66` at `672(%rsp)`. -/
def copyRes : List (Nat × Nat × Nat) := (List.range 37).map fun j ↦ (0, 680 + 8 * j, 30 + j)

/-- After `execute_with`'s result is checked: an `Execution`. -/
def OkP [Kraken.Labels] (XR : ExecRepr Trace Block) (C : Callees (EntryTypes Trace Block))
    (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (x : Input)
    (program : ProverAsm.Model.Shim.Program) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  RunP XR C rt σ0 m0 x program 680 g d ∧ ∃ e, (runOf C x program).1 = .ok e

/-- After `execute_with`'s result is checked: an error. -/
def ErrP [Kraken.Labels] (XR : ExecRepr Trace Block) (C : Callees (EntryTypes Trace Block))
    (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (x : Input)
    (program : ProverAsm.Model.Shim.Program) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  RunP XR C rt σ0 m0 x program 680 g d ∧ ∃ e, (runOf C x program).1 = .error e

section
variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {m0 : MachineData}
  {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {XR : ExecRepr Trace Block}
  {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}

/-- **The call of `memcpy`**: `execute_with`'s result copied from `376(%rsp)` to `672(%rsp)`. -/
theorem afterExec_step (hp : Placed code k) (hmc : MemcpySpec Sc) (hS : Sc + frameSize ≤ S)
    (hpre : CpuProvePre PR rt S σ0 x program bl (reg m0 .r9).toNat m0) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 frameSize (Out σ0 S m0) NoH afterExec (RunP XR C rt σ0 m0 x program 384) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g',
      At2 k m0 frameSize (Out σ0 S m0) NoH afterCopy (RunP XR C rt σ0 m0 x program 680) g' st' (rtRel σ0.own)) st := by
  have hS1 : frameSize ≤ S := by omega
  have hfs : frameSize = 1024 := rfl
  have hreg : (afterExec.envAt k g st.data).regions = frameRs m0 := mk_regions hA
  have hb0 := base0 hreg
  obtain ⟨⟨hS0, hS2, -⟩, -⟩ := id hpre.1
  have hbt := base_toNat (m0 := m0) (by omega)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wAfterExec ⟨rfl, trivial⟩ ?_
  refine ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  obtain ⟨hdf, hr1, hr4, σ1, hrt, hkl, ebl, kbl, hO, hle, hcap, hlanes, hkbl, hrun⟩ := hA.p
  have hptr : ∀ {r : Reg64} {o : Nat}, wAfterExec.S0.reg r = some (.ptr 0 o) →
      reg st1.data r = base m0 + BitVec.ofNat 64 o := fun h ↦ by
    show st1.data.regs.get64 _ = _
    rw [hm.regs _ _ h]
    show (afterExec.envAt k g st.data).base 0 + BitVec.ofInt 64 _ = _
    rw [hb0]
    rfl
  have hrsp : rspOf st1.data = base m0 := by
    rw [show rspOf st1.data = reg st1.data .rsp from rfl, hptr (o := 0) (by heavy_decide)]
    exact BitVec.add_zero _
  have hrdi : reg st1.data .rdi = base m0 + BitVec.ofNat 64 680 := hptr (by heavy_decide)
  have hrsi : reg st1.data .rsi = base m0 + BitVec.ofNat 64 384 := hptr (by heavy_decide)
  have hrdx : (reg st1.data .rdx).toNat = 296 := by
    show (st1.data.regs.get64 .rdx).toNat = _
    rw [hm.regs .rdx (.lit 296) (by heavy_decide)]
    rfl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk01 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hw1 : writesWithin wAfterExec.S0 [(0, 0, 8)] = true := by heavy_decide
  have hso1 := hm.sameOutside_within hA.wf hw1
  have hrt1 : RtAt rt σ0 m0 σ1 st1.data := hrt.walk hpre hS1
    (hso1.mono fun a h ↦ inLim_w0' hpre hS1 hreg (by decide) h) hk1
  have hfr1 : ∀ a, σ0.own a ∨ Unm m0 a → st1.data.dmem.get? a = st.data.dmem.get? a :=
    fun a ha ↦ leaf_keep_fr hpre hS1 hreg hm hA.wf hw1 (by decide) ha
  have hent : ∀ i < frameSize + 8, Ent σ0 S m0 (base m0 + BitVec.ofNat 64 i) :=
    fun i hi ↦ ent_frame hpre.1 hS1 hi
  have hframe : ∀ {o n : Nat}, o + n ≤ frameSize + 8 → 0 < n →
      Mapped st1.data.dmem (base m0 + BitVec.ofNat 64 o) n ∧
        NoWrap (base m0 + BitVec.ofNat 64 o) n := fun hon hn ↦
    ⟨fun i hi ↦ by rw [addr_add]; exact ent_kept hk01 (hent _ (by omega)),
      by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
  -- the frame below the 296 bytes at `680`, kept by the leaf's write of the return address
  have hsrc : ∀ i < 296, st1.data.dmem.get? (base m0 + BitVec.ofNat 64 (384 + i)) =
      st.data.dmem.get? (base m0 + BitVec.ofNat 64 (384 + i)) := fun i hi ↦ by
    refine hso1 _ fun h ↦ ?_
    obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
    simp only [List.mem_singleton] at hq
    subst hq
    rw [region0 hreg, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only at h2
    rw [toNat_add_ofNat _ _ (by omega)] at h2
    omega
  have hPc : MemcpyPre st1.data ∧ StackOk st1.data Sc ∧ st1.data.df = false := by
    refine ⟨⟨⟨by omega, by rw [hrsp]; omega, fun i hi ↦ ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      (rtpre_callee hpre.1 hS hrsp hk01 hrt1).1, hm.df.trans hdf⟩
    · rw [hrsp]
      have := (hframe (o := 0) (n := 8) (by omega) (by omega)).1 i (by omega)
      simpa using this
    · rw [hrdi, hrdx]; exact (hframe (by omega) (by omega)).1
    · rw [hrsi, hrdx]; exact (hframe (by omega) (by omega)).1
    · rw [hrdi, hrdx]; exact (hframe (by omega) (by omega)).2
    · rw [hrsi, hrdx]; exact (hframe (by omega) (by omega)).2
    · rw [hrdi, hrsi, hrdx]
      unfold Apart
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
    · rw [hrdi, hrdx, hrsp]
      unfold Apart
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
  refine Eventually.mono (At2.call hA hm hpc hmc hPc rfl (B := afterCopy) (H' := NoH)
    (P' := RunP XR C rt σ0 m0 x program 680) (σ := []) (res := []) (resM := copyRes) (p := 4)
    (lim := [(0, 0, 8)]) (clim := [(0, 680, 976)]) (cp := [])
    (Rc := fun a ↦ scratch st1.data Sc a) (by heavy_decide) ?_) fun st2 h ↦ ⟨_, h⟩
  rintro st2 ⟨⟨⟨d, ⟨-, hby, hsame, hsv⟩, hsc⟩, hk2⟩, hdf2⟩
  rw [hrdi, hrsi, hrdx] at hby
  rw [hrdi, hrdx] at hsame
  have hnotsc : ∀ i < frameSize + 8, ¬scratch st1.data Sc (base m0 + BitVec.ofNat 64 i) :=
    fun i hi h ↦ (hent i hi).2 (scratch_out hpre.1 hS hrsp h)
  -- Memory after the copy: the destination holds the source, a fresh byte is kept.
  have hdst : ∀ i < 296, st2.data.dmem.get? (base m0 + BitVec.ofNat 64 (680 + i)) =
      st.data.dmem.get? (base m0 + BitVec.ofNat 64 (384 + i)) := fun i hi ↦ by
    have hmap := ent_kept hk01 (hent (384 + i) (by omega))
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hmap
    rw [hsc _ (hnotsc _ (by omega)), ← addr_add,
      hby i (by simpa [NativeRustcX64.bytesOf] using hi), ← hsrc i hi]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    rw [addr_add, hy]
    rfl
  have hfr2 : ∀ a, σ0.own a ∨ Unm m0 a → st2.data.dmem.get? a = st.data.dmem.get? a :=
    fun a ha ↦ by
      rw [hsc a fun h ↦ stack_not_fr hpre.1 (scratch_ret hpre.1 hS hrsp h) ha,
        hsame a fun h ↦ frame_not_fr hpre hS1 (by
          rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
            toNat_add_ofNat _ _ (by omega)] at h
          rw [inRange_iff (by omega)]
          omega) ha, hfr1 a ha]
  have hg : ∀ j, j < 30 → gC [] [] copyRes (afterExec.envAt k g st.data) st2.data j = g j :=
    fun j hj ↦ by
      have : copyRes.find? (fun q ↦ q.2.2 == j) = none := by
        rw [List.find?_eq_none]
        intro q hq
        simp only [copyRes, List.mem_map, List.mem_range] at hq
        obtain ⟨i, -, rfl⟩ := hq
        simp only [beq_iff_eq]
        omega
      simp only [gC, List.find?_nil, this]
      rfl
  refine ⟨⟨fun a ha ↦ ?_, fun a h ↦ .inl (scratch_out hpre.1 hS hrsp h),
      fun r b n hr i hi h ↦ ((regions_ent hpre hS1 hreg hr).2 i hi).2
        (scratch_out hpre.1 hS hrsp h),
      Kept.toRel hk2, fun r hr ↦ hsv.1 r hr⟩,
    (fun c hc ↦ by cases hc), fresh2_none (by decide : afterCopy.rs.length ≤ 4),
    (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq),
    fun a h ↦ .inl (covered_all (ex := exOf [] copyRes) (gC_gok _ _ _ _ _) (by heavy_decide)
      (h.elim id False.elim)), ?_⟩
  · -- the callee's footprint: the copy's destination and its stack
    rw [hsc a fun h ↦ ha (.inr (.inl h))]
    exact hsame a fun h ↦ ha (.inl (inLim_frame hpre hS1 hreg (o := 680) (n := 296)
      (by decide) h (by decide) (by decide)))
  · -- `RunP` at the copy
    have hrt2 : RtAt rt σ0 m0 σ1 st2.data := by
      refine hrt1.frame (W := fun a ↦ InRange (base m0 + BitVec.ofNat 64 680) 296 a ∨
        scratch st1.data Sc a) (fun a ha ↦ ?_) hk2 (fun a h hf ↦ ?_) (fun l hl i hi h ↦ ?_)
      · rw [hsc a fun h ↦ ha (.inr h)]
        exact hsame a fun h ↦ ha (.inl h)
      · rcases h with h | h
        · refine frame_not_fr hpre hS1 ?_ hf
          rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
            toNat_add_ofNat _ _ (by omega)] at h
          rw [inRange_iff (by omega)]
          omega
        · exact stack_not_fr hpre.1 (scratch_ret hpre.1 hS hrsp h) hf
      · have hoff := hpre.1.2.2.2.2.2 l hl i hi
        rcases h with h | h
        · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
            toNat_add_ofNat _ _ (by omega)] at h
          obtain ⟨j, hj, he⟩ := addr_of_range (b := base m0) (a := gotAddr l + BitVec.ofNat 64 i)
            (n := frameSize + 8) (by omega) (by omega)
          rw [he] at hoff
          exact hoff (scratchRet_frame hpre.1 hS1 hj)
        · exact hoff (scratch_ret hpre.1 hS hrsp h)
    have hmove : ∀ i < 296,
        st2.data.dmem.get? (base m0 + BitVec.ofNat 64 680 + BitVec.ofNat 64 i) =
          st.data.dmem.get? (base m0 + BitVec.ofNat 64 384 + BitVec.ofNat 64 i) := fun i hi ↦ by
      rw [addr_add, addr_add]
      exact hdst i hi
    have hebl : ∀ b ∈ ebl, ∀ i < b.2, st2.data.dmem.get? (b.1 + BitVec.ofNat 64 i) =
        st.data.dmem.get? (b.1 + BitVec.ofNat 64 i) := fun b hb i hi ↦
      hfr2 _ (owned_fr hO (List.mem_append_left _ hb) hi)
    refine RunP.ghosts (hg 20 (by decide)) (hg 21 (by decide)) (hg 22 (by decide)) ?_
    refine ⟨hdf2, hr1, hr4, σ1, hrt2, hkl, ebl, kbl, hO, hle, hcap,
      XR.lanesAt_frame hlanes fun i hi ↦ hfr2 _ ?_, hkbl, ?_⟩
    · -- a lane's byte is the lanes' block's
      have hc0 : (g 20).toNat ≠ 0 := fun h ↦ by
        rw [h] at hle
        have : (g 22).toNat = 0 := by omega
        rw [this] at hi
        omega
      have hk : (BitVec.ofNat 64 (g 21).toNat, 200 * (g 20).toNat) ∈ ebl ++ kbl := by
        rw [hkbl]
        simp [vecBlock, hc0]
      have := owned_fr hO hk (i := i) (Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left _ hle))
      simpa using this
    · revert hrun
      cases (runOf C x program).1 with
      | ok e =>
        rintro ⟨h0, hx⟩
        exact ⟨by rwa [fieldOf_move (N := 296) hmove (by decide)], XR.execAt_move hx hmove hebl⟩
      | error e =>
        rintro ⟨h0, hx⟩
        refine ⟨by rwa [fieldOf_move (N := 296) hmove (by decide)],
          resultAt_exec (d := st.data.dmem) ?_⟩
        exact resultAt_congr (fun j hj ↦ fieldOf_move (N := 296) hmove (by omega)) hx

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {m0 : MachineData}
  {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {XR : ExecRepr Trace Block}
  {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}

/-- **The niche test**: an `Execution` to `okRun`, an error to `errRun`. -/
theorem afterCopy_step (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out σ0 S m0) NoH afterCopy (RunP XR C rt σ0 m0 x program 680) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k m0 frameSize (Out σ0 S m0) NoH okRun (OkP XR C rt σ0 m0 x program) g' st' (rtRel σ0.own)) ∨
      (∃ g', At2 k m0 frameSize (Out σ0 S m0) NoH errRun (ErrP XR C rt σ0 m0 x program) g' st' (rtRel σ0.own)))
      st := by
  have hreg : (afterCopy.envAt k g st.data).regions = frameRs m0 := mk_regions hA
  have h30 : (g 30).toNat = fieldOf st.data.dmem (base m0 + BitVec.ofNat 64 680) 0 := by
    have := wordOf_known hA.m (w := ⟨0, 680, 8, .var 30⟩) (by heavy_decide) rfl
    rw [base0 hreg] at this
    rw [fieldOf_zero, show (afterCopy.envAt k g st.data).mem0 = st.data.dmem from rfl] at *
    rw [this]
    rfl
  have hP := hA.p
  obtain ⟨-, -, -, σ1, -, -, ebl, kbl, -, -, -, -, -, hrun⟩ := id hP
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wAfterCopy ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨?_, ?_, trivial⟩
  · -- the niche: an error
    intro st' ⟨hm, hc, hpc⟩
    have hc1 : (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551615)).eval
        (afterCopy.envAt k g st.data) = true := hc.1
    rw [niche_spec] at hc1
    have hn : fieldOf st.data.dmem (base m0 + BitVec.ofNat 64 680) 0 = 2 ^ 64 - 1 := by
      rw [← h30]; exact of_decide_eq_true hc1
    have hmem : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf (by heavy_decide)
    obtain ⟨e, he⟩ : ∃ e, (runOf C x program).1 = .error e := by
      revert hrun
      cases (runOf C x program).1 with
      | ok e => exact fun h ↦ absurd hn h.1
      | error e => exact fun _ ↦ ⟨e, rfl⟩
    exact .done _ (.inr ⟨_, hA.next (B := errRun) hm hpc (σ := []) (p := 4) (lim := [])
      (by heavy_decide) (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      (fun a h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) (by heavy_decide)
        (h.elim id False.elim)))
      ⟨RunP.congr hP hm.df hmem, e, he⟩⟩)
  · -- an `Execution`
    intro st' ⟨hm, hc, hpc⟩
    have hc1 : (SBool.cmp .eq .W64 (.var 30) (.lit 18446744073709551615)).eval
        (afterCopy.envAt k g st.data) = false := hc.1
    rw [niche_spec] at hc1
    have hn : fieldOf st.data.dmem (base m0 + BitVec.ofNat 64 680) 0 ≠ 2 ^ 64 - 1 := by
      rw [← h30]; exact of_decide_eq_false hc1
    have hmem : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf (by heavy_decide)
    obtain ⟨e, he⟩ : ∃ e, (runOf C x program).1 = .ok e := by
      revert hrun
      cases (runOf C x program).1 with
      | ok e => exact fun _ ↦ ⟨e, rfl⟩
      | error e => exact fun h ↦ absurd h.1 hn
    exact .done _ (.inl ⟨_, hA.next (B := okRun) hm hpc (σ := []) (p := 4) (lim := [])
      (by heavy_decide) (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      (fun a h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) (by heavy_decide)
        (h.elim id False.elim)))
      ⟨RunP.congr hP hm.df hmem, e, he⟩⟩)

/-- A word of a cut past the entry that the leaf `S'` holds as `v` in region `0` at `off`, as a
field of the frame. -/
theorem frame_word {env : Env} (he : env.regions = frameRs m0) {S' : SState} {d : MachineData}
    (hm : Match env S' d) {off : Nat} {v : Sym} (hoff : off + 8 ≤ frameSize + 8)
    (hw : ∀ t < 8, findWrite 0 (off + t) S'.mem = some (v, t)) :
    wordOf d.dmem (base m0 + BitVec.ofNat 64 off) 8 = (v.eval env).toNat :=
  wordOf_at hm (region0 he) hoff hw

/-- **The call of `prove_execution`**: the run moved to `80(%rsp)`, the lanes' `Vec` to
`376(%rsp)`, then `prove_execution`'s contract to `tail 67`. -/
theorem okRun_step (hp : Placed code k) (hpe : ProveExecutionSpec PR C XR rt Sc x)
    (hS : Sc + frameSize ≤ S) (hpre : CpuProvePre PR rt S σ0 x program bl (reg m0 .r9).toNat m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out σ0 S m0) NoH okRun (OkP XR C rt σ0 m0 x program) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', At2 k m0 frameSize (Out σ0 S m0) NoH (tail 67)
      (FinP C rt σ0 m0 x program) g' st' (rtRel σ0.own)) ∨ AtAllocFailure st') st := by
  have hS1 : frameSize ≤ S := by omega
  have hfs : frameSize = 1024 := rfl
  have hreg : (okRun.envAt k g st.data).regions = frameRs m0 := mk_regions hA
  have hb0 := base0 hreg
  obtain ⟨⟨hS0, hS2, -⟩, -⟩ := id hpre.1
  have hbt := base_toNat (m0 := m0) (by omega)
  obtain ⟨⟨hdf, hr1, hr4, σ1, hrt, hkl, ebl, kbl, hO, hle, hcap, hlanes, hkbl, hrun⟩, e, he⟩ := hA.p
  rw [he] at hrun
  obtain ⟨-, hexec⟩ := hrun
  obtain ⟨-, -, hprog, hlive, hoffs, -, -, -, hpub, -, hobjs, -⟩ := id hpre
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wOkRun ⟨rfl, trivial⟩ ?_
  refine ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  have hptr : ∀ {r : Reg64} {o : Nat}, wOkRun.S0.reg r = some (.ptr 0 o) →
      reg st1.data r = base m0 + BitVec.ofNat 64 o := fun h ↦ by
    show st1.data.regs.get64 _ = _
    rw [hm.regs _ _ h]
    show (okRun.envAt k g st.data).base 0 + BitVec.ofInt 64 _ = _
    rw [hb0]
    rfl
  have hrsp : rspOf st1.data = base m0 := by
    rw [show rspOf st1.data = reg st1.data .rsp from rfl, hptr (o := 0) (by heavy_decide)]
    exact BitVec.add_zero _
  have hrdx : reg st1.data .rdx = base m0 + BitVec.ofNat 64 88 := hptr (by heavy_decide)
  have hrcx : reg st1.data .rcx = base m0 + BitVec.ofNat 64 384 := hptr (by heavy_decide)
  have hrdi : reg st1.data .rdi = reg m0 .rdi := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi (.ptr 1 0) (by heavy_decide)]
    show (okRun.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (region1 hreg)]
    exact BitVec.add_zero _
  have hvar : ∀ {r : Reg64} {j : Nat}, wOkRun.S0.reg r = some (.var j) →
      reg st1.data r = g j := fun h ↦ hm.regs _ _ h
  have hrsi : reg st1.data .rsi = reg m0 .rsi :=
    (hvar (j := Reg64.rsi.idx) (by heavy_decide)).trans (hA.fixed.regs .rsi)
  have hr8 : reg st1.data .r8 = reg m0 .r8 :=
    (hvar (j := Reg64.r8.idx) (by heavy_decide)).trans (hA.fixed.regs .r8)
  have hr9 : reg st1.data .r9 = reg m0 .r9 :=
    (hvar (j := Reg64.r9.idx) (by heavy_decide)).trans (hA.fixed.regs .r9)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk01 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hw1 : writesWithin wOkRun.S0 [(0, 0, frameSize)] = true := by heavy_decide
  have hso1 := hm.sameOutside_within hA.wf hw1
  have hrt1 : RtAt rt σ0 m0 σ1 st1.data := hrt.walk hpre hS1
    (hso1.mono fun a h ↦ inLim_w0' hpre hS1 hreg (by decide) h) hk1
  have hfr1 : ∀ a, σ0.own a ∨ Unm m0 a → st1.data.dmem.get? a = st.data.dmem.get? a :=
    fun a ha ↦ leaf_keep_fr hpre hS1 hreg hm hA.wf hw1 (by decide) ha
  -- A caller's byte off the call stack is the entry's.
  have hkeep : ∀ a, (m0.dmem.get? a).isSome → ¬σ0.own a → ¬scratchRet m0 S a →
      st1.data.dmem.get? a = m0.dmem.get? a := fun a h1 h2 h3 ↦
    (leaf_keep hpre hS1 hreg hm hA.wf hw1 (by decide) h3).trans
      (stable hpre hS1 hA hreg (by decide) h1 h2 h3)
  have hobjk : ∀ q ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)], ∀ i < q.2,
      st1.data.dmem.get? (q.1 + BitVec.ofNat 64 i) = m0.dmem.get? (q.1 + BitVec.ofNat 64 i) :=
    fun q hq i hi ↦ hkeep _ ((hobjs q hq).1 i hi) ((hobjs q hq).2.2 i hi).1
      ((hobjs q hq).2.2 i hi).2
  have hlive0 : ∀ b ∈ bl, ∀ i < b.2, st1.data.dmem.get? (b.1 + BitVec.ofNat 64 i) =
      m0.dmem.get? (b.1 + BitVec.ofNat 64 i) := fun b hb i hi ↦
    hkeep _ ((hpre.1.2.2.1.2.2 b (hlive b hb)).1 i hi) (hpre.1.2.2.1.1 b (hlive b hb) i hi)
      (hoffs b hb i hi)
  -- The run, moved: `[80, 376)` of the frame holds `[672, 968)`.
  have hcopy : copyOk wOkRun.S0 0 88 0 680 296 = true := by heavy_decide
  have hmove : ∀ i < 296,
      st1.data.dmem.get? (base m0 + BitVec.ofNat 64 88 + BitVec.ofNat 64 i) =
        st.data.dmem.get? (base m0 + BitVec.ofNat 64 680 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [addr_add, addr_add]
    exact (leaf_copy hm (region0 hreg) (region0 hreg) (by omega) (by omega) hcopy hi).1
  have hebl : ∀ b ∈ ebl, ∀ i < b.2, st1.data.dmem.get? (b.1 + BitVec.ofNat 64 i) =
      st.data.dmem.get? (b.1 + BitVec.ofNat 64 i) := fun b hb i hi ↦
    hfr1 _ (owned_fr hO (List.mem_append_left _ hb) hi)
  have hexec1 : XR.execAt st1.data.dmem (base m0 + BitVec.ofNat 64 88) e ebl :=
    XR.execAt_move hexec hmove hebl
  -- The lanes' `Vec` at `376(%rsp)`.
  have hv : ∀ j < 3, fieldOf st1.data.dmem (base m0 + BitVec.ofNat 64 384) j = (g (20 + j)).toNat :=
    fun j hj ↦ by
      unfold fieldOf
      rw [addr_add]
      have : ∀ t < 8, findWrite 0 (384 + 8 * j + t) wOkRun.S0.mem = some (.var (20 + j), t) := by
        interval_cases j <;> heavy_decide
      exact frame_word hreg hm (by omega) this
  have hlanes1 : XR.lanesAt st1.data.dmem (g 21) (g 22).toNat (runOf C x program).2 :=
    XR.lanesAt_frame hlanes fun i hi ↦ hfr1 _ (by
      have hc0 : (g 20).toNat ≠ 0 := fun h ↦ by
        rw [h] at hle
        have : (g 22).toNat = 0 := by omega
        rw [this] at hi
        omega
      have hk : (BitVec.ofNat 64 (g 21).toNat, 200 * (g 20).toNat) ∈ ebl ++ kbl := by
        rw [hkbl]
        simp [vecBlock, hc0]
      have := owned_fr hO hk (i := i) (Nat.lt_of_lt_of_le hi (Nat.mul_le_mul_left _ hle))
      simpa using this)
  have hvec : XR.vecAt st1.data.dmem (base m0 + BitVec.ofNat 64 384) (runOf C x program).2 kbl := by
    unfold ExecRepr.vecAt
    have hv0 : fieldOf st1.data.dmem (base m0 + BitVec.ofNat 64 384) 0 = (g 20).toNat :=
      hv 0 (by decide)
    have hv1 : fieldOf st1.data.dmem (base m0 + BitVec.ofNat 64 384) 1 = (g 21).toNat :=
      hv 1 (by decide)
    have hv2 : fieldOf st1.data.dmem (base m0 + BitVec.ofNat 64 384) 2 = (g 22).toNat :=
      hv 2 (by decide)
    rw [hv0, hv1, hv2]
    exact ⟨hle, hcap, by simpa using hlanes1, hkbl⟩
  have hfr1' : ∀ a, σ1.own a → σ0.own a ∨ Unm m0 a := hrt1.2.2.2
  have hnew : ∀ b ∈ ebl ++ kbl, ∀ i < b.2, σ0.own (b.1 + BitVec.ofNat 64 i) ∨
      Unm m0 (b.1 + BitVec.ofNat 64 i) := fun b hb i hi ↦ owned_fr hO hb hi
  have hPre : ProveExecutionPre PR XR rt Sc σ1 x program bl e (runOf C x program).2 ebl kbl
      (reg m0 .r9).toNat st1.data := by
    refine ⟨rtpre_callee hpre.1 hS hrsp hk01 hrt1, hm.df.trans hdf, ?_, ?_, ?_,
      fun b hb ↦ ?_, fun b hb i hi h ↦ ?_, fun j hj ↦ ?_, by rw [hr9], hr1, hr4, ?_⟩
    · rw [hrsi]
      exact ProgramRepr.programAt_copy hprog (fun i hi ↦ hobjk _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) i hi) hlive0
    · rw [hrdx]; exact hexec1
    · rw [hrcx]; exact hvec
    · rcases List.mem_append.mp hb with hb | hb
      · rcases List.mem_append.mp hb with hb | hb
        · exact hkl _ (hlive b hb)
        · exact (hO.2 b (List.mem_append_left _ hb)).2.1
      · exact (hO.2 b (List.mem_append_right _ hb)).2.1
    · have h' := scratchRet_callee hpre.1 hS hrsp h
      rcases List.mem_append.mp hb with hb | hb
      · rcases List.mem_append.mp hb with hb | hb
        · exact hoffs b hb i hi h'
        · exact stack_not_fr hpre.1 h' (hnew b (List.mem_append_left _ hb) i hi)
      · exact stack_not_fr hpre.1 h' (hnew b (List.mem_append_right _ hb) i hi)
    · rw [hr8, ← hpub j hj]
      unfold fieldOf
      exact wordOf_congr fun t ht ↦ by
        rw [addr_add]
        exact hobjk _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
          (8 * j + t) (by simp only; omega)
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · rw [hrdi]; exact caller_obj hpre hS hrsp hk01 hfr1' (List.mem_cons_self ..)
      · rw [hrsi]; exact caller_obj hpre hS hrsp hk01 hfr1' (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      · rw [hrdx]
        exact frame_obj hpre hS hrsp hk01 hfr1' (o := 88) (n := 296) (by decide) (by decide)
          (by decide)
      · rw [hrcx]
        exact frame_obj hpre hS hrsp hk01 hfr1' (o := 384) (n := 24) (by decide) (by decide)
          (by decide)
      · rw [hr8]; exact caller_obj hpre hS hrsp hk01 hfr1' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have hnw1 := ((frame_facts hpre hS1).1 (reg m0 .rdi, 296) (by simp [frameRs])).1
  -- The callee's footprint: the runtime's memory at `σ1`, its stack, the run's and the lanes'
  -- blocks, memory that was not data memory.
  let Rc : BitVec 64 → Prop := fun a ↦ σ1.own a ∨ scratch st1.data Sc a ∨
    (∃ b ∈ ebl ++ kbl, InRange b.1 b.2 a) ∨ (st1.data.dmem.get? a).isNone
  have hRc : ∀ a, Rc a → Out σ0 S m0 a ∨ Unm m0 a := fun a h ↦ by
    rcases h with h | h | ⟨b, hb, h⟩ | h
    · exact (hfr1' a h).imp_left .inl
    · exact .inl (scratch_out hpre.1 hS hrsp h)
    · have hnwb : NoWrap b.1 b.2 := (hrt1.2.1.2.2 b (hO.2 b hb).2.1).2.1
      rw [inRange_iff hnwb] at h
      obtain ⟨i, hi, rfl⟩ := addr_of_range h.1 h.2
      exact (hnew b hb i hi).imp_left .inl
    · exact (hk01.isNoneRt h).imp_left .inl
  refine Eventually.mono (At2.callS (Stp := AtAllocFailure) (H' := NoH) hA hm hpc
    (Pc := ProveExecutionPre PR XR rt Sc σ1 x program bl e (runOf C x program).2 ebl kbl
      (reg m0 .r9).toNat)
    (Qc := ProveExecutionPostM C rt Sc σ1 x program e (runOf C x program).2 ebl kbl
      (reg m0 .r9).toNat)
    (hpe σ1 program bl e (runOf C x program).2 ebl kbl (reg m0 .r9).toNat (Prod.ext he rfl)) hPre rfl
    (B := tail 67) (P' := FinP C rt σ0 m0 x program) (σ := []) (res := []) (resM := []) (p := 4)
    (lim := [(0, 0, frameSize)]) (clim := [(0, 88, 384), (0, 384, 408), (1, 0, 296)]) (cp := []) (Rc := Rc)
    (by heavy_decide) ?_) fun st2 h ↦ h.elim (fun h ↦ .inl ⟨_, h⟩) .inr
  intro st2 hq
  obtain ⟨σ', ⟨hpost, hown'⟩, hdf2, -, hkl', rbl, hres, hO'⟩ := hq
  rw [hrdi, hrdx, hrcx] at hpost
  rw [hrdi] at hres
  have hInRes : ∀ a, InRange (reg m0 .rdi) 296 a →
      InLim (okRun.envAt k g st.data) [(0, 88, 384), (0, 384, 408), (1, 0, 296)] a := fun a h ↦
    inLim_res hreg (by decide) hnw1 h
  refine ⟨⟨hpost.2.2.2.1.mono fun a h ↦ ?_, fun a h ↦ ?_, fun r b n hr i hi h ↦ ?_,
      hpost.keep.map_rt (f := fun R a ↦ Rc a ∧ (R a ∨ Unm m0 a)) fun a h ↦ ⟨.inl h, hfr1' a h⟩,
      hpost.1.1⟩,
    (fun c hc ↦ by cases hc), fresh2_none (by decide : (tail 67).rs.length ≤ 4),
    (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq),
    fun a h ↦ .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) (by heavy_decide)
      (h.elim id False.elim)), ?_⟩
  · -- the callee's writes
    rcases h with h | h | h | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inl (.inr (.inl h)))
    · rcases h with h | h | h | h
      · exact .inl (hInRes a h)
      · exact .inl (inLim_frame hpre hS1 hreg (o := 88) (n := 296) (by decide) h (by decide)
          (by decide))
      · exact .inl (inLim_frame hpre hS1 hreg (o := 384) (n := 24) (by decide) h (by decide)
          (by decide))
      · exact .inr (.inl (.inr (.inr (.inl h))))
    · exact .inr (.inl (.inr (.inr (.inr h))))
  · exact hRc a h
  · have he := (regions_ent hpre hS1 hreg hr).2 i hi
    rcases hRc _ h with h | h
    · exact he.2 h
    · have := he.1
      unfold Unm at h
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
  · -- `FinP`
    have hrt2 : RtAt rt σ0 m0 σ' st2.data := ⟨hpost.2.1, hpost.2.2.1,
      ⟨hpost.got, hpost.threads.1.trans hrt1.2.2.1.2.1, hpost.threads.2.trans hrt1.2.2.1.2.2⟩,
      fun a ha ↦ (hown' a ha).elim (hfr1' a) fun h ↦ hk01.isNoneRt h⟩
    refine ⟨hdf2, σ', hrt2, fun b hb hpos ↦ ?_, rbl, ?_, owned_trans hk01 hfr1' hO'⟩
    · refine hkl' b (hkl b hb) hpos (not_mem_owned hpre.1.2.2.1 hb hO)
    · rw [proveBytes_ok ⟨hr1, hr4⟩ he]
      exact hres


/-- **The return from a cut after the result**: `FinP` is `cpu::prove`'s contract. -/
theorem tail_step (hp : Placed code k) (hpre : CpuProvePre PR rt S σ0 x program bl (reg m0 .r9).toNat m0)
    (hS : frameSize ≤ S) {i : Nat} (hi : i = 67 ∨ i = 96) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (Out σ0 S m0) NoH (tail i) (FinP C rt σ0 m0 x program) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done C rt S σ0 m0 x program) st := by
  have hreg : ((tail i).envAt k g st.data).regions = frameRs m0 := mk_regions hA
  obtain ⟨hdf, σ2, hrt, hkl, rbl, hres, hO⟩ := hA.p
  have hwalk : ∀ {lv : List Leaf}, run code (jumpTable code) cuts (tail i).i (tail i).S = some lv →
      AllOf (fun lf ↦ lf.stop.RetOk ((tail i).envAt k g st.data) k) lv →
      AllOf (fun lf ↦ ∀ st', lf.Holds ((tail i).envAt k g st.data) k st' →
        Eventually (step1 Host.exe) (Done C rt S σ0 m0 x program) st') lv →
      Eventually (step1 Host.exe) (Done C rt S σ0 m0 x program) st :=
    fun hw hr hc ↦ At2.walk hp hA hw hr hc
  -- the one `ret` leaf of either tail
  have hleaf : ∀ {S' : SState} {st' : MachineState},
      Match ((tail i).envAt k g st.data) S' st'.data →
      st'.pc = Int64.ofBitVec ((Sym.var 16).eval ((tail i).envAt k g st.data)) →
      exitOk frameSize (tail i).toCut S' (.var 16) [] = true → S'.mem = [] →
      Done C rt S σ0 m0 x program st' := by
    intro S' st' hm hpc hok hmem
    obtain ⟨h1, h2, hdf', hpost, -⟩ := exit_rt hpre hS hA hreg hm hpc hok
      (show (dRes ++ []).all okq = true by decide) hdf hrt
    have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf hmem
    exact ⟨h1, h2, σ2, hpost, hdf', hkl, rbl, by rw [hd]; exact hres, hO⟩
  rcases hi with rfl | rfl
  · refine hwalk wTail67 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ?_, trivial⟩
    exact hleaf hm hpc (by heavy_decide) (by heavy_decide)
  · refine hwalk wTail96 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ ?_, trivial⟩
    exact hleaf hm hpc (by heavy_decide) (by heavy_decide)

/-- `Execution`'s error copied to the result: the result's word `j < 13` is the copy's `j + 1`. -/
theorem err_fields {env : Env} (he : env.regions = frameRs m0) {S' : SState} {d : MachineData}
    (hm : Match env S' d)
    (hw : ∀ j < 13, ∀ t < 8, findWrite 1 (8 * j + t) S'.mem = some (.var (31 + j), t))
    (hk : ∀ j < 13, ⟨0, 680 + 8 * (j + 1), 8, .var (31 + j)⟩ ∈ S'.known) {j : Nat} (hj : j < 13) :
    fieldOf d.dmem (reg m0 .rdi) j = fieldOf env.mem0 (base m0 + BitVec.ofNat 64 680) (j + 1) := by
  unfold fieldOf
  rw [wordOf_at hm (region1 he) (off := 8 * j) (v := .var (31 + j)) (by omega) (hw j hj), addr_add,
    ← base0 he]
  exact (wordOf_known hm (hk j hj) rfl).symm

/-- **An error**: `Execution`'s error copied to the result, the lanes' buffer freed when its
capacity is not `0`. -/
theorem errRun_step (hp : Placed code k) (hfree : FreeSpec rt Sc) (hS : Sc + frameSize ≤ S)
    (hpre : CpuProvePre PR rt S σ0 x program bl (reg m0 .r9).toNat m0) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 frameSize (Out σ0 S m0) NoH errRun (ErrP XR C rt σ0 m0 x program) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ Done C rt S σ0 m0 x program st' ∨
      ∃ g', At2 k m0 frameSize (Out σ0 S m0) NoH (tail 96) (FinP C rt σ0 m0 x program) g' st' (rtRel σ0.own)) st := by
  have hS1 : frameSize ≤ S := by omega
  have hfs : frameSize = 1024 := rfl
  have hreg : (errRun.envAt k g st.data).regions = frameRs m0 := mk_regions hA
  obtain ⟨⟨hS0, hS2, -⟩, -⟩ := id hpre.1
  have hbt := base_toNat (m0 := m0) (by omega)
  obtain ⟨⟨hdf, hr1, hr4, σ1, hrt, hkl, ebl, kbl, hO, hle, hcap, -, hkbl, hrun⟩, e, he⟩ := hA.p
  rw [he] at hrun
  obtain ⟨-, hres⟩ := hrun
  have hpb : proveBytes C x.prog x.input program program.decoded.witness (reg m0 .r9).toNat =
      .error (.execution e) := proveBytes_err ⟨hr1, hr4⟩ he
  -- the result after the leaf's copy
  have hresult : ∀ {S' : SState} {d : MachineData}, Match (errRun.envAt k g st.data) S' d →
      (∀ j < 13, ∀ t < 8, findWrite 1 (8 * j + t) S'.mem = some (.var (31 + j), t)) →
      (∀ j < 13, ⟨0, 680 + 8 * (j + 1), 8, .var (31 + j)⟩ ∈ S'.known) →
      ResultAt (fun e : (EntryTypes Trace Block).ExecError ↦ e.pc)
        (fun e : (EntryTypes Trace Block).ExecError ↦ e.fault) (fieldOf d.dmem (reg m0 .rdi))
        d.dmem (proveBytes C x.prog x.input program program.decoded.witness (reg m0 .r9).toNat)
        ebl := fun hm hw hk ↦ by
    rw [hpb]
    exact resultAt_exec (resultAt_congr (fun j hj ↦ err_fields hreg hm hw hk hj) hres)
  have hO1 : Owned σ0 m0 σ1 ebl := owned_sub hO (List.sublist_append_left _ _)
  have hcap0 : ∀ {b : Bool}, (SBool.cmp .eq .W64 (.bin .and .W64 (.var 20) (.var 20)) (.lit 0)).eval
      (errRun.envAt k g st.data) = b → b = decide (g 20 = 0) := fun h ↦
    ProverAsm.Runtime.X64.FinishGrow.cZero_spec (x := .var 20) h
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wErrRun ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨?_, ?_, trivial⟩
  · -- capacity `0`: the return
    intro st' ⟨hm, hc, hpc⟩
    have h0 : g 20 = 0 := of_decide_eq_true (hcap0 hc.1).symm
    have hk0 : kbl = [] := by rw [hkbl, h0]; rfl
    obtain ⟨h1, h2, hdf', hpost, -⟩ := exit_rt hpre hS1 hA hreg hm hpc
      (lim := [(0, 0, frameSize), (1, 0, 104)]) (by heavy_decide) (by heavy_decide) hdf hrt
    exact .done _ (.inl ⟨h1, h2, σ1, hpost, hdf', fun b hb _ ↦ hkl b hb, ebl,
      hresult hm (by heavy_decide) (by heavy_decide), hO1⟩)
  · -- the call of `free` of the lanes' buffer
    intro st1 ⟨hm, hc, hpc⟩
    have hc1 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 20) (.var 20)) (.lit 0)).eval
        (errRun.envAt k g st.data) = false := hc.1
    have h0 : g 20 ≠ 0 := of_decide_eq_false (hcap0 hc1).symm
    have hc0 : (g 20).toNat ≠ 0 := fun h ↦ h0 (BitVec.eq_of_toNat_eq (by simpa using h))
    have hkb : kbl = [(g 21, 200 * (g 20).toNat)] := by
      rw [hkbl]
      simp [vecBlock, hc0]
    have hkin : (g 21, 200 * (g 20).toNat) ∈ σ1.live :=
      (hO.2 _ (List.mem_append_right _ (by rw [hkb]; exact List.mem_singleton_self _))).2.1
    have hb0 := base0 hreg
    have hrsp : rspOf st1.data = base m0 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) (by heavy_decide)]
      show (errRun.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [hb0]
      exact BitVec.add_zero _
    have hrdi : reg st1.data .rdi = g 21 := hm.regs .rdi (.var 21) (by heavy_decide)
    have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk01 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
    have hw1 : writesWithin wErrRun.S1 [(0, 0, frameSize), (1, 0, 104)] = true := by heavy_decide
    have hso1 := hm.sameOutside_within hA.wf hw1
    have hrt1 : RtAt rt σ0 m0 σ1 st1.data := hrt.walk hpre hS1
      (hso1.mono fun a h ↦ inLim_w0' hpre hS1 hreg (by heavy_decide) h) hk1
    have hfr1' : ∀ a, σ1.own a → σ0.own a ∨ Unm m0 a := hrt1.2.2.2
    have hlm := hrt1.2.1.2.2 _ hkin
    have hPc : FreePre rt Sc σ1 (200 * (g 20).toNat) st1.data ∧ st1.data.df = false :=
      ⟨⟨rtpre_callee hpre.1 hS hrsp hk01 hrt1, .inr ⟨by rw [hrdi]; exact hkin,
        by rw [hrdi]; exact hlm.1, by rw [hrdi]; exact hlm.2.1,
        fun i hi h ↦ by
          rw [hrdi] at h
          exact stack_not_fr hpre.1 (scratchRet_callee hpre.1 hS hrsp h)
            (owned_fr hO (b := (g 21, 200 * (g 20).toNat))
              (List.mem_append_right _ (by rw [hkb]; exact List.mem_singleton_self _)) hi)⟩⟩, hm.df.trans hdf⟩
    have hres1 := hresult hm (by heavy_decide) (by heavy_decide)
    -- The buffer's bytes were the runtime's or not data memory at the entry.
    have hbuf : ∀ a, InRange (g 21) (200 * (g 20).toNat) a → σ0.own a ∨ Unm m0 a := fun a h ↦ by
      rw [inRange_iff hlm.2.1] at h
      obtain ⟨i, hi, rfl⟩ := addr_of_range h.1 h.2
      exact owned_fr hO (b := (g 21, 200 * (g 20).toNat))
        (List.mem_append_right _ (by rw [hkb]; exact List.mem_singleton_self _)) hi
    let Rc : BitVec 64 → Prop := fun a ↦ σ1.own a ∨ scratch st1.data Sc a ∨
      InRange (g 21) (200 * (g 20).toNat) a ∨ (st1.data.dmem.get? a).isNone
    have hRc : ∀ a, Rc a → Out σ0 S m0 a ∨ Unm m0 a := fun a h ↦ by
      rcases h with h | h | h | h
      · exact (hfr1' a h).imp_left .inl
      · exact .inl (scratch_out hpre.1 hS hrsp h)
      · exact (hbuf a h).imp_left .inl
      · exact (hk01.isNoneRt h).imp_left .inl
    refine Eventually.mono (At2.call hA hm hpc (hfree σ1 (200 * (g 20).toNat)) hPc rfl
      (B := tail 96) (H' := NoH) (P' := FinP C rt σ0 m0 x program) (σ := []) (res := [])
      (resM := []) (p := 4) (lim := [(0, 0, frameSize), (1, 0, 104)]) (clim := []) (cp := [])
      (Rc := Rc) (by heavy_decide) ?_) fun st2 h ↦ .inr ⟨_, h⟩
    rintro st2 ⟨⟨σ', hcase, -⟩, hdf2⟩
    rw [hrdi] at hcase
    obtain ⟨hpost, hlv⟩ : RtPostFree rt Sc σ1 σ' (InRange (g 21) (200 * (g 20).toNat)) st1.data
        st2.data ∧ σ'.live = σ1.live.erase (g 21, 200 * (g 20).toNat) := by
      rcases hcase with ⟨h, -⟩ | ⟨-, h, hl⟩
      · exact absurd h hlm.2.2.1
      · exact ⟨h, hl⟩
    refine ⟨⟨hpost.2.2.2.1.mono fun a h ↦ .inr (.inl h), hRc,
        fun r b n hr i hi h ↦ ?_,
        hpost.keepFree.map_rt (f := fun R a ↦ Rc a ∧ (R a ∨ Unm m0 a)) fun a h ↦
          h.elim (fun h ↦ ⟨.inl h, hfr1' a h⟩) fun h ↦ ⟨.inr (.inr (.inl h)), hbuf a h⟩, hpost.1.1⟩,
      (fun c hc ↦ by cases hc), fresh2_none (by decide : (tail 96).rs.length ≤ 4),
      (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq),
      fun a h ↦ .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) (by heavy_decide)
        (h.elim id False.elim)), ?_⟩
    · have he := (regions_ent hpre hS1 hreg hr).2 i hi
      rcases hRc _ h with h | h
      · exact he.2 h
      · have := he.1
        unfold Unm at h
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
    · -- `FinP`: the result kept by `free`, the error's blocks still live
      have hkeep : ∀ a, ¬(σ0.own a ∨ Unm m0 a) → ¬scratchRet m0 S a →
          st2.data.dmem.get? a = st1.data.dmem.get? a := fun a h1 h2 ↦
        hpost.2.2.2.1 a fun h ↦ by
          rcases h with h | h | h | h
          · exact h1 (hfr1' a h)
          · exact h2 (scratch_ret hpre.1 hS hrsp h)
          · exact h1 (hbuf a h)
          · exact h1 (hk01.isNoneRt h)
      have hnw1 := ((frame_facts hpre hS1).1 (reg m0 .rdi, 296) (by simp [frameRs])).1
      have hresk : ∀ i < 296, st2.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) =
          st1.data.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) := fun i hi ↦ by
        obtain ⟨hmap, -, ho⟩ := hpre.2.2.2.2.2.2.2.2.2.2.1 _ (List.mem_cons_self ..)
        exact hkeep _ (fun hf ↦ not_ent hf (ent_of_obj hS1 hmap (fun j hj ↦ (ho j hj).1)
          (fun j hj ↦ (ho j hj).2) hi)) ((ho i hi).2)
      refine ⟨hdf2, σ', ⟨hpost.2.1, hpost.2.2.1,
          ⟨hpost.2.2.2.2.2.1, hpost.2.2.2.2.2.2.1.trans hrt1.2.2.1.2.1,
            hpost.2.2.2.2.2.2.2.trans hrt1.2.2.1.2.2⟩, fun a ha ↦ ?_⟩, fun b hb _ ↦ ?_,
        ebl, ?_, ⟨hO1.1, fun b hb ↦ ⟨(hO1.2 b hb).1, ?_, (hO1.2 b hb).2.2⟩⟩⟩
      · rcases hpost.2.2.2.2.1 a ha with h | h | h
        · exact hfr1' a h
        · exact hk01.isNoneRt h
        · exact hbuf a h
      · rw [hlv]
        refine (List.mem_erase_of_ne fun heq ↦ ?_).mpr (hkl b hb)
        exact not_mem_owned hpre.1.2.2.1 hb hO
          (List.mem_append_right _ (by rw [hkb, ← heq]; exact List.mem_singleton_self _))
      · rw [hpb]
        rw [hpb] at hres1
        exact resultAt_exec (resultAt_congr (fun j hj ↦ by
          unfold fieldOf
          exact wordOf_congr fun t ht ↦ by rw [addr_add]; exact hresk (8 * j + t) (by omega))
          hres1)
      · rw [hlv]
        refine (List.mem_erase_of_ne fun heq ↦ ?_).mpr (hO1.2 b hb).2.1
        have hnd := hO.1
        rw [hkb, List.nodup_append] at hnd
        exact hnd.2.2 b hb _ (List.mem_singleton_self _) heq


end

/-- **`cpu::prove` meets `CpuProveSpec`**, from `execute_with`'s and `prove_execution`'s contracts
and `memcpy`'s and `free`'s, the callees' stack `Sc` with `Sc + 1024 ≤ S` (the frame: the six
pushes, the 968 bytes, the callees' return address). -/
theorem cpu_prove_spec [Host] {Trace Block : Type} {k : Nat} (hp : Placed code k)
    {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {XR : ExecRepr Trace Block}
    {rt : Runtime} {S Sc : Nat} {x : Input} (hex : ExecuteWithSpec PR C XR rt Sc x)
    (hpe : ProveExecutionSpec PR C XR rt Sc x) (hmc : MemcpySpec Sc) (hfree : FreeSpec rt Sc)
    (hS : Sc + 1024 ≤ S) : CpuProveSpec PR C rt S x := by
  intro σ0 program bl ρ _ m0 hpre
  have hρ : (reg m0 .r9).toNat = ρ := hpre.2.2.2.2.2.2.2.2.2.1
  subst hρ
  have hS' : Sc + frameSize ≤ S := hS
  have hS1 : frameSize ≤ S := by omega
  rw [show Kraken.label! cpuProveLabel = Host.addrOf k from hp.label (j := 0) rfl]
  refine Eventually.bind (entry_step (XR := XR) hp hex hS' hpre) fun st h ↦ ?_
  rcases h with h | h | ⟨g, h⟩
  · exact .done _ (.inl h)
  · exact .done _ (.inr h)
  refine Eventually.bind (afterExec_step hp hmc hS' hpre h) fun st h ↦ ?_
  obtain ⟨g, h⟩ := h
  refine Eventually.bind (afterCopy_step hp h) fun st h ↦ ?_
  rcases h with ⟨g, h⟩ | ⟨g, h⟩
  · refine Eventually.bind (okRun_step hp hpe hS' hpre h) fun st h ↦ ?_
    rcases h with ⟨g, h⟩ | h
    · exact Eventually.mono (tail_step hp hpre hS1 (.inl rfl) h) fun _ h ↦ .inl h
    · exact .done _ (.inr h)
  · refine Eventually.bind (errRun_step hp hfree hS' hpre h) fun st h ↦ ?_
    rcases h with h | ⟨g, h⟩
    · exact .done _ (.inl h)
    · exact Eventually.mono (tail_step hp hpre hS1 (.inr rfl) h) fun _ h ↦ .inl h

#guard_axioms cpu_prove_spec

end

end ProverX64V3Clmul.Shim.CpuProve
