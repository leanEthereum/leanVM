module

public import ProverX64V3Clmul.Shim.Heap
import ProverAsm.Heavy
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.Shim.Cuts
import all ProverX64V3Clmul.Shim.Cuts
public meta import ProverX64V3Clmul.Shim.Contracts
public meta import ProverX64V3Clmul.Shim.Heap

/-!
# `leanvm_prover_prove`: the jump table's targets

`cpu::prove`'s error variants' blocks: the four of a niche tag (`InvalidRate`, `UnconstrainedReads`,
`WitnessOutOfRange`, `GrindFailed`: a status, then `errHeap`), and `Execution`'s (its fault's `pc`
written, its site's `String` and a `Witness` fault's `String` given back, the fault's status).
-/

namespace ProverX64V3Clmul.Shim

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch

@[expose] public section

variable {Trace Block : Type}

/-- At variant `j`'s block: the result's error of index `j`, R15 (ghost 48) its first word `xor`
`2^63`. -/
def QTarget [Kraken.Labels] (C : Callees (EntryTypes Trace Block)) (c : Ctx) (x : Input) (r : Run) (j : Nat)
    (dp : DataMem) (rb : List HeapBlock) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PF C c x r dp rb rb 0 0 g d ∧ (∀ bs, r.cpu C x ≠ .ok bs) ∧ errIdx (r.cpu C x) = j ∧
    g 48 = BitVec.ofNat 64 (2 ^ 63) ^^^ g 70

/-- Past `Execution`'s site: the fault, its `pc` written, its variant in RBP (ghost 49), a
`Witness` fault's `String` to give back. -/
def QFault [Kraken.Labels] (C : Callees (EntryTypes Trace Block)) (c : Ctx) (x : Input) (r : Run)
    (dp : DataMem) (rb : List HeapBlock) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ e, r.cpu C x = .error (.execution e) ∧
    PF C c x r dp rb (if faultIdx e.fault = 5 then vecBlock 1 (resF g 4) (resF g 5) else []) 0 e.pc
      g d ∧ g 49 = BitVec.ofNat 64 (faultIdx e.fault)

/-- Past a `Witness` fault's `String`. -/
def QWit [Kraken.Labels] (C : Callees (EntryTypes Trace Block)) (c : Ctx) (x : Input) (r : Run)
    (dp : DataMem) (rb : List HeapBlock) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ e, r.cpu C x = .error (.execution e) ∧ faultIdx e.fault = 5 ∧ PF C c x r dp rb [] 0 e.pc g d

/-- A ghost a substitution does not name is the source's. -/
theorem gOf_notin [Kraken.Labels] {σ : List (Nat × Sym)} (env : Env) {j : Nat}
    (h : ∀ q ∈ σ, q.1 ≠ j) : gOf σ env j = env.vars j := by
  have : σ.lookup j = none := by
    induction σ with
    | nil => rfl
    | cons q σ ih =>
      have hq := h q List.mem_cons_self
      have hne : (j == q.1) = false := by simp only [beq_eq_false_iff_ne]; exact fun e ↦ hq e.symm
      simp only [List.lookup, hne]
      exact ih fun q' hq' ↦ h q' (List.mem_cons_of_mem _ hq')
  simp only [gOf, sv, this]
  rfl

theorem faultIdx_lt (f : ProverAsm.Model.Execute.Fault) : faultIdx f < 10 := by
  have := ProverAsm.Model.Shim.faultStatusOf_mem f
  unfold faultIdx
  omega

theorem faultStatus_eq (f : ProverAsm.Model.Execute.Fault) :
    ProverAsm.Model.Shim.faultStatusOf f = faultIdx f + 32 := by
  have := ProverAsm.Model.Shim.faultStatusOf_mem f
  unfold faultIdx
  omega

/-- The status `RBP | 32` of a fault's variant. -/
theorem or32_eval [Kraken.Labels] (env : Env) {n : Nat} (hn : n < 10)
    (h : (Sym.var 49).eval env = BitVec.ofNat 64 n) :
    ((Sym.bin .or .W32 (.var 49) (.lit 32)).eval env).toNat % 2 ^ 32 = n + 32 := by
  show (BinOp.apply .or .W32 ((Sym.var 49).eval env) (BitVec.ofNat 64 32)).toNat % 2 ^ 32 = _
  rw [h]
  interval_cases n <;> rfl

/-- The variant test `RBP = 5`. -/
theorem eq5_eval [Kraken.Labels] (env : Env) {n : Nat} (hn : n < 10)
    (h : (Sym.var 49).eval env = BitVec.ofNat 64 n) :
    (SBool.cmp .eq .W32 (.var 49) (.lit 5)).eval env = decide (n = 5) := by
  show CmpOp.apply .eq .W32 ((Sym.var 49).eval env) (BitVec.ofNat 64 5) = _
  rw [h]
  interval_cases n <;> rfl

/-- The low 4 bytes of a word. -/
theorem bytes4_eval [Kraken.Labels] (env : Env) (a : Sym) :
    (Sym.un (.bytes 0 4) .W64 a).eval env = BitVec.ofNat 64 ((a.eval env).toNat % 2 ^ 32) := by
  show Sym.bytesOf _ 0 4 = _
  simp [Sym.bytesOf]

section
variable [Host] {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {c : Ctx} {x : Input}
  {R : BitVec 64 → Prop} {r : Run}

/-- A niche tag's first word: `2^63` plus the variant's index. -/
theorem niche_word0 {dp : DataMem} {rb pend : List HeapBlock} {L F : Nat} {g : Nat → BitVec 64}
    {d : MachineData} (hp : PF C c x r dp rb pend L F g d) (hnok : ∀ bs, r.cpu C x ≠ .ok bs)
    (hnex : ∀ e, r.cpu C x ≠ .error (.execution e)) : (g 70).toNat = 2 ^ 63 + errIdx (r.cpu C x) := by
  rcases res_word0 hp.res with ⟨bs, h, -⟩ | ⟨e, h, -⟩ | ⟨-, -, h⟩
  · exact absurd h (hnok bs)
  · exact absurd h (hnex e)
  · exact h

/-- **A niche tag's block to `errHeap`**: the status `st`, R15 the tag. -/
theorem niche_errHeap (H : Hyp PR c x R r) {i j st : Nat} (hj : j ≠ 1) (hst : st < 2 ^ 32)
    {dp : DataMem} {rb : List HeapBlock} {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH (target i) (QTarget C c x r j dp rb) g s (rtRel c.σ₀.own))
    (hW : (r.W C c x).status = st) {S : SState} {s1 : MachineState}
    (hm : Match ((target i).envAt c.k g s.data) S s1.data) (hpc : s1.pc = Host.addrOf (c.k + errHeap.i))
    (hok : edgeOk2 [(29, .lit st)] (target i) errHeap 6 S [] = true)
    (hcv : ((target i).dirty ++ []).all (covered [(29, .lit st)] [] (target i) errHeap) = true) :
    At2 c.k c.m0 frameSize c.Out NoH errHeap (QErrHeap C c x r dp rb)
      (gOf [(29, .lit st)] ((target i).envAt c.k g s.data)) s1 (rtRel c.σ₀.own) := by
  obtain ⟨hp, hnok, hj', h48⟩ := hA.p
  have hnex : ∀ e, r.cpu C x ≠ .error (.execution e) := fun e h ↦ by
    rw [h] at hj'
    exact hj hj'.symm
  have h70 := niche_word0 hp hnok hnex
  have hk : Keeps g (gOf [(29, .lit st)] ((target i).envAt c.k g s.data)) := fun j h29 _ _ _ _ _ ↦
    gOf_notin _ (by simpa using fun h ↦ h29 h.symm)
  refine PF.next H.he rfl rfl rfl hA hp hm hpc hok rfl hcv hk
    ((gOf_notin _ (by simp)).trans hp.gw.len) ((gOf_notin _ (by simp)).trans hp.gw.fpc)
    hp.gw.lt (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) fun hp' ↦
      ⟨hp', hnok, hnex, ?_, ?_⟩
  · rw [gOf_notin _ (by simp), show ((target i).envAt c.k g s.data).vars 48 = g 48 from rfl, h48]
    have hlt := errIdx_lt (r.cpu C x)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_xor, h70, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rw [show (2 ^ 63 % 2 ^ 64 : Nat) = 2 ^ 63 by decide, Nat.mod_eq_of_lt (by omega)]
    generalize errIdx (r.cpu C x) = n at hlt ⊢
    interval_cases n <;> decide
  · show (BitVec.ofNat 64 st).toNat % 2 ^ 32 = _
    rw [BitVec.toNat_ofNat, hW]
    omega

/-- A niche tag has its first word's top bit set. -/
theorem niche_msb {dp : DataMem} {rb : List HeapBlock} {g : Nat → BitVec 64} {d : MachineData}
    {j : Nat} (hq : QTarget C c x r j dp rb g d) (hj : j ≠ 1) : (g 70).msb = true := by
  obtain ⟨hp, hnok, hj', -⟩ := hq
  have hnex : ∀ e, r.cpu C x ≠ .error (.execution e) := fun e h ↦ by
    rw [h] at hj'
    exact hj hj'.symm
  rw [msb_iff, niche_word0 hp hnok hnex]
  omega

/-- **The niche tags' blocks**, each a status then `errHeap`. -/
theorem t87_final (H : Hyp PR c x R r) {dp : DataMem} {rb : List HeapBlock} {g : Nat → BitVec 64}
    {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH (target 87) (QTarget C c x r 0 dp rb) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (Final C c x) s := by
  have hmsb := niche_msb hA.p (by decide)
  refine At2.walk H.hp hA wT87 ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ ↦ errHeap_final H (niche_errHeap H (st := 16) (by decide) (by decide) hA ?_ hm hpc
      (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) (by heavy_decide)),
      fun _ ⟨_, hc, _⟩ ↦ ?_, trivial⟩
  · obtain ⟨hp, hnok, hj, -⟩ := hA.p
    cases hres : r.cpu C x with
    | ok bs => exact absurd hres (hnok bs)
    | error e =>
      rw [hp.W_err hres]
      rw [hres] at hj
      cases e <;> simp_all [errIdx]; rfl
  · have := hc.1
    beta_reduce at this
    rw [eval_msb_and, eval_var, hmsb] at this
    cases this

theorem t168_final (H : Hyp PR c x R r) {dp : DataMem} {rb : List HeapBlock} {g : Nat → BitVec 64}
    {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH (target 168) (QTarget C c x r 4 dp rb) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (Final C c x) s := by
  have hmsb := niche_msb hA.p (by decide)
  refine At2.walk H.hp hA wT168 ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ ↦ errHeap_final H (niche_errHeap H (st := 19) (by decide) (by decide) hA ?_ hm hpc
      (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) (by heavy_decide)),
      fun _ ⟨_, hc, _⟩ ↦ ?_, trivial⟩
  · obtain ⟨hp, hnok, hj, -⟩ := hA.p
    cases hres : r.cpu C x with
    | ok bs => exact absurd hres (hnok bs)
    | error e =>
      rw [hp.W_err hres]
      rw [hres] at hj
      cases e <;> simp_all [errIdx]; rfl
  · have := hc.1
    beta_reduce at this
    rw [eval_msb_and, eval_var, hmsb] at this
    cases this

theorem t171_final (H : Hyp PR c x R r) {dp : DataMem} {rb : List HeapBlock} {g : Nat → BitVec 64}
    {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH (target 171) (QTarget C c x r 2 dp rb) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (Final C c x) s := by
  have hmsb := niche_msb hA.p (by decide)
  refine At2.walk H.hp hA wT171 ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ ↦ errHeap_final H (niche_errHeap H (st := 17) (by decide) (by decide) hA ?_ hm hpc
      (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) (by heavy_decide)),
      fun _ ⟨_, hc, _⟩ ↦ ?_, trivial⟩
  · obtain ⟨hp, hnok, hj, -⟩ := hA.p
    cases hres : r.cpu C x with
    | ok bs => exact absurd hres (hnok bs)
    | error e =>
      rw [hp.W_err hres]
      rw [hres] at hj
      cases e <;> simp_all [errIdx]; rfl
  · have := hc.1
    beta_reduce at this
    rw [eval_msb_and, eval_var, hmsb] at this
    cases this

theorem t174_final (H : Hyp PR c x R r) {dp : DataMem} {rb : List HeapBlock} {g : Nat → BitVec 64}
    {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH (target 174) (QTarget C c x r 3 dp rb) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (Final C c x) s := by
  have hmsb := niche_msb hA.p (by decide)
  refine At2.walk H.hp hA wT174 ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ ↦ errHeap_final H (niche_errHeap H (st := 18) (by decide) (by decide) hA ?_ hm hpc
      (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) (by heavy_decide)),
      fun _ ⟨_, hc, _⟩ ↦ ?_, trivial⟩
  · obtain ⟨hp, hnok, hj, -⟩ := hA.p
    cases hres : r.cpu C x with
    | ok bs => exact absurd hres (hnok bs)
    | error e =>
      rw [hp.W_err hres]
      rw [hres] at hj
      cases e <;> simp_all [errIdx]; rfl
  · have := hc.1
    beta_reduce at this
    rw [eval_msb_and, eval_var, hmsb] at this
    cases this

end

end

end ProverX64V3Clmul.Shim
