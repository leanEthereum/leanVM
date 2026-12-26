module

public import ProverX64V3Clmul.Shim.Targets
import ProverAsm.Heavy
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.Shim.Cuts
import all ProverX64V3Clmul.Shim.Cuts
public meta import ProverX64V3Clmul.Shim.Contracts
public meta import ProverX64V3Clmul.Shim.Heap
public meta import ProverX64V3Clmul.Shim.Targets

/-!
# `leanvm_prover_prove`: `cpu::prove`'s `Execution` error

The jump table's target `.LBB32_51`: the fault's `pc` written to the output, the site's `String`
given back (`afterSite`), then (`faultStr`) a `Witness` fault's `String` (`afterWit`) and the
fault's status, to the second drop loop.
-/

namespace ProverX64V3Clmul.Shim

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch

@[expose] public section

variable {Trace Block : Type}

section
variable [Host] {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {c : Ctx} {x : Input}
  {R : BitVec 64 → Prop} {r : Run}

/-- `PF` with its blocks to give back named anew. -/
theorem PF.repend {dp : DataMem} {rb pend pend' : List HeapBlock} {L F : Nat} {g : Nat → BitVec 64}
    {d : MachineData} (hp : PF C c x r dp rb pend L F g d) (h : pend = pend') :
    PF C c x r dp rb pend' L F g d := h ▸ hp

/-- The ghosts past `Execution`'s site: its variant (49) and `pc` (67). -/
def sigX : List (Nat × Sym) :=
  [(49, .un (.bytes 0 4) .W64 (.var 73)), (67, .un (.bytes 0 4) .W64 (.var 82))]

/-- `Execution`'s words: its fault's variant, its `pc`, its blocks. -/
theorem exec_res {dp : DataMem} {rb pend : List HeapBlock} {L F : Nat} {g : Nat → BitVec 64}
    {d : MachineData} (hp : PF C c x r dp rb pend L F g d) {e : (EntryTypes Trace Block).ExecError}
    (hres : r.cpu C x = .error (.execution e)) :
    resF g 0 < 2 ^ 63 ∧ resF g 3 % 2 ^ 32 = faultIdx e.fault ∧ resF g 12 % 2 ^ 32 = e.pc ∧
      rb = vecBlock 1 (resF g 0) (resF g 1) ++
        (if faultIdx e.fault = 5 then vecBlock 1 (resF g 4) (resF g 5) else []) := by
  have h := hp.res
  rw [hres] at h
  exact h

/-- The fault's `pc` is below `2 ^ 32`. -/
theorem exec_pc_lt {dp : DataMem} {rb pend : List HeapBlock} {L F : Nat} {g : Nat → BitVec 64}
    {d : MachineData} (hp : PF C c x r dp rb pend L F g d) {e : (EntryTypes Trace Block).ExecError}
    (hres : r.cpu C x = .error (.execution e)) : e.pc < 2 ^ 32 := by
  rw [← (exec_res hp hres).2.2.1]
  omega

/-- A word of the result as `bytes 0 4` of its ghost. -/
theorem bytes4_var [Kraken.Labels] {env : Env} {g : Nat → BitVec 64} (hv : env.vars = g) (k : Nat) :
    (Sym.un (.bytes 0 4) .W64 (.var (70 + k))).eval env = BitVec.ofNat 64 (resF g k % 2 ^ 32) := by
  rw [bytes4_eval]
  show BitVec.ofNat 64 ((env.vars (70 + k)).toNat % 2 ^ 32) = _
  rw [hv]
  rfl

/-- The condition `w & w = 0` on the result's word `k`. -/
theorem and0_var [Kraken.Labels] {env : Env} {g : Nat → BitVec 64} (hv : env.vars = g) (k : Nat) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.var (70 + k)) (.var (70 + k))) (.lit 0)).eval env =
      decide (resF g k = 0) := by
  rw [eval_cmp0, eval_and_self]
  show (env.vars (70 + k) == 0#64) = _
  rw [hv, beq_eq_decide]
  congr 1
  exact propext ⟨fun h ↦ by simp [resF, h], fun h ↦ BitVec.eq_of_toNat_eq (by simpa [resF] using h)⟩

/-- The result's top bit: its first word's. -/
theorem msb_var [Kraken.Labels] {env : Env} {g : Nat → BitVec 64} (hv : env.vars = g) :
    (SBool.msb .W64 (.bin .and .W64 (.var 70) (.var 70))).eval env = decide (2 ^ 63 ≤ resF g 0) := by
  rw [eval_msb_and]
  show (env.vars 70).msb = _
  rw [hv]
  by_cases h : 2 ^ 63 ≤ resF g 0
  · simp only [h, decide_true]
    exact (msb_iff _).mpr h
  · simp only [h, decide_false]
    exact Bool.eq_false_iff.mpr fun h' ↦ h ((msb_iff _).mp h')

/-- **Past `Execution`'s site, and a `Witness` fault's `String`**: the status. -/
theorem afterWit_final (H : Hyp PR c x R r) {dp : DataMem} {rb : List HeapBlock}
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH afterWit (QWit C c x r dp rb) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (Final C c x) s := by
  obtain ⟨e, hres, h5, hp⟩ := hA.p
  have h0 := (exec_res hp hres).1
  have hW := hp.W_err hres
  refine At2.walk H.hp hA wAfterWit ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨_, hc, _⟩ ↦ ?_, fun _ ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · have := hc.1
    beta_reduce at this
    rw [msb_var (g := g) rfl] at this
    simp at this
    omega
  · exact PF.toL2 H rfl hA hp (by rw [hW]; rfl) (by rw [hW]; rfl) (by rw [hW]; rfl) hm hpc
      (σ := [(29, .lit 37)]) (lim := []) (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) rfl
      (by heavy_decide) (fun j hj ↦ gOf_notin _ (by simpa using fun h ↦ hj h.symm))
      (by rw [hW]; show 37 % 2 ^ 32 = ProverAsm.Model.Shim.faultStatusOf e.fault
          rw [faultStatus_eq, h5]; rfl)

/-- **Past `Execution`'s site**: a `Witness` fault's `String` given back, the fault's status. -/
theorem faultStr_final (H : Hyp PR c x R r) {dp : DataMem} {rb : List HeapBlock}
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH faultStr (QFault C c x r dp rb) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (Final C c x) s := by
  obtain ⟨e, hres, hp, h49⟩ := hA.p
  have h0 := (exec_res hp hres).1
  have hW := hp.W_err hres
  have hlt := faultIdx_lt e.fault
  have h5 : ∀ (env : Env), env.vars = g →
      (SBool.not (SBool.cmp .eq .W32 (.var 49) (.lit 5))).eval env = !decide (faultIdx e.fault = 5) :=
    fun env hv ↦ by
      rw [eval_not, eq5_eval _ hlt (by show env.vars 49 = _; rw [hv]; exact h49)]
  refine At2.walk H.hp hA wFaultStr ⟨trivial, trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun _ ⟨_, hc, _⟩ ↦ ?_, fun _ ⟨hm, hc, hpc⟩ ↦ ?_, fun _ ⟨_, hc, _⟩ ↦ ?_,
      fun _ ⟨hm, hc, hpc⟩ ↦ ?_, fun _ ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have := hc.1
    beta_reduce at this
    rw [msb_var (g := g) rfl] at this
    simp at this
    omega
  · -- Another variant: its status `RBP | 32`.
    have hne : faultIdx e.fault ≠ 5 := by
      have := hc.2.1
      beta_reduce at this
      rw [h5 (faultStr.envAt c.k g s.data) rfl] at this
      simpa using this
    have hp' := hp.repend (pend' := []) (by simp [hne])
    exact PF.toL2 H rfl hA hp' (by rw [hW]; rfl) (by rw [hW]; rfl) (by rw [hW]; rfl) hm hpc
      (σ := [(29, .bin .or .W32 (.var 49) (.lit 32))]) (lim := [])
      (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) rfl (by heavy_decide)
      (fun j hj ↦ gOf_notin _ (by simpa using fun h ↦ hj h.symm))
      (by
        rw [hW]
        show ((Sym.bin .or .W32 (.var 49) (.lit 32)).eval _).toNat % 2 ^ 32 =
          ProverAsm.Model.Shim.faultStatusOf e.fault
        rw [or32_eval (faultStr.envAt c.k g s.data) hlt h49, faultStatus_eq])
  · have := hc.1
    beta_reduce at this
    rw [msb_var (g := g) rfl] at this
    simp at this
    omega
  · -- A `Witness` fault, its `String` with no block: the status `37`.
    have h5' : faultIdx e.fault = 5 := by
      have := hc.2.2.1
      beta_reduce at this
      rw [h5 (faultStr.envAt c.k g s.data) rfl] at this
      simpa using this
    have h4 : resF g 4 = 0 := by
      have := hc.2.1
      beta_reduce at this
      rw [and0_var (g := g) (k := 4) rfl] at this
      simpa using this
    have hp' := hp.repend (pend' := []) (by simp [h5', h4, vecBlock])
    exact PF.toL2 H rfl hA hp' (by rw [hW]; rfl) (by rw [hW]; rfl) (by rw [hW]; rfl) hm hpc
      (σ := [(29, .lit 37)]) (lim := []) (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) rfl
      (by heavy_decide) (fun j hj ↦ gOf_notin _ (by simpa using fun h ↦ hj h.symm))
      (by rw [hW]; show 37 % 2 ^ 32 = ProverAsm.Model.Shim.faultStatusOf e.fault
          rw [faultStatus_eq, h5']; rfl)
  · -- A `Witness` fault: its `String`'s `free`.
    have h5' : faultIdx e.fault = 5 := by
      have := hc.2.1
      beta_reduce at this
      rw [h5 (faultStr.envAt c.k g s.data) rfl] at this
      simpa using this
    have h4 : resF g 4 ≠ 0 := by
      have := hc.1
      beta_reduce at this
      rw [and0_var (g := g) (k := 4) rfl] at this
      simpa using this
    have hp' := hp.repend (pend' := [(BitVec.ofNat 64 (resF g 5), 1 * resF g 4)])
      (by simp [h5', h4, vecBlock])
    refine (PF.free H.he H.hfree (B := afterWit) (P' := QWit C c x r dp rb) rfl rfl rfl rfl rfl hA
      hp' hm hpc rfl (lim := [(0, 0, 8)]) (by heavy_decide) (by rfl) (by heavy_decide) ?_
      (sg := []) (by heavy_decide) (by heavy_decide) (fun _ _ _ _ _ _ _ ↦ rfl) hp.gw.len
      hp.gw.fpc hp.gw.lt (fun _ h ↦ by cases h) rfl fun _ hp2 ↦ ⟨e, hres, h5', hp2⟩).bind
      fun _ h ↦ afterWit_final H h
    refine (hm.regs .rdi (.var 75) (by heavy_decide)).trans ?_
    simp [resF, eval_var]

/-- **Past `Execution`'s site's `free`**: to `faultStr`. -/
theorem afterSite_final (H : Hyp PR c x R r) {dp : DataMem} {rb : List HeapBlock}
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH afterSite (QFault C c x r dp rb) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (Final C c x) s := by
  obtain ⟨e, hres, hp, h49⟩ := hA.p
  refine At2.walk H.hp hA wAfterSite ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have h := PF.next H.he (B := faultStr) rfl rfl rfl hA hp hm hpc (σ := []) (lim := [])
    (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) rfl (by heavy_decide)
    (fun _ _ _ _ _ _ _ ↦ rfl) hp.gw.len hp.gw.fpc hp.gw.lt (fun _ h ↦ by cases h)
    (fun _ h ↦ by cases h) (P' := QFault C c x r dp rb) fun hp' ↦ ⟨e, hres, hp', h49⟩
  rw [gOf_nil] at h
  exact faultStr_final H h

/-- **`Execution`'s block**: its site's `String` given back (or none), the `pc` written. -/
theorem t177_final (H : Hyp PR c x R r) {dp : DataMem} {rb : List HeapBlock}
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH (target 177) (QTarget C c x r 1 dp rb) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (Final C c x) s := by
  obtain ⟨hp, hnok, hj, -⟩ := hA.p
  obtain ⟨e, hres⟩ : ∃ e, r.cpu C x = .error (.execution e) := by
    revert hj hnok
    cases r.cpu C x with
    | ok bs => intro h _; exact absurd rfl (h bs)
    | error e => cases e <;> simp [errIdx]
  obtain ⟨h0, h3, h12, hrb⟩ := exec_res hp hres
  have hpc32 := exec_pc_lt hp hres
  -- The ghosts past the site, over the target's environment.
  have hk : Keeps g (gOf sigX ((target 177).envAt c.k g s.data)) := fun j _ _ _ h49 _ h67 ↦
    gOf_notin _ (by simp [sigX]; omega)
  have h49 : gOf sigX ((target 177).envAt c.k g s.data) 49 = BitVec.ofNat 64 (faultIdx e.fault) := by
    show (Sym.un (.bytes 0 4) .W64 (.var (70 + 3))).eval _ = _
    rw [bytes4_var (g := g) rfl, h3]
  have h67 : gOf sigX ((target 177).envAt c.k g s.data) 67 = BitVec.ofNat 64 e.pc := by
    show (Sym.un (.bytes 0 4) .W64 (.var (70 + 12))).eval _ = _
    rw [bytes4_var (g := g) rfl, h12]
  have h66 : gOf sigX ((target 177).envAt c.k g s.data) 66 = BitVec.ofNat 64 0 :=
    (gOf_notin _ (by simp [sigX])).trans hp.gw.len
  have hr45 : ∀ k, (k = 4 ∨ k = 5) → resF (gOf sigX ((target 177).envAt c.k g s.data)) k = resF g k :=
    fun k hk' ↦ by
      simp only [resF]
      rw [gOf_notin _ (by simp [sigX]; omega)]
      rfl
  have hX : (if faultIdx e.fault = 5 then vecBlock 1 (resF g 4) (resF g 5) else []) =
      (if faultIdx e.fault = 5 then vecBlock 1 (resF (gOf sigX ((target 177).envAt c.k g s.data)) 4)
        (resF (gOf sigX ((target 177).envAt c.k g s.data)) 5) else []) := by
    rw [hr45 4 (by omega), hr45 5 (by omega)]
  refine At2.walk H.hp hA wT177 ⟨trivial, rfl, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ ↦ ?_, fun _ ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- No site's block.
    have hz : resF g 0 = 0 := by
      have := hc.1
      beta_reduce at this
      rw [and0_var (g := g) (k := 0) rfl] at this
      simpa using this
    have hp' := hp.repend (pend' := if faultIdx e.fault = 5 then vecBlock 1 (resF g 4) (resF g 5)
      else []) (by rw [hrb, hz]; simp [vecBlock])
    refine faultStr_final H (PF.next H.he (B := faultStr) rfl rfl rfl hA hp' hm hpc (σ := sigX)
      (lim := [(2, 24, 32)]) (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) rfl
      (by heavy_decide) hk h66 h67 ⟨by decide, by omega⟩ (fun _ h ↦ by cases h)
      (fun _ h ↦ by cases h) (P' := QFault C c x r dp rb) fun hp2 ↦
        ⟨e, hres, hp2.repend hX, h49⟩)
  · -- The site's `free`.
    have hz : resF g 0 ≠ 0 := by
      have := hc.1
      beta_reduce at this
      rw [and0_var (g := g) (k := 0) rfl] at this
      simpa using this
    have hp' := hp.repend (pend' := (BitVec.ofNat 64 (resF g 1), 1 * resF g 0) ::
      (if faultIdx e.fault = 5 then vecBlock 1 (resF g 4) (resF g 5) else []))
      (by rw [hrb]; simp [vecBlock, hz])
    refine (PF.free H.he H.hfree (B := afterSite) (P' := QFault C c x r dp rb) rfl rfl rfl rfl rfl
      hA hp' hm hpc rfl (lim := [(0, 0, 8), (2, 24, 32)]) (by heavy_decide) (by rfl)
      (by heavy_decide) ?_ (sg := sigX) (by heavy_decide) (by heavy_decide) hk h66 h67
      ⟨by decide, by omega⟩ (fun _ h ↦ by cases h) rfl fun _ hp2 ↦
        ⟨e, hres, hp2.repend hX, h49⟩).bind fun _ h ↦ afterSite_final H h
    refine (hm.regs .rdi (.var 71) (by heavy_decide)).trans ?_
    simp [resF, eval_var]

end

end

end ProverX64V3Clmul.Shim
