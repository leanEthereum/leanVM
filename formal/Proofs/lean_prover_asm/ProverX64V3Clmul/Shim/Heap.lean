module

public import ProverX64V3Clmul.Shim.Post
public import Elf.X64.Sym.Cfg.EdgeFast
import ProverAsm.Heavy
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.Shim.Cuts
import all ProverX64V3Clmul.Shim.Cuts
public meta import ProverX64V3Clmul.Shim.Contracts

/-!
# `leanvm_prover_prove`: the errors with a heap

The hypotheses of the walk (`Hyp`), the result's variants from its first word, and the cuts of an
error the result's niche tags (`.LBB32_58`, `errHeap`; `.LBB32_10`, `reads`; past its `free`,
`afterReads`), each to the second drop loop's entry, the result's blocks given back.
-/

namespace ProverX64V3Clmul.Shim

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch

@[expose] public section

variable {Trace Block : Type}

/-- **The walk's hypotheses**: the entry state, the run `start` returned, the code placed, the
contracts of `free`, of the program's drop glue and of `memcpy`. -/
structure Hyp [Host] (PR : ProgramRepr) (c : Ctx) (x : Input) (R : BitVec 64 → Prop) (r : Run) :
    Prop where
  he : EntryHyp c x R
  hr : RunOk PR c x r
  hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code c.k
  hfree : FreeSpec c.rt c.S
  hdrop : ProgramDropSpec PR c.rt c.S
  hmemcpy : MemcpySpec c.S

/-- The index of `cpu::prove`'s error variant (`ProveError`'s order), `0` for a proof. -/
def errIdx {T : Types} : Except (ProveError T) (List UInt8) → Nat
  | .error (.invalidRate _) => 0
  | .error (.execution _) => 1
  | .error (.unconstrainedReads _) => 2
  | .error (.witnessOutOfRange _) => 3
  | .error .grindFailed => 4
  | .ok _ => 0

/-! ## Evaluation -/

theorem eval_var [Host] {A : Cut2} {k : Nat} {g : Nat → BitVec 64} {d : MachineData}
    (j : Nat) : (Sym.var j).eval (A.envAt k g d) = g j := rfl

theorem eval_not [Kraken.Labels] (env : Env) (b : SBool) : (SBool.not b).eval env = !b.eval env :=
  rfl

theorem eval_msb_and [Kraken.Labels] (env : Env) (a : Sym) :
    (SBool.msb .W64 (.bin .and .W64 a a)).eval env = (a.eval env).msb := by
  show (low .W64 (BinOp.apply .and .W64 (a.eval env) (a.eval env))).msb = _
  simp [BinOp.apply]

theorem msb_iff (v : BitVec 64) : v.msb = true ↔ 2 ^ 63 ≤ v.toNat := by
  rw [BitVec.msb_eq_decide]
  simp

/-- A word below `2 ^ 64`, as a `BitVec 64`, compared with a literal. -/
theorem ofNat_beq {a n : Nat} (ha : a < 2 ^ 64) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 n) = decide (a = n) := by
  by_cases h : a = n
  · simp [h]
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    exact fun h' ↦ h ((ofNat_eq_iff ha hn).mp h')

/-- The result's first word, its variant. -/
theorem res_word0 {T : Types} {pcOf : T.ExecError → Nat} {faultOf : T.ExecError → ProverAsm.Model.Execute.Fault}
    {f : Nat → Nat} {d : DataMem} {res : Except (ProveError T) (List UInt8)} {bl : List HeapBlock}
    (h : ResultAt pcOf faultOf f d res bl) :
    (∃ bs, res = .ok bs ∧ f 0 = 2 ^ 64 - 1) ∨ (∃ e, res = .error (.execution e) ∧ f 0 < 2 ^ 63) ∨
      ((∀ bs, res ≠ .ok bs) ∧ (∀ e, res ≠ .error (.execution e)) ∧ f 0 = errTag (errIdx res)) := by
  match res, h with
  | .ok bs, h => exact .inl ⟨bs, rfl, h.1⟩
  | .error (.execution e), h => exact .inr (.inl ⟨e, rfl, h.1⟩)
  | .error (.invalidRate _), h => exact .inr (.inr ⟨nofun, nofun, h.1⟩)
  | .error (.unconstrainedReads _), h => exact .inr (.inr ⟨nofun, nofun, h.1⟩)
  | .error (.witnessOutOfRange _), h => exact .inr (.inr ⟨nofun, nofun, h.1⟩)
  | .error .grindFailed, h => exact .inr (.inr ⟨nofun, nofun, h.1⟩)

theorem errIdx_lt {T : Types} (res : Except (ProveError T) (List UInt8)) : errIdx res < 5 := by
  unfold errIdx; split <;> decide

section
variable [Host] {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {c : Ctx} {x : Input}
  {R : BitVec 64 → Prop} {r : Run}

/-- The entry's writes past `cpu::prove`, for an error: the buffer's not read. -/
theorem PF.W_err {dp : DataMem} {rb pend : List HeapBlock} {L F : Nat} {g : Nat → BitVec 64}
    {d : MachineData} (hp : PF C c x r dp rb pend L F g d) {e : ProveError (EntryTypes Trace Block)}
    (hres : r.cpu C x = .error e) :
    r.W C c x = ProverAsm.Model.Shim.proveWrites (fun e : (EntryTypes Trace Block).ExecError ↦ e.pc)
      (fun e : (EntryTypes Trace Block).ExecError ↦ e.fault) 0 0 (.error e) := by
  rw [Run.W_eq hp.rate, hres]
  unfold ProverAsm.Model.Shim.proveWrites
  simp only [hp.buf, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
  cases e <;> rfl

/-- The entry's writes past `cpu::prove`, for a proof. -/
theorem PF.W_ok {dp : DataMem} {rb pend : List HeapBlock} {L F : Nat} {g : Nat → BitVec 64}
    {d : MachineData} (hp : PF C c x r dp rb pend L F g d) {bs : List UInt8}
    (hres : r.cpu C x = .ok bs) :
    r.W C c x = if c.cap < bs.length then ⟨ProverAsm.Model.Shim.statusBufferTooSmall, bs.length, 0, none⟩
      else ⟨ProverAsm.Model.Shim.statusOk, bs.length, 0, some bs⟩ := by
  rw [Run.W_eq hp.rate, hres]
  unfold ProverAsm.Model.Shim.proveWrites
  simp only [hp.buf, ↓reduceIte]

/-- **To the second drop loop**, the leaf's ghosts' `GW` given: a leaf at its entry, the result's
blocks given back, a status. -/
theorem PF.toL2' (H : Hyp PR c x R r) {A : Cut2} (hrs : A.rs.take 6 = baseRs)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH A P g s (rtRel c.σ₀.own)) {dp : DataMem} {rb : List HeapBlock}
    {L F : Nat} (hp : PF C c x r dp rb [] L F g s.data) (hb : (r.W C c x).bytes = none)
    {S : SState} {s1 : MachineState} (hm : Match (A.envAt c.k g s.data) S s1.data)
    (hpc : s1.pc = Host.addrOf (c.k + (lEntry L2 true).i)) {σ : List (Nat × Sym)}
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A (lEntry L2 true) 6 S lim = true)
    (hlim : limOk A lim = true) (hcv : (A.dirty ++ lim).all (covered σ [] A (lEntry L2 true)) = true)
    (hgw : GW r (r.W C c x).length (r.W C c x).faultPc (gOf σ (A.envAt c.k g s.data)))
    (hst : (gOf σ (A.envAt c.k g s.data) 29).toNat % 2 ^ 32 = (r.W C c x).status) :
    Eventually (step1 Host.exe) (Final C c x) s1 := by
  have hrt := hp.rt
  rw [List.nil_append] at hrt
  exact ProverX64V3Clmul.Shim.entry2 H.he H.hr H.hp H.hfree H.hdrop
    (to_entry H.he hrs hA hrt hp.agree hp.df hm hpc hok hlim hcv hgw (by simpa using hst)
      fun bs h ↦ by rw [hb] at h; cases h)

/-- **To the second drop loop**: a leaf at its entry, the result's blocks given back, the writes'
`length` and `fault_pc` the output's, a status. -/
theorem PF.toL2 (H : Hyp PR c x R r) {A : Cut2} (hrs : A.rs.take 6 = baseRs)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH A P g s (rtRel c.σ₀.own)) {dp : DataMem} {rb : List HeapBlock}
    {L F : Nat} (hp : PF C c x r dp rb [] L F g s.data) (hL : L = (r.W C c x).length)
    (hF : F = (r.W C c x).faultPc) (hb : (r.W C c x).bytes = none) {S : SState}
    {s1 : MachineState} (hm : Match (A.envAt c.k g s.data) S s1.data)
    (hpc : s1.pc = Host.addrOf (c.k + (lEntry L2 true).i)) {σ : List (Nat × Sym)}
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A (lEntry L2 true) 6 S lim = true)
    (hlim : limOk A lim = true) (hcv : (A.dirty ++ lim).all (covered σ [] A (lEntry L2 true)) = true)
    (hσ : ∀ j, j ≠ 29 → gOf σ (A.envAt c.k g s.data) j = g j)
    (hst : (gOf σ (A.envAt c.k g s.data) 29).toNat % 2 ^ 32 = (r.W C c x).status) :
    Eventually (step1 Host.exe) (Final C c x) s1 := by
  subst hL hF
  exact PF.toL2' H hrs hA hp hb hm hpc hok hlim hcv
    (hp.gw.mono (fun j hj ↦ hσ j (by omega)) ((hσ 66 (by omega)).trans hp.gw.len)
      ((hσ 67 (by omega)).trans hp.gw.fpc) hp.gw.lt) hst

/-! ## The cuts -/

/-- Past the unconstrained reads' `free`: the status. -/
def QAfterReads (C : Callees (EntryTypes Trace Block)) (c : Ctx) (x : Input) (r : Run)
    (dp : DataMem) (rb : List HeapBlock) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PF C c x r dp rb [] 0 0 g d ∧ (∃ cells, r.cpu C x = .error (.unconstrainedReads cells)) ∧
    (g 29).toNat % 2 ^ 32 = (r.W C c x).status

/-- `.LBB32_10`, the unconstrained reads: their block to give back, the status. -/
def QReads (C : Callees (EntryTypes Trace Block)) (c : Ctx) (x : Input) (r : Run)
    (dp : DataMem) (rb : List HeapBlock) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PF C c x r dp rb rb 0 0 g d ∧ (∃ cells, r.cpu C x = .error (.unconstrainedReads cells)) ∧
    (g 29).toNat % 2 ^ 32 = (r.W C c x).status

/-- `.LBB32_58`, an error of a niche tag: the tag in R15 (ghost 48), the status. -/
def QErrHeap (C : Callees (EntryTypes Trace Block)) (c : Ctx) (x : Input) (r : Run)
    (dp : DataMem) (rb : List HeapBlock) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PF C c x r dp rb rb 0 0 g d ∧ (∀ bs, r.cpu C x ≠ .ok bs) ∧
    (∀ e, r.cpu C x ≠ .error (.execution e)) ∧ g 48 = BitVec.ofNat 64 (errIdx (r.cpu C x)) ∧
    (g 29).toNat % 2 ^ 32 = (r.W C c x).status

theorem W_err_zero {dp : DataMem} {rb pend : List HeapBlock} {L F : Nat} {g : Nat → BitVec 64}
    {d : MachineData} (hp : PF C c x r dp rb pend L F g d) (hne : ∀ e, r.cpu C x ≠ .error (.execution e))
    (hok : ∀ bs, r.cpu C x ≠ .ok bs) :
    (r.W C c x).length = 0 ∧ (r.W C c x).faultPc = 0 ∧ (r.W C c x).bytes = none := by
  cases hres : r.cpu C x with
  | ok bs => exact absurd hres (hok bs)
  | error e =>
    rw [hp.W_err hres]
    cases e with
    | execution e => exact absurd hres (hne e)
    | _ => exact ⟨rfl, rfl, rfl⟩

/-- **Past the unconstrained reads' `free`.** -/
theorem afterReads_final (H : Hyp PR c x R r) {dp : DataMem} {rb : List HeapBlock}
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH afterReads (QAfterReads C c x r dp rb) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (Final C c x) s := by
  obtain ⟨hp, ⟨cells, hres⟩, hst⟩ := hA.p
  obtain ⟨hL, hF, hb⟩ := W_err_zero hp (by simp [hres]) (by simp [hres])
  exact At2.walk H.hp hA wAfterReads ⟨trivial, trivial⟩
    ⟨fun _ ⟨hm, _, hpc⟩ ↦ PF.toL2 H rfl hA hp hL.symm hF.symm hb hm hpc (σ := []) (lim := [])
      (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) rfl (by heavy_decide) (fun _ _ ↦ rfl) hst,
      trivial⟩

/-- **The unconstrained reads**: their block's `free`, or none. -/
theorem reads_final (H : Hyp PR c x R r) {dp : DataMem} {rb : List HeapBlock}
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH reads (QReads C c x r dp rb) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (Final C c x) s := by
  obtain ⟨hp, ⟨cells, hres⟩, hst⟩ := hA.p
  obtain ⟨hL, hF, hb⟩ := W_err_zero hp (by simp [hres]) (by simp [hres])
  have hrb := hp.res
  rw [hres] at hrb
  obtain ⟨-, hrb⟩ := hrb
  have hlt : resF g 1 < 2 ^ 64 := (g 71).isLt
  refine At2.walk H.hp hA wReads ⟨trivial, rfl, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ ↦ ?_, fun _ ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have h0 : resF g 1 = 0 := by
      have := hc.1
      beta_reduce at this
      rw [eval_cmp0, eval_var] at this
      exact (ofNat_eq_iff hlt (by decide)).mp (by simpa [resF] using this)
    have hp' : PF C c x r dp rb [] 0 0 g s.data := by
      have : rb = [] := by rw [hrb, h0]; rfl
      rw [← this]
      exact hp
    exact PF.toL2 H rfl hA hp' hL.symm hF.symm hb hm hpc (σ := []) (lim := [])
      (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) rfl (by heavy_decide) (fun _ _ ↦ rfl) hst
  · have h0 : resF g 1 ≠ 0 := by
      have := hc.1
      beta_reduce at this
      rw [eval_cmp0, eval_var] at this
      intro h0
      have h71 : g 71 = 0#64 := BitVec.eq_of_toNat_eq (by simpa [resF] using h0)
      rw [h71] at this
      exact absurd this (by decide)
    have hrb' : rb = [(BitVec.ofNat 64 (resF g 2), 4 * resF g 1)] := by
      rw [hrb]; simp [vecBlock, h0]
    rw [hrb'] at hp
    refine (PF.free H.he H.hfree (B := afterReads)
      (P' := QAfterReads C c x r dp [(BitVec.ofNat 64 (resF g 2), 4 * resF g 1)]) rfl rfl rfl rfl rfl hA hp hm hpc rfl
      (lim := [(0, 0, 8)]) (by heavy_decide) (by rfl) (by heavy_decide) ?_ (sg := [])
      (by heavy_decide) (by heavy_decide) (fun _ _ _ _ _ _ _ ↦ rfl) hp.gw.len hp.gw.fpc hp.gw.lt
      (fun _ h ↦ by cases h) rfl fun s2 hp2 ↦ ?_).bind fun _ h ↦ afterReads_final H h
    · refine (hm.regs .rdi (.var 72) (by heavy_decide)).trans ?_
      simp [resF, eval_var]
    · exact ⟨hp2, ⟨cells, hres⟩, hst⟩

/-- **An error of a niche tag**: the unconstrained reads, or a status alone. -/
theorem errHeap_final (H : Hyp PR c x R r) {dp : DataMem} {rb : List HeapBlock}
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH errHeap (QErrHeap C c x r dp rb) g s (rtRel c.σ₀.own)) :
    Eventually (step1 Host.exe) (Final C c x) s := by
  obtain ⟨hp, hnok, hnex, h48, hst⟩ := hA.p
  obtain ⟨hL, hF, hb⟩ := W_err_zero hp hnex hnok
  have hidx := errIdx_lt (r.cpu C x)
  refine At2.walk H.hp hA wErrHeap ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ ↦ ?_, fun _ ⟨hm, hc, hpc⟩ ↦ ?_, fun _ ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- The tag `2`: the unconstrained reads.
    have h2 : errIdx (r.cpu C x) = 2 := by
      have := hc.1
      beta_reduce at this
      rw [eval_cmp, eval_var, h48, eval_lit, ofNat_beq (by omega) (by decide)] at this
      simpa using this
    have hres : ∃ cells, r.cpu C x = .error (.unconstrainedReads cells) := by
      revert h2 hnok hnex
      cases r.cpu C x with
      | ok bs => intro h; exact absurd rfl (h bs)
      | error e => cases e <;> simp [errIdx]
    have h := PF.next H.he (B := reads) rfl rfl rfl hA hp hm hpc (σ := []) (lim := [])
      (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) rfl (by heavy_decide)
      (fun _ _ _ _ _ _ _ ↦ rfl) hp.gw.len hp.gw.fpc hp.gw.lt (fun _ h ↦ by cases h)
      (fun _ h ↦ by cases h) (P' := QReads C c x r dp rb) fun hp' ↦ ⟨hp', hres, hst⟩
    rw [gOf_nil] at h
    exact reads_final H h
  · -- The tags `0`, `3`, `4`: no block.
    have h12 : errIdx (r.cpu C x) ≠ 1 ∧ errIdx (r.cpu C x) ≠ 2 := by
      have h1 := hc.1
      beta_reduce at h1
      have h2 := hc.2.1
      rw [eval_not, eval_cmp, eval_var, h48, eval_lit, ofNat_beq (by omega) (by decide)] at h1
      rw [eval_cmp, eval_var, h48, eval_lit, ofNat_beq (by omega) (by decide)] at h2
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at h1 h2
      exact ⟨h1, h2⟩
    have hrb : rb = [] := by
      have hr := hp.res
      revert hr h12 hnok hnex
      cases r.cpu C x with
      | ok bs => intro h; exact absurd rfl (h bs)
      | error e => cases e <;> simp [errIdx, ResultAt]
    subst hrb
    exact PF.toL2 H rfl hA hp hL.symm hF.symm hb hm hpc (σ := []) (lim := [])
      (edgeOk2_of_edgeOkF (k0 := 18) (by heavy_decide)) rfl (by heavy_decide) (fun _ _ ↦ rfl) hst
  · -- The tag `1` is the execution's, which has none.
    exfalso
    have h1 := hc.1
    beta_reduce at h1
    rw [eval_not, eval_cmp, eval_var, h48, eval_lit, ofNat_beq (by omega) (by decide)] at h1
    simp only [Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq] at h1
    revert h1 hnok hnex
    cases r.cpu C x with
    | ok bs => intro h; exact absurd rfl (h bs)
    | error e => cases e <;> simp [errIdx]

end

end

end ProverX64V3Clmul.Shim
