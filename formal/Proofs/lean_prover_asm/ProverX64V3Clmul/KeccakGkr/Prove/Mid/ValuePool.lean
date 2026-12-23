module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueXor
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueHead
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueJob
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKitSpec
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispPre

/-!
# `AtInstance::value`'s dispatch: `drain`'s contract for the kit (x86-64)

The job `fold_reduce` publishes (`vE`, `vM`: its bytes from the head's ghosts, its model from the
call), the output's bytes (`BfV`: the `T` accumulators' `128 T`), the site's facts of the result
(`ValV`: the accumulators' values combine to `accM c`) and `drain`'s precondition for the kit
(`PreV`), and `drain`'s contract in `DispSpecPool`'s form from `DrainSpecRaceFree` and
`ValueTrampSpec` (`drain_convV`, through `vDrain`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.FieldE (F192Unreduced)

@[expose] public section

variable [Kraken.Labels]

/-- **The job's bytes** from the head's ghosts (code offset `o` is region `0`'s `o + 16`): the
environment at code `192`, `view` at `1032`, `run` at `240`, `&fold` at `176`, `fold` at `576`, the
chunk at `168`, the `AtInstance` at `344`; the accumulators (`131`), `eq`'s buffer (`52`), `sums`'
(`82`). -/
def vE (c : Call) (g : Nat → BitVec 64) : VEnv where
  env := c.base + BitVec.ofNat 64 208
  view := c.base + BitVec.ofNat 64 1048
  run := c.base + BitVec.ofNat 64 256
  foldRef := c.base + BitVec.ofNat 64 192
  fold := c.base + BitVec.ofNat 64 592
  chunkP := c.base + BitVec.ofNat 64 184
  ai := c.base + BitVec.ofNat 64 360
  slots := g 131
  eq := g 52
  sums := g 82

/-- **The job's model**: `T` workers, `tasksM c` tasks of `chunkM c` steps, `eq`'s entries, `sums`'
pairs (the first of each). -/
def vM (c : Call) : VModel where
  T := c.X.T
  tasks := tasksM c
  chunk := chunkM c
  eqLen := (eqM c).size
  sumsLen := nM c
  eqv t := ofE ((eqM c).getD t 0)
  sumv t := ofE ((atM c).sums.getD (2 * t) 0)

/-- The output's bytes: the `T` accumulators. -/
def BfV (c : Call) (g : Nat → BitVec 64) : BitVec 64 → Prop := InRange (g 131) (128 * c.X.T)

/-- **What the dispatch leaves**: the accumulators' values combine to `accM c`. -/
def ValV (c : Call) (g : Nat → BitVec 64) (_σ : RtState) (_lines : Nat → BitVec 64 × Nat)
    (_σ' : RtState) (_lines' : Nat → BitVec 64 × Nat) (_m m' : MachineData) : Prop :=
  combine uxor uzero c.X.T (decT (g 131) c.X.T m'.dmem) = accM c

/-- **`drain`'s precondition for the kit**, `S` bytes of stack: the job's invariant, the runtime's
state, the workers' scratches, the job's bytes and the stack off the runtime's state, the stack none
of the job's bytes, `WORKER_ID`'s cell none of them; the accumulators' tags `0`, their bytes off the
stack, the runtime's memory and the pool's counter. -/
def PreV (S : Nat) (c : Call) (g : Nat → BitVec 64) (σ : RtState) (lines : Nat → BitVec 64 × Nat)
    (m : MachineData) : Prop :=
  VInv c.X.dtp (vE c g) (vM c) m.dmem ∧ RtAt c.rt σ m.dmem ∧
    TlsScratch σ c.X.T c.X.tbs c.X.off lines m.dmem ∧
    (∀ p, VJc (vE c g) (vM c) c.X.cell p ∨ scratchRet m S p →
      OffRt σ c.X.T c.X.tbs c.X.off lines p) ∧
    (∀ p, scratchRet m S p → ¬ VJc (vE c g) (vM c) c.X.cell p) ∧
    (∀ i < 8, ¬ VJ (vE c g) (vM c) (c.X.cell + BitVec.ofNat 64 i)) ∧
    (∀ w < c.X.T, slotTag m.dmem (slotA (g 131) w) = 0) ∧
    ∀ p, BfV c g p → ¬ scratch m S p ∧ ¬ RtMem σ c.X.T lines m.dmem p ∧
      ¬ InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 p

end

/-! ## `drain`'s contract -/

public section

variable [Kraken.Labels] {c : Call}

omit [Kraken.Labels] in
/-- The model's task values are the call's. -/
theorem vM_tv (c : Call) : (vM c).tv = taskV c := rfl

/-- The published job is the site's. -/
theorem vJob_eq (c : Call) (g : Nat → BitVec 64) :
    vJob (vE c g) (vM c) = valueSite.job c (tasksM c) := rfl

omit [Kraken.Labels] in
/-- **Claims write only the accumulators.** -/
theorem runClaims_out {buf : BitVec 64} {T : Nat} (hnw : NoWrap buf (128 * T))
    (tv : Nat → F192Unreduced) :
    ∀ (π : List Claim) (d : DataMem), SameOutside d (runClaims (vEff buf T tv) π d)
      (InRange buf (128 * T))
  | [], _ => fun _ _ ↦ rfl
  | cl :: π, d => fun p hp ↦ by
    rw [runClaims]
    refine (runClaims_out hnw tv π _ p hp).trans ?_
    by_cases hc : cl.worker < T
    · exact vEff_out _ _ _ _ _ fun hs ↦ hp (slotByte_inRange hnw hc hs)
    · simp only [vEff, ite_eq_right hc]

omit [Kraken.Labels] in
/-- The accumulators' values read only the buffer. -/
theorem decT_congr_on {buf : BitVec 64} {T : Nat} (hnw : NoWrap buf (128 * T)) {d d' : DataMem}
    (h : ∀ q, InRange buf (128 * T) q → d'.get? q = d.get? q) : decT buf T d' = decT buf T d := by
  funext w
  unfold decT
  split
  · exact slotDec_congr fun i hi ↦ h _ (slotByte_inRange hnw ‹_› (inRange_of_lt _ hi))
  · rfl

omit [Kraken.Labels] in
/-- The accumulators below `T` are mapped where the buffer is. -/
theorem slots_mapped {buf : BitVec 64} {T : Nat} {d : DataMem} (h : Mapped d buf (128 * T)) :
    ∀ w < T, Mapped d (slotA buf w) 8 := fun w hw i hi ↦ by
  unfold slotA
  rw [add_add]
  exact h _ (by omega)

end

public section

variable [Host] {c : Call}

/-- **`drain`'s contract for the kit** from `DrainSpecRaceFree` and `ValueTrampSpec`, `S` bytes of
stack for the claims, from tags `0`. -/
theorem drain_convV {S : Nat} (hd : DrainSpecRaceFree c.rt S c.X.cell c.X.off)
    (ht : ValueTrampSpec c.rt S c.X.tbs c.X.off c.X.cell c.X.dtp) (g : Nat → BitVec 64)
    (σ : RtState) (lines : Nat → BitVec 64 × Nat) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S c.X.T (valueSite.job c (tasksM c)) c.X.cell 0 c.X.w0 m ∧
        PreV (S + drainFrame) c g σ lines m)
      (fun m m' ↦ DispPost (S + drainFrame)
        (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8) (BfV c g) c.rt σ c.X.T c.X.tbs
        c.X.off lines (ValV c g) m m') := fun m ⟨hdp, hI, hrt, htls, hoff, hsc, hcell, h0, hbf⟩ ↦ by
  have hnw := hI.noWrap.2.2.2.2.2.2.2.2.2.2
  refine (vDrain hd ht hnw hI.slotsApart hcell 0 c.X.w0 σ lines m
    ⟨hdp, hI, fun _ _ _ ↦ trivial, ⟨fun _ h ↦ absurd h List.not_mem_nil,
      fun _ h ↦ absurd h List.not_mem_nil⟩, hrt, htls, hoff, hsc⟩).mono fun _ h ↦ h.imp_left ?_
  rintro ⟨h1, h2, ⟨cs, π, d, σ', lines', htl, hro, hd, hso, hst, -⟩, hsv, hdf⟩
  subst hd
  have hout := runClaims_out hnw (vM c).tv π m.dmem
  refine ⟨h1, h2, hsv, hdf, σ', lines', hst, fun p hp ↦ ?_, ?_⟩
  · refine (hso p fun hx ↦ ?_).trans (hout p fun hb ↦ hp (.inr (.inr (.inl hb))))
    rcases hx with hx | hx | hx | ⟨hx, -⟩
    · exact hp (.inl hx)
    · exact hp (.inr (.inl hx))
    · exact hx.elim
    · exact hp (.inr (.inr (.inr hx)))
  · show combine uxor uzero c.X.T (decT (g 131) c.X.T _) = accM c
    have hm : ∀ w < c.X.T, Mapped m.dmem (slotA (g 131) w) 8 := slots_mapped hI.slotsMapped
    have hag := fun q (hq : BfV c g q) ↦ hso q fun hx ↦ by
        obtain ⟨n1, n2, n3⟩ := hbf q hq
        rcases hx with hx | hx | hx | ⟨hx, -⟩
        · exact n1 hx
        · exact n3 hx
        · exact hx.elim
        · exact n2 hx
    rw [show g 131 = (vE c g).slots from rfl, show c.X.T = (vM c).T from rfl,
      decT_congr_on hnw hag, combine_runClaims hnw (vM c).tv htl hro h0 hm, vM_tv, accM_eq]
    rfl

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.drain_convV

end ProverX64V3Clmul.KeccakGkr.Prove
