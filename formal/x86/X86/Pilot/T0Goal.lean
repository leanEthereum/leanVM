module

public import X86.Pilot.T0Entry
public import X86.Pilot.T0Alloc

/-!
# The end statement's goal on the SC machine (S5)

`goal_sc`: at a state `y` related to thread 0's view `s'` (`Rel0`, `%fs` base thread 0's at the entry), where the view
reached its return with `End.Post` from the entry's view (`d0`), thread 0 on the machine is at the entry's return
address, RSP 8 above, and `PostMT` holds on the machine's memory (`GoalSC`); `Rel0`'s `Fix0` for the entry's memory
gives `NUM_THREADS`' bytes unchanged and the registry's bytes still data memory. The output fits its buffer
(`hfit`, a fact of the target). Bytes of `V0` follow from the view's `Post` (`ViewOf`: the view off the registry is the
machine on `V`); the others are `POOL`'s, `errno`'s, the registry's (all excluded or kept data memory by `MTInv`),
`IN_TASK`'s (zero at both ends: `IdleP.main`) and `NUM_THREADS`'.
-/

namespace X86.Pilot.T0Goal

open Std X86 X86.End X86.EndMT X86.Conc X86.Conc.Rel X86.Pilot.PoolEnd X86.Pilot.T0Rel X86.Pilot.T0Entry

@[expose] public section

theorem win_nw {m : MachineData} {S : Nat} (h : StackOk m S) : NoWrap (stackWin S m) (S + 8) := by
  obtain ⟨h1, h2, -⟩ := h
  unfold NoWrap stackWin
  have := (rspOf m).isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : S < 2 ^ 64)]
  omega

section
variable [Host] [AllocModel]

/-- **The SC goal**: thread 0 at the entry's return address, RSP 8 above, `PostMT` on the machine's memory. -/
def GoalSC (T : Target) (errno : BitVec 64 → BitVec 64 → Prop) (σ0 : CState) (t0 : Thread) (σ : CState) : Prop :=
  ∃ t', σ.threads 0 = some t' ∧ t'.pc = retOf (tdata t0 σ0.mem) ∧ rspOf t'.cpu = rspOf t0.cpu + 8#64 ∧
    PostMT T errno (tdata t0 σ0.mem) (tdata t' σ.mem)

/-- **The view's goal** at thread 0's return, from the entry's view `m0`. -/
def GoalV (T : Target) (m0 : MachineData) (s : MachineState) : Prop :=
  s.pc = retOf m0 ∧ rspOf s.data = rspOf m0 + 8#64 ∧ Post T stackBytes m0 s.data

/-- **The output fits its buffer.** -/
def Fits (T : Target) : Prop := ∀ m out, T.fvProve (inputOf m) (capOf m) = .ok out → out.length ≤ capOf m

omit [Host] in
/-- The view off the registry is the machine where it is data memory. -/
theorem view_get {σ : CState} {V : BitVec 64 → Prop} {d : DataMem} (hvw : ViewOf σ V d) {p : BitVec 64}
    (hr : ¬ Alloc.Reg p) (hs : (d.get? p).isSome) : σ.mem.get? p = d.get? p := by
  rw [hvw.mem p hr] at hs ⊢
  by_cases hv : V p
  · rw [rget_of hv]
  · rw [rget_not hv] at hs
    cases hs

theorem d0_get {e : Env} {σ : CState} {p : BitVec 64} (hv : V0 e σ p) : (d0 e σ).get? p = σ.mem.get? p :=
  rget_of (.inl hv)

/-- **S5 on the SC machine.** -/
theorem goal_sc {T : Target} {errno : BitVec 64 → BitVec 64 → Prop} {e : Env} {σ0 : CState} {t0 : Thread}
    (hpre : PreMT T errno σ0 t0) (hs : Single σ0 t0) (h0 : e.i0 = 0) (he : e.errno = errno) (hfit : Fits T)
    {V : BitVec 64 → Prop} {s' : MachineState} {y : CState × Ghost}
    (hG : GoalV T (tdata t0 (d0 e σ0)) s') (hR : Rel0 e t0.fs σ0.mem V s' y) :
    GoalSC T errno σ0 t0 y.1 := by
  obtain ⟨σ, g⟩ := y
  obtain ⟨t', d', ht', -, rfl, hvw, hI⟩ := hR
  have hnum : ∀ p, InRange numThreadsAddr 8 p → σ.mem.get? p = σ0.mem.get? p := fun p hp ↦ (hI.fix.1 p hp).1
  have hrg := hI.fix.2
  obtain ⟨hpc, hrsp, hres, ⟨hcs, hkept, hdf⟩, hK⟩ := hG
  have ha := hpre.pre.1
  have hE := hpre.errno
  have hreg := fun {a : BitVec 64} {n : Nat} ↦ v0_region (e := e) hpre hs h0 he (a := a) (n := n)
  -- the arguments' regions are thread 0's
  have hwin : ∀ p, InRange (stackWin stackBytes (tdata t0 σ0.mem)) (stackBytes + 8) p → V0 e σ0 p :=
    fun p ↦ hreg ha.stack.2.2 (win_nw ha.stack) (fun b k h ↦ (ha.statics b k h).2.2.1) ha.stackG
      (fun p hp ↦ (hE p hp).2.1)
  have hinp : ∀ p, InRange (reg (tdata t0 σ0.mem) .rdx) (reg (tdata t0 σ0.mem) .rcx).toNat p → V0 e σ0 p :=
    fun p ↦ hreg ha.input ha.inputNw (fun b k h ↦ (ha.statics b k h).2.2.2.2.2.2.1) ha.inputG
      (fun p hp ↦ (hE p hp).2.2.2.2.2.1)
  have hout : ∀ p, InRange (outOf (tdata t0 σ0.mem)) (capOf (tdata t0 σ0.mem)) p → V0 e σ0 p :=
    fun p ↦ hreg ha.out ha.outNw (fun b k h ↦ (ha.statics b k h).2.2.2.2.1) ha.outG
      (fun p hp ↦ (hE p hp).2.2.2.1)
  -- thread 0 at the return
  have ht0 : σ.threads e.i0 = some t' := by rw [h0]; exact ht'
  have hfs : t'.fs = t0.fs := hI.mt.fsEq t' ht0
  have hl : Mem.loadInt (d0 e σ0) (rspOf (tdata t0 σ0.mem)) 8 = Mem.loadInt σ0.mem (rspOf (tdata t0 σ0.mem)) 8 :=
    loadInt_agree (le_refl 8) fun p hp ↦ by
      rw [← T0Lift.get_eq, ← T0Lift.get_eq]
      exact d0_get (hwin p (T0Alloc.inWin ha.stack.1 (win_nw ha.stack) hp))
  have hret : retOf (tdata t0 (d0 e σ0)) = retOf (tdata t0 σ0.mem) := by
    unfold retOf
    exact congrArg (fun x ↦ Int64.ofBitVec (BitVec.ofInt 64 (x.getD 0))) hl
  have hin : inputOf (tdata t0 (d0 e σ0)) = inputOf (tdata t0 σ0.mem) := by
    unfold inputOf bytesOf
    refine List.map_congr_left fun i hi ↦ ?_
    have hi' := List.mem_range.mp hi
    exact congrArg (fun o ↦ Option.getD o 0)
      (d0_get (hinp _ (inRange_ofNat' hi' (by have := ha.inputNw; unfold NoWrap at this; omega))))
  refine ⟨t', ht', hret ▸ hpc, hrsp, ?_, ⟨hcs, fun p hp ↦ ?_, hdf⟩, fun p hp hn ↦ ?_⟩
  · -- the result
    have hfp : T.fvProve (inputOf (tdata t0 (d0 e σ0))) (capOf (tdata t0 (d0 e σ0))) =
        T.fvProve (inputOf (tdata t0 σ0.mem)) (capOf (tdata t0 σ0.mem)) := by rw [hin]; rfl
    unfold Result at hres ⊢
    rw [hfp] at hres
    cases hc : T.fvProve (inputOf (tdata t0 σ0.mem)) (capOf (tdata t0 σ0.mem)) with
    | error er => simp only [hc] at hres ⊢; exact hres
    | ok out =>
      simp only [hc] at hres ⊢
      obtain ⟨hrax, hb⟩ := hres
      refine ⟨hrax, fun i hi ↦ ?_⟩
      have hb' : d'.get? (outOf (tdata t0 σ0.mem) + BitVec.ofNat 64 i) = some out[i] := hb i hi
      have hle : out.length ≤ capOf (tdata t0 σ0.mem) := hfit _ out hc
      have hv := hout _ (inRange_ofNat' (Nat.lt_of_lt_of_le hi hle)
        (by have := ha.outNw; unfold NoWrap at this; omega))
      show σ.mem.get? _ = _
      rw [view_get hvw hv.2.2.2 (by rw [hb']; rfl)]
      exact hb'
  · -- data memory kept
    by_cases hv : V0 e σ0 p
    · have h1 : ((d0 e σ0).get? p).isSome := by rw [d0_get hv]; exact hp
      have h2 := hkept p h1
      show (σ.mem.get? p).isSome
      rw [view_get hvw hv.2.2.2 h2]
      exact h2
    rcases v0_or hs h0 hp hv with hb | hit | herr | hn | hr
    · exact hI.mt.poolMapped p hb
    · obtain ⟨ws, wk, pub, qw, hIP⟩ := hI.mt.idle
      obtain ⟨u, hu, -, hz, -⟩ := hIP.main
      rw [ht0] at hu
      cases hu
      show (σ.mem.get? p).isSome
      rw [hit, ← hfs, hz]
      rfl
    · exact hI.mt.errMapped p herr
    · show (σ.mem.get? p).isSome
      rw [hnum p hn]
      exact hp
    · exact hrg p hr hp
  · -- kept outside the changes, `POOL` and `errno`
    by_cases hv : V0 e σ0 p
    · have h1 : ((d0 e σ0).get? p).isSome := by rw [d0_get hv]; exact hp
      have h2 : d'.get? p = (d0 e σ0).get? p := hK p h1 fun hc ↦ hn (.inl hc)
      have h3 : (d'.get? p).isSome := by rw [h2]; exact h1
      show σ.mem.get? p = σ0.mem.get? p
      rw [view_get hvw hv.2.2.2 h3]
      exact h2.trans (d0_get hv)
    rcases v0_or hs h0 hp hv with hb | hit | herr | hnm | hr
    · exact absurd (.inr (.inl (pool72 hb))) hn
    · obtain ⟨ws, wk, pub, qw, hIP⟩ := hI.mt.idle
      obtain ⟨u, hu, -, hz, -⟩ := hIP.main
      rw [ht0] at hu
      cases hu
      show σ.mem.get? p = σ0.mem.get? p
      have hz' : σ.mem.get? (inTaskOf t0.fs) = some 0 := hfs ▸ hz
      rw [hit, hz']
      exact (ha.inTask : σ0.mem.get? (inTaskOf t0.fs) = some 0).symm
    · exact absurd (.inr (.inr (he ▸ herr))) hn
    · exact hnum p hnm
    · exact absurd (.inl (.inr (.inr hr))) hn

end

end

end X86.Pilot.T0Goal
