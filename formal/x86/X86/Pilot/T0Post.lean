module

public import X86.Pilot.T0Tso
public import X86.Cfg.TsoRed3View

/-!
# The goal's bytes on x86-TSO (the goal's transfer, thread 0's view)

`parkedT_post`: at a parked coupling (`T0Tso.ParkedT`), thread 0 on the TSO state is at the entry's return address,
RSP 8 above, and `PostMT` holds on its TSO view. The SC goal (`T0Goal.goal_sc`) holds at the replay's end `y`; thread
0's TSO state is `y`'s up to its carried memory (`Coupled3.threads`), and its view agrees with `y`'s memory on every
byte `PostMT` reads (`parked_view`): the bytes of `V` and `IN_TASK`'s, thread 0's at `y`'s ghost, which is the
coupling's (`Replay.own`, `Coupled3.view`), and `NUM_THREADS`', `ro` (`Coupled3.view_ro`). Data memory is the
same at both (`Coupled3.view_mem_iff`).
-/

namespace X86.Pilot.T0Post

open Std X86 X86.End X86.EndMT X86.Conc X86.Conc.Rel X86.Pilot.PoolEnd X86.Pilot.T0Rel X86.Pilot.T0Entry
  X86.Pilot.T0Goal X86.Pilot.T0Tso

@[expose] public section

section
variable [Host] [AllocModel]

/-- **Thread 0's TSO view at a parked coupling** agrees with the replay's end on the entry's bytes of thread 0
(`V0`), `IN_TASK`'s and `NUM_THREADS`'. -/
theorem parked_view (hK : TsoReduction.KrakenKeeps) (hS : KrakenStores) {O : Oracle} {T : Target} {e : Env}
    {σ0 : CState} {t0 : Thread} (h0 : e.i0 = 0) {τ : TState} {x y : CState × Ghost} {l : List (Nat × Entry)}
    (hc : Coupled3 O τ x l y) (hok : ∀ i en, (i, en) ∈ l → OkEntry x.2 i en) (hy : Parked T e σ0 t0 y)
    {p : BitVec 64} (hp : V0 e σ0 p ∨ p = inTaskOf t0.fs ∨ InRange numThreadsAddr 8 p) :
    (τ.view 0).get? p = y.1.mem.get? p := by
  obtain ⟨s, V, hG, t, d, ht, -, rfl, hvw, hI⟩ := hy
  have hown : y.2.own = x.2.own := hc.replay.own
  obtain ⟨ws, wk, pub, qw, hIP, hEO⟩ := hI.own
  have h0' : ∀ q, y.2.own q = .thread e.i0 → (τ.view 0).get? q = y.1.mem.get? q := fun q hq ↦ by
    rw [T0Lift.get_eq, T0Lift.get_eq]
    exact (hc.view 0 q (by rw [← hown, hq, h0])).symm
  rcases hp with hv | rfl | hn
  · refine h0' p (own_of_V hI.own hI.v ?_)
    obtain ⟨-, -, -, ⟨-, hkV, -⟩, -⟩ := hG
    have h2 : (d.get? p).isSome := hkV p (by show ((d0 e σ0).get? p).isSome; rw [d0_get hv]; exact hv.1)
    refine Classical.byContradiction fun hn ↦ ?_
    rw [hvw.mem p hv.2.2.2, rget_not hn] at h2
    cases h2
  · obtain ⟨u, hu, -, hz, hwr⟩ := hIP.main
    have hfs : u.fs = t0.fs := hI.mt.fsEq u hu
    rw [hfs] at hz hwr
    obtain ⟨hpb, hpn⟩ := hI.mt.statics _ (.inl rfl)
    exact h0' _ ((hEO.1 _ (by rw [hz]; rfl)).2.2.2 hpb hpn fun dw hd ↦ (hwr dw hd).1)
  · have hro : x.2.own p = .ro := by
      rw [← hown]
      exact (hEO.1 p (by rw [(hI.fix.1 p hn).1]; exact (hI.fix.1 p hn).2)).2.1 hn
    rw [T0Lift.get_eq, T0Lift.get_eq]
    exact (hc.view_ro hK hS hok hro 0).symm

/-- **The goal's transfer, thread 0's part**: at a parked coupling, thread 0 on x86-TSO is at the entry's return
address, RSP 8 above, with `PostMT` on its view. -/
theorem parkedT_post (hK : TsoReduction.KrakenKeeps) (hS : KrakenStores) {O : Oracle} {T : Target} {e : Env}
    {errno : BitVec 64 → BitVec 64 → Prop} {σ0 : CState} {t0 : Thread} (hpre : PreMT T errno σ0 t0)
    (hs : Single σ0 t0) (h0 : e.i0 = 0) (herr : e.errno = errno) (hfit : Fits T) {τ : TState}
    (hP : ParkedT O T e σ0 t0 τ) :
    ∃ t', τ.c.threads 0 = some t' ∧ t'.pc = retOf (tdata t0 σ0.mem) ∧ rspOf t'.cpu = rspOf t0.cpu + 8#64 ∧
      PostMT T errno (tdata t0 σ0.mem) (tdata t' (τ.view 0)) := by
  obtain ⟨x, l, y, hc, hok, hy, -⟩ := hP
  obtain ⟨s, V, hG, hR⟩ := hy
  obtain ⟨t1, ht1, hpc, hrsp, hres, ⟨hcs, hkept, hdf⟩, hK0⟩ := goal_sc hpre hs h0 herr hfit hG hR
  obtain ⟨t', ht', hteq⟩ := normThreads_some_at (congrFun hc.threads 0).symm ht1
  have htd : tdata t' (τ.view 0) = tdata t1 (τ.view 0) := by rw [hteq]; rfl
  have hpc' : t'.pc = t1.pc := by rw [hteq]; rfl
  have hrsp' : rspOf t'.cpu = rspOf t1.cpu := by rw [hteq]; rfl
  have hag := fun {p : BitVec 64} (hp : V0 e σ0 p ∨ p = inTaskOf t0.fs ∨ InRange numThreadsAddr 8 p) ↦
    parked_view hK hS h0 hc hok ⟨s, V, hG, hR⟩ hp
  have ha := hpre.pre.1
  have hE := hpre.errno
  have hout : ∀ p, InRange (outOf (tdata t0 σ0.mem)) (capOf (tdata t0 σ0.mem)) p → V0 e σ0 p :=
    fun p ↦ v0_region hpre hs h0 herr ha.out ha.outNw (fun b k h ↦ (ha.statics b k h).2.2.2.2.1) ha.outG
      (fun p hp ↦ (hE p hp).2.2.2.1)
  refine ⟨t', ht', hpc'.trans hpc, hrsp'.trans hrsp, ?_⟩
  rw [htd]
  refine ⟨?_, ⟨hcs, fun p hp ↦ ?_, hdf⟩, fun p hp hn ↦ ?_⟩
  · unfold Result at hres ⊢
    cases hfp : T.fvProve (inputOf (tdata t0 σ0.mem)) (capOf (tdata t0 σ0.mem)) with
    | error er => simp only [hfp] at hres ⊢; exact hres
    | ok out =>
      simp only [hfp] at hres ⊢
      obtain ⟨hrax, hb⟩ := hres
      refine ⟨hrax, fun i hi ↦ ?_⟩
      have hle : out.length ≤ capOf (tdata t0 σ0.mem) := hfit _ out hfp
      have hv := hout _ (inRange_ofNat' (Nat.lt_of_lt_of_le hi hle)
        (by have := ha.outNw; unfold NoWrap at this; omega))
      show (τ.view 0).get? _ = _
      rw [hag (.inl hv)]
      exact hb i hi
  · show ((τ.view 0).get? p).isSome
    have h := hkept p hp
    change (y.1.mem.get? p).isSome at h
    rw [T0Lift.get_eq, ← ExtHashMap.mem_iff_isSome_getElem?] at h ⊢
    exact (hc.view_mem_iff hK hS 0 p).mp h
  · show (τ.view 0).get? p = σ0.mem.get? p
    have hy : y.1.mem.get? p = σ0.mem.get? p := hK0 p hp hn
    by_cases hv : V0 e σ0 p
    · rw [hag (.inl hv)]; exact hy
    rcases v0_or hs h0 hp hv with hb | hit | herr' | hnm | hr
    · exact absurd (.inr (.inl (pool72 hb))) hn
    · rw [hag (.inr (.inl hit))]; exact hy
    · exact absurd (.inr (.inr (herr ▸ herr'))) hn
    · rw [hag (.inr (.inr hnm))]; exact hy
    · exact absurd (.inl (.inr (.inr hr))) hn

end

end

end X86.Pilot.T0Post
