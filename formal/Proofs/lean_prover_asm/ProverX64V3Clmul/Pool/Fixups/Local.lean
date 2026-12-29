module

public import ProverAsm.Runtime.ClaimDrains
public import ProverX64V3Clmul.Pool.Fixups.Trampoline
public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Heavy

/-!
# The fixups' dispatch from the pool's one contract (x86-64)

- `fixups_run`: the trampoline is a confined walk (`ClaimRunIn`): each step of its code reads only `F.Reads`, the words of the segments
  of the claim's tasks and its stack, and writes only those words and its stack; it returns with the claim's tasks run, or it panics;
- `fixups_dispatch`: the dispatch of the fixups' job under `ClaimDrains`, from that walk.
-/

namespace ProverX64V3Clmul.Pool.Fixups

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Execute.ExecuteRunClosure02 (code)
open ProverAsm.Runtime

public section

/-- **The fixups' invariant needs only what the trampoline reads, and the job's bytes mapped.** -/
theorem fixupsInv_of_mapped [Kraken.Labels] {fx : Nat → List (BitVec 64 × Nat)} {F : FixupsLayout} {d d' : DataMem}
    (h : FixupsInv fx F d) (hag : ∀ p, F.Reads p → d'.get? p = d.get? p) (hm : ∀ p, F.J fx p → (d'.get? p).isSome) :
    FixupsInv fx F d' := by
  have hw : ∀ {a v}, (a = F.data ∨ a = F.e + 8#64 ∨ a = F.v ∨ a = F.v + 8#64 ∨ a = F.v + 16#64) → WordAt d a 8 v → WordAt d' a 8 v :=
    fun ha hw ↦ hw.of_agree fun i hi ↦ hag _ (.inl ⟨_, ha, inRange_add_ofNat _ hi (by decide)⟩)
  exact ⟨⟨hw (.inl rfl) h.env.data, hw (.inr (.inl rfl)) h.env.view, hw (.inr (.inr (.inl rfl))) h.env.base,
      hw (.inr (.inr (.inr (.inl rfl)))) h.env.width, hw (.inr (.inr (.inr (.inr rfl)))) h.env.len⟩,
    fun k hk ↦ by
      obtain ⟨s, fp, ctrl, t, cp, nch, addr, hs, hr⟩ := h.segs k hk
      exact ⟨s, fp, ctrl, t, cp, nch, addr, hs.of_agree fun p hp ↦ hag p (.inr (.inr (.inl (hr p hp)))), hr⟩,
    fun k hk x hx i hi ↦ hm _ (.inr ⟨k, hk, x, hx, inRange_add_ofNat _ hi (by decide)⟩), h.apart,
    fun i hi ↦ hm _ (.inl (.inr (.inl (inRange_add_ofNat _ hi (by have := h.outLow; omega))))), h.outLow,
    fun i hi ↦ by
      obtain ⟨v, hv, he⟩ := h.jt i hi
      refine ⟨v, hv.of_agree fun j hj ↦ hag _ (.inr (.inr (.inr ?_))), he⟩
      rw [add_ofNat_ofNat _ rfl]
      exact inRange_add_ofNat _ (by omega) (by decide), h.jtNw, h.low⟩

variable [Host] {k : Nat}

/-- **The fixups' trampoline is a confined walk**: placed at `k`, with a stack of `S ≥ 208` bytes. It may panic: `stop` holds at each
stop entry. -/
theorem fixups_run (hp : NativeRustcX64.Placed code k) (rt : ProverAsm.Runtime.Runtime) {S T : Nat} (hS : 208 ≤ S) (F : FixupsLayout) (vt : BitVec 64)
    (fx : Nat → List (BitVec 64 × Nat)) (cell : BitVec 64) {stop : MachineState → Prop} (hstop : ∀ st, AtStop st → stop st) :
    ClaimRunIn rt S T (finishFixupsJob F.data vt F.w F.L) cell (FixupsInv fx F) (F.J fx)
      (regionsEff (fixupsTask fx F.w F.L) (nTasks F)) (fixupsW fx F.w F.L) (fun _ ↦ F.Reads) stop := by
  intro c ⟨hc, hcn, _⟩ m ⟨hrdi, hrsi, hrdx, hst, _, hJ, _, hinv, _, hdf⟩ _
  refine Eventually.of_imp (fun _ _ h ↦ Or.inl (step1Acc_iff.mp h)) ?_
  refine (trampoline_run hp hS hc hcn hrdi hrsi hrdx hst hJ hinv ⟨fun i hi ↦ ?_, fun _ h ↦ .inl h, fun t h1 h2 e h3 h4 p hq ↦ ?_⟩).monoR
    fun st h ↦ h.elim (fun h ↦ .inr (hstop _ h)) fun ⟨h1, h2, h3, h4, h5⟩ ↦ .inl ⟨h1, h2, h3, h4, h5.trans hdf⟩
  · have h := frame_scratchRet hst hS (show 216 ≤ 208 + 8 by decide) i hi
    exact ⟨.inr (.inr h), .inr h⟩
  · have ht : t < nTasks F := Nat.lt_of_lt_of_le h2 hcn
    have hw : fixupsW fx F.w F.L c p :=
      ⟨t, h1, h2, ht, e, h3, h4, Nat.lt_of_lt_of_le h4 (chunk_bounds ht).2, hq⟩
    exact ⟨.inr (.inl hw), .inl hw⟩

/-- **The fixups' dispatch from the pool's one contract**, from the opening of the dispatch to the end of the site's wait: a claim panicked
(`stop`), or the site is at `out`, the wait over, and memory is as `DrainEnd` says. -/
theorem fixups_dispatch (hp : NativeRustcX64.Placed code k) {rt : ProverAsm.Runtime.Runtime} {S T off : Nat} {cell wp : BitVec 64}
    (hd : ClaimDrains rt S cell off) (hS : 208 ≤ S) {σ : RtState} {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat}
    {vt : BitVec 64} {F : FixupsLayout} {fx : Nat → List (BitVec 64 × Nat)} {o : MachineState} {m : MachineData}
    {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop} (hstop : ∀ st, AtStop st → stop st)
    (hA : DispatchAt rt S T tbs off (finishFixupsJob F.data vt F.w F.L) cell σ lines wp o m slot priv out J₀ I stop)
    (hinv : FixupsInv fx F m.dmem) (hf : FixupsApart fx F.L cell) (hcell : ∀ i < 8, ¬ F.Reads (cell + BitVec.ofNat 64 i))
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off (finishFixupsJob F.data vt F.w F.L) cell σ lines 0 m slot priv stop stk mem) (F.J fx)
      (fun _ ↦ F.Reads) (fixupsW fx F.w F.L)) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T (finishFixupsJob F.data vt F.w F.L) 0 (regionsEff (fixupsTask fx F.w F.L) (nTasks F)) (LateFree σ wp T tbs) rt σ
        tbs off lines m { m with dmem := st.data.dmem } σ' lines') ∧ Woken T wp σ.thr m.dmem st.data.dmem) o := by
  have ht := (segs_taskRegions hf).ranges (chunks_disjoint F.w F.L) (nTasks F)
  refine (fixups_run hp rt hS F vt fx cell hstop).drained hd hA (regions_confinedR ht fun _ ↦ hcell)
    (fun c c' _ _ hra q hw ↦ regions_apartR (R := fun _ ↦ F.Reads) ht (fun _ t _ p hr hR ↦ ?_) hra q hw) hJ
    fun c d _ hag hm ↦ fixupsInv_of_mapped hinv (fun q hq ↦ hag q (.inl hq)) hm
  obtain ⟨e, -, -, he, hr⟩ := hr
  exact hinv.apart p hR e he hr

#guard_axioms fixups_run
#guard_axioms fixups_dispatch

end

end ProverX64V3Clmul.Pool.Fixups
