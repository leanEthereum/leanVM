module

public import X86.Sym.Walk
public import X86.Cfg.ConcFrame
public import X86.Spec.Frame

/-!
# Contracts that confine every step's writes

`Spec` constrains only the final state. `SpecW entry P W Q` is `Spec` with every step of the run, the callees' steps
included, writing only in `W m`, `m` the entry state: each step's outcome agrees with the state before it outside
`W m` (`wstep`). A pool task needs it, since a temporary write to the inputs other tasks read at the same time is
observable. It gives `Spec` (`SpecW.spec`), the frame at the return for free (`SpecW.frame`), and the concurrency
layer's `Conc.SpecG` with no external function (`SpecW.specG`).

Its proofs are `Spec`'s with the step relation `wstep W`: walks by `walk_thenW` (`SpecWWalk`), whose steps a leaf's
`writesWithin` bounds; calls by `call_leafW`, the callee's window inside the caller's; loops by `Sym.loop` and
sequencing by `eventually_trans`, both generic in the step relation.
-/

namespace X86

@[expose] public section

/-- Weakening the step relation of a run. -/
theorem eventually_imp {σ : Type} {tr tr' : σ → (σ → Prop) → Prop} (htr : ∀ s P, tr s P → tr' s P)
    {post : σ → Prop} {s : σ} (h : Eventually tr post s) : Eventually tr' post s := by
  induction h with
  | done s hp => exact .done s hp
  | step s mid hs _ ih => exact .step s mid (htr _ _ hs) ih

/-- The single-thread oracle with no external function. -/
def Conc.Oracle1.none : Conc.Oracle1 := ⟨fun _ ↦ False, fun _ _ _ ↦ False⟩

variable [XHost]

/-- Kraken's step, its writes in `W`: every outcome agrees with the state before it outside `W`. -/
def wstep (W : BitVec 64 → Prop) (s : MachineState) (P : MachineState → Prop) : Prop :=
  step1 Host.exe s fun s' ↦ SameOutside s.data.dmem s'.data.dmem W ∧ P s'

/-- **A contract that confines every step's writes**: as `Spec`, every step of the run writing only in `W m`. -/
def SpecW (entry : Int64) (P : MachineData → Prop) (W : MachineData → BitVec 64 → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (wstep (W m))
    (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ⟨m, entry⟩

theorem wstep_imp {W : BitVec 64 → Prop} {s : MachineState} {P Q : MachineState → Prop} (h : wstep W s P)
    (k : ∀ s, P s → Q s) : wstep W s Q :=
  Conc.step1_imp h fun _ h ↦ ⟨h.1, k _ h.2⟩

/-- A step confined to `W` is confined to any set holding `W`. -/
theorem wstep_mono {W W' : BitVec 64 → Prop} (hW : ∀ p, W p → W' p) {s : MachineState} {P : MachineState → Prop}
    (h : wstep W s P) : wstep W' s P :=
  Conc.step1_imp h fun _ h ↦ ⟨SameOutside.mono h.1 hW, h.2⟩

theorem eventually_wstep_mono {W W' : BitVec 64 → Prop} (hW : ∀ p, W p → W' p) {post : MachineState → Prop}
    {s : MachineState} (h : Eventually (wstep W) post s) : Eventually (wstep W') post s :=
  eventually_imp (fun _ _ ↦ wstep_mono hW) h

/-- A confined run is a run. -/
theorem eventually_of_wstep {W : BitVec 64 → Prop} {post : MachineState → Prop} {s : MachineState}
    (h : Eventually (wstep W) post s) : Eventually (step1 Host.exe) post s :=
  eventually_imp (fun _ _ hs ↦ Conc.step1_imp hs fun _ h ↦ h.2) h

/-- A confined run ends equal to its start outside `W`. -/
theorem wstep_sameOutside {W : BitVec 64 → Prop} {post : MachineState → Prop} {s : MachineState}
    (h : Eventually (wstep W) post s) :
    Eventually (wstep W) (fun st ↦ post st ∧ SameOutside s.data.dmem st.data.dmem W) s := by
  induction h with
  | done s hp => exact .done s ⟨hp, fun _ _ ↦ rfl⟩
  | step s mid hstep _ ih =>
    refine .step s (fun s' ↦ SameOutside s.data.dmem s'.data.dmem W ∧ mid s') (Conc.step1_imp hstep
      fun _ h ↦ ⟨h.1, h.1, h.2⟩) ?_
    rintro s' ⟨hw, hm⟩
    refine eventually_trans _ _ _ _ (ih s' hm) fun st ⟨hp, hs⟩ ↦ .done st ⟨hp, fun p hp' ↦ ?_⟩
    rw [hs p hp', hw p hp']

/-- Sequencing confined runs. -/
theorem Eventually.bindW {W : BitVec 64 → Prop} {p q : MachineState → Prop} {s : MachineState}
    (h : Eventually (wstep W) p s) (k : ∀ s', p s' → Eventually (wstep W) q s') : Eventually (wstep W) q s :=
  eventually_trans _ p q s h k

/-- Weakening a confined run's goal. -/
theorem Eventually.monoW {W : BitVec 64 → Prop} {p q : MachineState → Prop} {s : MachineState}
    (h : Eventually (wstep W) p s) (k : ∀ s', p s' → q s') : Eventually (wstep W) q s :=
  eventually_weaken _ p q s k h

section
variable {entry : Int64} {P : MachineData → Prop} {W : MachineData → BitVec 64 → Prop}
  {Q : MachineData → MachineData → Prop}

/-- **A confined contract is a contract**: a confined run takes Kraken's steps, which are the machine's
(`Eventually.lift`). -/
theorem SpecW.spec (h : SpecW entry P W Q) : Spec entry P Q := fun m hm ↦
  Eventually.lift (eventually_of_wstep (h m hm))

/-- **A confined contract's frame**: at the return, memory as at the entry outside `W m`. -/
theorem SpecW.frame (h : SpecW entry P W Q) :
    SpecW entry P W fun m m' ↦ Q m m' ∧ SameOutside m.dmem m'.dmem (W m) :=
  fun m hm ↦ eventually_weaken _ _ _ _ (fun _ ⟨⟨h1, h2, h3⟩, hs⟩ ↦ ⟨h1, h2, h3, hs⟩) (wstep_sameOutside (h m hm))

theorem SpecW.mono (h : SpecW entry P W Q) {P' : MachineData → Prop} {W' : MachineData → BitVec 64 → Prop}
    {Q' : MachineData → MachineData → Prop} (hP : ∀ m, P' m → P m) (hW : ∀ m p, W m p → W' m p)
    (hQ : ∀ m m', P' m → Q m m' → Q' m m') : SpecW entry P' W' Q' :=
  fun m hm ↦ eventually_weaken _ _ _ _ (fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, hQ m _ hm h3⟩)
    (eventually_wstep_mono (hW m) (h m (hP m hm)))

/-- A call site of a confined contract. -/
theorem SpecW.apply (h : SpecW entry P W Q) {s : MachineState} (hpc : s.pc = entry) (hP : P s.data) :
    Eventually (wstep (W s.data))
      (fun st ↦ st.pc = retOf s.data ∧ rspOf st.data = rspOf s.data + 8#64 ∧ Q s.data st.data) s := by
  obtain ⟨m, pc⟩ := s
  subst hpc
  exact h m hP

/-- A placed callee's confined contract at its entry label. -/
theorem SpecW.at_entry {F : List Directive} {k : Nat} {l : Label} (hp : Placed F k) (he : F[0]? = some (.label l))
    (h : SpecW (Host.addrOf k) P W Q) : SpecW (Labels.label l) P W Q := by
  rw [hp.label he, Nat.add_zero]
  exact h

/-- **The concurrency layer's contract** (`Conc.SpecG`), for the oracle with no external function. -/
theorem SpecW.specG (h : SpecW entry P W Q) : Conc.SpecG Conc.Oracle1.none entry P W Q :=
  fun m hm ↦ eventually_imp (fun _ _ hs ↦ ⟨fun he ↦ False.elim he, fun _ ↦ Conc.step1_imp hs fun _ h ↦
    ⟨SameOutside.mono h.1 fun _ hp ↦ .inl hp, h.2⟩⟩) (h m hm)

end

/-- **A call leaf of a confined contract**: its steps write in its window, which the caller's `W` holds, then `cont`
from the directive after the call. -/
theorem call_leafW {env : Sym.Env} {k : Nat} {l : Label} {i : Nat} {st : MachineState} {P : MachineData → Prop}
    {Wc : MachineData → BitVec 64 → Prop} {Q : MachineData → MachineData → Prop} {W : BitVec 64 → Prop}
    {R : MachineState → Prop} (hpc : Sym.Stop.Ok env k st (.call l i)) (hspec : SpecW (Labels.label l) P Wc Q)
    (hP : P st.data) (hW : ∀ p, Wc st.data p → W p)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = rspOf st.data + 8#64 → Q st.data st'.data →
      Eventually (wstep W) R st') :
    Eventually (wstep W) R st :=
  eventually_trans _ _ _ _ (eventually_wstep_mono hW (hspec.apply hpc.1 hP))
    fun st' h ↦ cont st' (h.1.trans hpc.2) h.2.1 h.2.2

end

end X86
