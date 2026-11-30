module

public import X86.Cfg.SpecWWalk
public import X86.Spec.Alloc
public import X86.Spec.CallFrame

/-!
# Confined contracts with external functions

`SpecW` is over Kraken's step, which has no step at an external function's entry (`XHost.ext_trap`), so it cannot
state a function that calls the allocator. `SpecWX R entry P W Q` is `SpecW` over the machine's step (`stepX`): every
step's writes, an external call's included, lie in `W m`, in the oracle's region `R` (the allocator's ghost registry),
or in bytes that were not data memory before the step (an allocation's fresh block). A step of Kraken's confined to
`W` is such a step (`wstepX_of_wstep`), so every `SpecW` contract, walk and loop lifts as it is (`SpecW.toX`,
`walk_thenWX`); an external call is one step of its contract (`SpecWX.of_ext`, `Libc.mallocWX`).

At the return, memory is as at the entry outside `W m`, `R`, and the bytes that were not data memory at the entry
(`SpecWX.frame`): a byte fresh at a later step and outside `W m` and `R` is still as at the entry, not data memory.
This is `Conc.SpecG`'s frame with `R` added to `W`.
-/

namespace X86

@[expose] public section

variable [XHost]

/-- **The machine's step, its writes confined**: each outcome agrees with the state before it outside `W`, the
oracle's region `R`, and the bytes that were not data memory before the step. -/
def wstepX (R W : BitVec 64 → Prop) (s : MachineState) (P : MachineState → Prop) : Prop :=
  stepX s fun s' ↦ SameOutside s.data.dmem s'.data.dmem (fun p ↦ W p ∨ R p ∨ s.data.dmem.get? p = none) ∧ P s'

/-- **A contract with external functions that confines every step's writes**: `SpecW` over `wstepX R (W m)`. -/
def SpecWX (R : BitVec 64 → Prop) (entry : Int64) (P : MachineData → Prop) (W : MachineData → BitVec 64 → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (wstepX R (W m))
    (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ⟨m, entry⟩

theorem stepX_imp {s : MachineState} {P Q : MachineState → Prop} (h : stepX s P) (k : ∀ s, P s → Q s) :
    stepX s Q := by
  unfold stepX at h ⊢
  split at h
  · exact ⟨h.1, h.2.1, fun d hd hsp ↦ k _ (h.2.2 d hd hsp)⟩
  · exact Conc.step1_imp h k

section
variable {R W W' : BitVec 64 → Prop}

theorem wstepX_imp {s : MachineState} {P Q : MachineState → Prop} (h : wstepX R W s P) (k : ∀ s, P s → Q s) :
    wstepX R W s Q :=
  stepX_imp h fun _ h ↦ ⟨h.1, k _ h.2⟩

theorem wstepX_mono (hW : ∀ p, W p → W' p) {s : MachineState} {P : MachineState → Prop} (h : wstepX R W s P) :
    wstepX R W' s P :=
  stepX_imp h fun _ h ↦ ⟨SameOutside.mono h.1 fun p hp ↦ hp.elim (fun h ↦ .inl (hW p h)) .inr, h.2⟩

/-- **A step of Kraken's confined to `W` is a confined machine step.** -/
theorem wstepX_of_wstep {s : MachineState} {P : MachineState → Prop} (h : wstep W s P) : wstepX R W s P :=
  stepX_of_step1 (Conc.step1_imp h fun _ h ↦ ⟨SameOutside.mono h.1 fun _ hp ↦ .inl hp, h.2⟩)

theorem Eventually.toX {post : MachineState → Prop} {s : MachineState} (h : Eventually (wstep W) post s) :
    Eventually (wstepX R W) post s :=
  eventually_imp (fun _ _ ↦ wstepX_of_wstep) h

theorem eventually_wstepX_mono (hW : ∀ p, W p → W' p) {post : MachineState → Prop} {s : MachineState}
    (h : Eventually (wstepX R W) post s) : Eventually (wstepX R W') post s :=
  eventually_imp (fun _ _ ↦ wstepX_mono hW) h

/-- A confined run is a run. -/
theorem eventually_of_wstepX {post : MachineState → Prop} {s : MachineState} (h : Eventually (wstepX R W) post s) :
    Eventually stepX post s :=
  eventually_imp (fun _ _ hs ↦ stepX_imp hs fun _ h ↦ h.2) h

theorem Eventually.bindWX {p q : MachineState → Prop} {s : MachineState} (h : Eventually (wstepX R W) p s)
    (k : ∀ s', p s' → Eventually (wstepX R W) q s') : Eventually (wstepX R W) q s :=
  eventually_trans _ p q s h k

theorem Eventually.monoWX {p q : MachineState → Prop} {s : MachineState} (h : Eventually (wstepX R W) p s)
    (k : ∀ s', p s' → q s') : Eventually (wstepX R W) q s :=
  eventually_weaken _ p q s k h

/-- **A confined run's frame**: it ends equal to its start outside `W`, `R`, and the bytes not data memory at the
start. A byte fresh at a later step, outside `W` and `R`, is as at the start, so was not data memory then. -/
theorem wstepX_sameOutside {post : MachineState → Prop} {s : MachineState} (h : Eventually (wstepX R W) post s) :
    Eventually (wstepX R W) (fun st ↦ post st ∧
      SameOutside s.data.dmem st.data.dmem (fun p ↦ W p ∨ R p ∨ s.data.dmem.get? p = none)) s := by
  induction h with
  | done s hp => exact .done s ⟨hp, fun _ _ ↦ rfl⟩
  | step s mid hstep _ ih =>
    refine .step s (fun s' ↦ SameOutside s.data.dmem s'.data.dmem (fun p ↦ W p ∨ R p ∨ s.data.dmem.get? p = none) ∧
      mid s') (stepX_imp hstep fun _ h ↦ ⟨h.1, h.1, h.2⟩) ?_
    rintro s' ⟨hw, hm⟩
    refine eventually_trans _ _ _ _ (ih s' hm) fun st ⟨hp, hs⟩ ↦ .done st ⟨hp, fun p hp' ↦ ?_⟩
    have h1 : s'.data.dmem.get? p = s.data.dmem.get? p := hw p hp'
    have h2 : ¬(W p ∨ R p ∨ s'.data.dmem.get? p = none) := fun h ↦
      hp' (h.elim .inl fun h ↦ h.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (h1 ▸ h)))
    rw [hs p h2, h1]

/-- The machine's step, its writes in `W`, `R`, or bytes not data memory in `d0` (a run's start): `Conc.SpecG`'s
step frame. -/
def wstepE (R W : BitVec 64 → Prop) (d0 : DataMem) (s : MachineState) (P : MachineState → Prop) : Prop :=
  stepX s fun s' ↦ SameOutside s.data.dmem s'.data.dmem (fun p ↦ W p ∨ R p ∨ d0.get? p = none) ∧ P s'

/-- **Each confined step is confined relative to the run's start**: a byte not data memory before a step, outside
`W` and `R`, was not data memory at the start. -/
theorem wstepX_entry {post : MachineState → Prop} {d0 : DataMem} {s : MachineState}
    (h : Eventually (wstepX R W) post s)
    (hI : SameOutside d0 s.data.dmem (fun p ↦ W p ∨ R p ∨ d0.get? p = none)) :
    Eventually (wstepE R W d0) post s := by
  induction h with
  | done s hp => exact .done s hp
  | step s mid hstep _ ih =>
    refine .step s (fun s' ↦ mid s' ∧ SameOutside d0 s'.data.dmem (fun p ↦ W p ∨ R p ∨ d0.get? p = none))
      (stepX_imp hstep fun s' ⟨hw, hm⟩ ↦ ?_) fun s' ⟨hm, hI'⟩ ↦ ih s' hm hI'
    have hw' : SameOutside s.data.dmem s'.data.dmem (fun p ↦ W p ∨ R p ∨ d0.get? p = none) := fun p hp ↦ by
      refine hw p fun h ↦ hp (h.elim .inl fun h ↦ h.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr ?_))
      rw [← hI p hp]
      exact h
    exact ⟨hw', hm, fun p hp ↦ (hw' p hp).trans (hI p hp)⟩

end

section
variable {R : BitVec 64 → Prop} {entry : Int64} {P : MachineData → Prop} {W : MachineData → BitVec 64 → Prop}
  {Q : MachineData → MachineData → Prop}

/-- **A confined contract over Kraken's step is one over the machine's.** -/
theorem SpecW.toX (h : SpecW entry P W Q) : SpecWX R entry P W Q := fun m hm ↦ Eventually.toX (h m hm)

/-- **A confined contract is a contract.** -/
theorem SpecWX.spec (h : SpecWX R entry P W Q) : Spec entry P Q := fun m hm ↦ eventually_of_wstepX (h m hm)

/-- **A confined contract's frame**: at the return, memory as at the entry outside `W m`, `R`, and the bytes that
were not data memory at the entry. -/
theorem SpecWX.frame (h : SpecWX R entry P W Q) :
    SpecWX R entry P W fun m m' ↦ Q m m' ∧ SameOutside m.dmem m'.dmem (fun p ↦ W m p ∨ R p ∨ m.dmem.get? p = none) :=
  fun m hm ↦ eventually_weaken _ _ _ _ (fun _ ⟨⟨h1, h2, h3⟩, hs⟩ ↦ ⟨h1, h2, h3, hs⟩) (wstepX_sameOutside (h m hm))

/-- **A confined contract's steps, each confined relative to the entry** (`Conc.SpecG`'s step frame). -/
theorem SpecWX.stepsE (h : SpecWX R entry P W Q) (m : MachineData) (hm : P m) :
    Eventually (wstepE R (W m) m.dmem)
      (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ⟨m, entry⟩ :=
  wstepX_entry (h m hm) fun _ _ ↦ rfl

theorem SpecWX.mono (h : SpecWX R entry P W Q) {P' : MachineData → Prop} {W' : MachineData → BitVec 64 → Prop}
    {Q' : MachineData → MachineData → Prop} (hP : ∀ m, P' m → P m) (hW : ∀ m p, W m p → W' m p)
    (hQ : ∀ m m', P' m → Q m m' → Q' m m') : SpecWX R entry P' W' Q' :=
  fun m hm ↦ eventually_weaken _ _ _ _ (fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, hQ m _ hm h3⟩)
    (eventually_wstepX_mono (hW m) (h m (hP m hm)))

/-- A call site of a confined contract. -/
theorem SpecWX.apply (h : SpecWX R entry P W Q) {s : MachineState} (hpc : s.pc = entry) (hP : P s.data) :
    Eventually (wstepX R (W s.data))
      (fun st ↦ st.pc = retOf s.data ∧ rspOf st.data = rspOf s.data + 8#64 ∧ Q s.data st.data) s := by
  obtain ⟨m, pc⟩ := s
  subst hpc
  exact h m hP

/-- A placed callee's confined contract at its entry label. -/
theorem SpecWX.at_entry {F : List Directive} {k : Nat} {l : Label} (hp : Placed F k) (he : F[0]? = some (.label l))
    (h : SpecWX R (Host.addrOf k) P W Q) : SpecWX R (Labels.label l) P W Q := by
  rw [hp.label he, Nat.add_zero]
  exact h

/-- **An external function's confined contract**: its one step, the contract's returns agreeing with the call's state
outside `W`, `R` and the bytes not data memory at the call. -/
theorem SpecWX.of_ext {a : Int64} {c : Contract} (hc : XHost.ext a = some c)
    (hr : c.aborts = false → ∀ m, c.pre m → ∃ d, c.post m d ∧ rspOf d = rspOf m + 8#64)
    (hq : ∀ m d, c.pre m → c.post m d → Q m d)
    (hf : ∀ m d, c.pre m → c.post m d → SameOutside m.dmem d.dmem (fun p ↦ W m p ∨ R p ∨ m.dmem.get? p = none)) :
    SpecWX R a c.pre W Q := by
  intro m hm
  refine .step _ (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ?_
    fun st h ↦ .done st h
  unfold wstepX stepX
  dsimp only
  rw [hc]
  exact ⟨hm, fun hb ↦ hr hb m hm, fun d hd hsp ↦ ⟨hf m d hm hd, rfl, hsp, hq m d hm hd⟩⟩

end

/-- **A call leaf of a confined contract**: its steps write in its window, which the caller's `W` holds, then `cont`
from the directive after the call. -/
theorem call_leafWX {R : BitVec 64 → Prop} {env : Sym.Env} {k : Nat} {l : Label} {i : Nat} {st : MachineState}
    {P : MachineData → Prop} {Wc : MachineData → BitVec 64 → Prop} {Q : MachineData → MachineData → Prop}
    {W : BitVec 64 → Prop} {G : MachineState → Prop} (hpc : Sym.Stop.Ok env k st (.call l i))
    (hspec : SpecWX R (Labels.label l) P Wc Q) (hP : P st.data) (hW : ∀ p, Wc st.data p → W p)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = rspOf st.data + 8#64 → Q st.data st'.data →
      Eventually (wstepX R W) G st') :
    Eventually (wstepX R W) G st :=
  eventually_trans _ _ _ _ (eventually_wstepX_mono hW (hspec.apply hpc.1 hP))
    fun st' h ↦ cont st' (h.1.trans hpc.2) h.2.1 h.2.2

/-- **A call step of a confined callee** (`CallFrame.step`): its window inside the caller's `W`. -/
theorem CallFrame.stepWX {R : BitVec 64 → Prop} {k i : Nat} {l : Label} {env : Sym.Env} {st : MachineState}
    {P : MachineData → Prop} {Wc : MachineData → BitVec 64 → Prop} {Q : MachineData → MachineData → Prop}
    {W : BitVec 64 → Prop} {G : MachineState → Prop} {m0 : MachineData} {B : BitVec 64}
    {ws : List (Nat × BitVec 64)} (hcf : CallFrame m0 B ws st.data) (hpc : Sym.Stop.Ok env k st (.call l i))
    (hspec : SpecWX R (Labels.label l) P Wc Q) (hP : P st.data) (hW : ∀ p, Wc st.data p → W p)
    {X : BitVec 64 → Prop} (hQ : ∀ d', Q st.data d' → SameOutside st.data.dmem d'.dmem X ∧ Saved st.data d')
    (hX : ∀ p ∈ ws, ∀ j < 8, ¬X (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j))
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = rspOf st.data + 8#64 → Q st.data st'.data →
      CallFrame m0 B ws st'.data → (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      Eventually (wstepX R W) G st') : Eventually (wstepX R W) G st :=
  call_leafWX hpc hspec hP hW fun st' hpc' hsp hq => by
    obtain ⟨hf, hsv⟩ := hQ _ hq
    exact cont st' hpc' hsp hq (hcf.call hsv hf hX) hsv.1

namespace Sym

variable {env : Env} {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat}
  {R W : BitVec 64 → Prop}

/-- **A walk run from a machine state, its steps confined** (`walk_thenW`), going on with machine steps. -/
theorem walk_thenWX (hp : Placed code k) {i : Nat} {S : SState} {lv : List Leaf} (hw : run code jt cuts i S = some lv)
    (hwf : env.WF) (hret : AllOf (fun lf => lf.stop.RetOk env k) lv)
    (hcov : AllOf (fun lf => ∀ a, Written env lf.S a → W a) lv) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) {G : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds env k st' → Eventually (wstepX R W) G st') lv) :
    Eventually (wstepX R W) G st := by
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  exact Eventually.bindWX (Eventually.toX (walk_okW hp hwf _ [] i _ S lv hw rfl
    (fun _ h => mem_of_allOf hret h) (fun _ h => mem_of_allOf hcov h) trivial d hm))
    fun st ⟨lf, hlf, h⟩ => mem_of_allOf cont hlf st h

/-- `walk_casesW` going on with machine steps. -/
theorem walk_casesWX (hp : Placed code k) {i : Nat} {S : SState} {lv : List Leaf}
    (hw : run code jt cuts i S = some lv) (hwf : env.WF) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k)
    (hcov : CovL env W lv) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data)
    {G : MachineState → Prop} (cont : ∀ lf ∈ lv, ∀ st', lf.Holds env k st' → Eventually (wstepX R W) G st') :
    Eventually (wstepX R W) G st := by
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  exact Eventually.bindWX (Eventually.toX (walk_okW hp hwf _ [] i _ S lv hw rfl hret hcov trivial d hm))
    fun st ⟨lf, hlf, h⟩ => cont lf hlf st h

end Sym

/-! ## libc's allocator -/

namespace Alloc

variable [AllocModel]

/-- The oracle's region: the allocator's ghost registry. -/
def Reg : BitVec 64 → Prop := InRange AllocModel.base AllocModel.size

/-- What an allocator call writes besides its block, the registry and fresh bytes: its stack below RSP. -/
def Win (m : MachineData) : BitVec 64 → Prop := InRange (win m) AllocModel.stack

omit [XHost] in
theorem fresh_none {d d' : DataMem} {p : BitVec 64} {n : Nat} (hf : Fresh d d' p n) {q : BitVec 64}
    (hq : InRange p n q) : d.get? q = none := by
  have h := hf.2.1 _ hq
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at h

/-- **`malloc`, confined**: its stack, the registry, and the fresh block. -/
theorem Libc.mallocWX (h : Libc) : SpecWX Reg (Labels.label "malloc") MallocPre Win (Success MallocPost) :=
  SpecWX.of_ext h.mallocC nofun (fun _ _ _ hq => hq) fun m d _ hq p hp => by
    obtain ⟨hf, -, -, hfr⟩ := hq.1.2.1 hq.2
    exact hfr p fun h => h.elim (fun h => hp (.inr (.inr (fresh_none hf h)))) fun h => h.elim
      (fun h => hp (.inr (.inl h))) fun h => hp (.inl h)

/-- **`calloc`, confined**: its stack, the registry, and the fresh block. -/
theorem Libc.callocWX (h : Libc) : SpecWX Reg (Labels.label "calloc") CallocPre Win (Success CallocPost) :=
  SpecWX.of_ext h.callocC nofun (fun _ _ _ hq => hq) fun m d _ hq p hp => by
    obtain ⟨-, hf, -, -, -, hfr⟩ := hq.1.2.1 hq.2
    exact hfr p fun h => h.elim (fun h => hp (.inr (.inr (fresh_none hf h)))) fun h => h.elim
      (fun h => hp (.inr (.inl h))) fun h => hp (.inl h)

end Alloc

end

end X86
