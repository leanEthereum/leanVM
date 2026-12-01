module

public import X86.Pilot.EndMTGateModel
public import X86.Pilot.ViewHost
public import X86.Pilot.T0Disp
public import X86.Cfg.PoolSegImage

/-!
# A view host whose `dispatch` contract is `dispC`

`dispC D X` names the host it lives in (a family's `Pre` asks for the tasks' `Spec`), so a host with `dispC` at
`dispatch` is a fixed point. `hostOf C`: the program (`NonVacuity.codeHost`) with `C` at `dispatch`'s label and libc's
contracts over `EndMTGateModel.slots` at the allocator's traps (`libcExt`), a view host (`vh`, from the placements).
`Φ C`, `dispC` in `vh C`, is monotone in `C` (a larger precondition and a smaller postcondition give more `Spec`s, so
more families' `Pre` hold: `phi_mono`), so the meet of its prefixed points (`fixC`) is a fixed point (`fixC_eq`,
Knaster and Tarski): `vh (fixC D X)` has `dispC D X` at `dispatch`.
-/

namespace X86.Pilot.EndMTGateHost

open X86 X86.Alloc X86.NonVacuity X86.Pilot.DispatchKit X86.Pilot.T0Disp X86.Pilot.ViewHost
  X86.Pilot.EndMTGateModel X86.Code

@[expose] public section

/-- libc's contracts at their traps, over `slots`. -/
noncomputable def libcExt : Int64 → Option Contract :=
  letI := codeHost
  letI := slots
  fun a =>
    if a = Labels.label "malloc" then some ⟨MallocPre, FsKept (Success MallocPost), true⟩
    else if a = Labels.label "calloc" then some ⟨CallocPre, FsKept (Success CallocPost), true⟩
    else if a = Labels.label "posix_memalign" then some ⟨PosixMemalignPre, FsKept PmSuccess, true⟩
    else if a = Labels.label "realloc" then some ⟨ReallocPre, FsKept (Success ReallocPost), true⟩
    else if a = Labels.label "free" then some ⟨FreePre, FsKept FreePost, false⟩
    else none

section
attribute [local instance] codeHost

/-- `libcExt`'s entries are the allocator's labels, each a contract keeping the `%fs` base. -/
theorem libcExt_some {a : Int64} {c : Contract} (h : libcExt a = some c) :
    (a = Labels.label "malloc" ∨ a = Labels.label "calloc" ∨ a = Labels.label "posix_memalign" ∨
      a = Labels.label "realloc" ∨ a = Labels.label "free") ∧
    ∀ m m', c.post m m' → m'.regs.fsBase = m.regs.fsBase := by
  unfold libcExt at h
  by_cases h1 : a = Labels.label "malloc"
  · rw [ite_eq_left h1] at h; cases h; exact ⟨.inl h1, fun _ _ hq ↦ hq.2⟩
  rw [ite_eq_right h1] at h
  by_cases h2 : a = Labels.label "calloc"
  · rw [ite_eq_left h2] at h; cases h; exact ⟨.inr (.inl h2), fun _ _ hq ↦ hq.2⟩
  rw [ite_eq_right h2] at h
  by_cases h3 : a = Labels.label "posix_memalign"
  · rw [ite_eq_left h3] at h; cases h; exact ⟨.inr (.inr (.inl h3)), fun _ _ hq ↦ hq.2⟩
  rw [ite_eq_right h3] at h
  by_cases h4 : a = Labels.label "realloc"
  · rw [ite_eq_left h4] at h; cases h; exact ⟨.inr (.inr (.inr (.inl h4))), fun _ _ hq ↦ hq.2⟩
  rw [ite_eq_right h4] at h
  by_cases h5 : a = Labels.label "free"
  · rw [ite_eq_left h5] at h; cases h; exact ⟨.inr (.inr (.inr (.inr h5))), fun _ _ hq ↦ hq.2⟩
  rw [ite_eq_right h5] at h
  cases h

/-- The allocator's labels are `binAllocExt`'s. -/
theorem binAllocExt_of {a : Int64} (h : a = Labels.label "malloc" ∨ a = Labels.label "calloc" ∨
    a = Labels.label "posix_memalign" ∨ a = Labels.label "realloc" ∨ a = Labels.label "free") :
    (X86.Conc.binAllocExt a).isSome := by
  obtain ⟨cm, pm, pc, rm, rc, rp, fm, fc, fp, fr⟩ := labels_ne
  unfold X86.Conc.binAllocExt
  rcases h with rfl | rfl | rfl | rfl | rfl
  · rw [ite_eq_left rfl]; rfl
  · rw [ite_eq_right cm, ite_eq_left rfl]; rfl
  · rw [ite_eq_right pm, ite_eq_right pc, ite_eq_left rfl]; rfl
  · rw [ite_eq_right rm, ite_eq_right rc, ite_eq_right rp, ite_eq_left rfl]; rfl
  · rw [ite_eq_right fm, ite_eq_right fc, ite_eq_right fp, ite_eq_right fr, ite_eq_left rfl]; rfl

/-- `libcExt`'s entries are traps: Kraken has no step there. -/
theorem libcExt_trap {a : Int64} {c : Contract} (h : libcExt a = some c) (m : MachineData)
    (P : MachineState → Prop) : ¬ step1 Host.exe ⟨m, a⟩ P := by
  rcases (libcExt_some h).1 with rfl | rfl | rfl | rfl | rfl
  · exact X86.Conc.trap_stuck (Trap.malloc.placed rfl) rfl m P
  · exact X86.Conc.trap_stuck (Trap.calloc.placed rfl) rfl m P
  · exact X86.Conc.trap_stuck (Trap.posix_memalign.placed rfl) rfl m P
  · exact X86.Conc.trap_stuck (Trap.realloc.placed rfl) rfl m P
  · exact X86.Conc.trap_stuck (Trap.free.placed rfl) rfl m P

/-- A trap after `dispatch`'s first instruction is not at `dispatch`'s label. -/
theorem trap_ne_dispatch {l : Label} {b : ByteArray} {o : Nat} (ht : Placed [.label l, .byteArray b] o)
    (ho : F.Stable_parallel_dispatch_b14088d6.offset + 1 < o) : Labels.label l ≠ Labels.label End.dispatchLabel := by
  have hd : Labels.label End.dispatchLabel = Host.addrOf (F.Stable_parallel_dispatch_b14088d6.offset + 0) :=
    (F.Stable_parallel_dispatch_b14088d6.placed rfl).label (j := 0) (by decide +kernel)
  rw [hd, X86.Conc.Rel.trap_label ht]
  exact (X86.Conc.Rel.addr_ne_instr (F.Stable_parallel_dispatch_b14088d6.placed rfl) (q := 1) (ins := _) rfl
    (by omega) ho).symm

/-- `dispatch`'s label is no allocator trap. -/
theorem libcExt_dispatch : libcExt (Labels.label End.dispatchLabel) = none := by
  cases h : libcExt (Labels.label End.dispatchLabel) with
  | none => rfl
  | some c =>
    exfalso
    rcases (libcExt_some h).1 with e | e | e | e | e
    · exact trap_ne_dispatch (Trap.malloc.placed rfl) (by decide) e.symm
    · exact trap_ne_dispatch (Trap.calloc.placed rfl) (by decide) e.symm
    · exact trap_ne_dispatch (Trap.posix_memalign.placed rfl) (by decide) e.symm
    · exact trap_ne_dispatch (Trap.realloc.placed rfl) (by decide) e.symm
    · exact trap_ne_dispatch (Trap.free.placed rfl) (by decide) e.symm

end

/-! ## The hosts -/

/-- `C` at `dispatch`'s label, libc's contracts at the allocator's traps, nothing else. -/
noncomputable def extOf (C : Contract) (a : Int64) : Option Contract :=
  letI := codeHost
  if a = Labels.label End.dispatchLabel then some C else libcExt a

/-- **The program with `C` at `dispatch`.** -/
@[instance_reducible] noncomputable def hostOf (C : Contract) : XHost0 where
  toHost := codeHost
  ext := extOf C

theorem viewDom (C : Contract) : @ViewDom (hostOf C) := by
  letI := codeHost
  intro a c hc
  change extOf C a = some c at hc
  unfold extOf at hc
  by_cases hd : a = Labels.label End.dispatchLabel
  · exact .inl hd
  · rw [ite_eq_right hd] at hc
    exact .inr (libcExt_trap hc)

/-- **The view host** of `hostOf C`. -/
@[instance_reducible] noncomputable def vh (C : Contract) : XHostV := @viewHost (hostOf C) rfl (viewDom C)

/-! ## Monotone in the contract -/

/-- `C` allows more than `B`: a larger precondition, a smaller postcondition, neither asking for a return. -/
structure Le (B C : Contract) : Prop where
  ab : B.aborts = true
  ac : C.aborts = true
  pre : ∀ m, B.pre m → C.pre m
  post : ∀ m m', C.post m m' → B.post m m'

theorem Le.trans {A B C : Contract} (h1 : Le A B) (h2 : Le B C) : Le A C :=
  ⟨h1.ab, h2.ac, fun m h ↦ h2.pre m (h1.pre m h), fun m m' h ↦ h1.post m m' (h2.post m m' h)⟩

theorem Le.antisymm {B C : Contract} (h1 : Le B C) (h2 : Le C B) : B = C := by
  obtain ⟨bp, bq, ba⟩ := B
  obtain ⟨cp, cq, ca⟩ := C
  have e1 : bp = cp := funext fun m ↦ propext ⟨h1.pre m, h2.pre m⟩
  have e2 : bq = cq := funext fun m ↦ funext fun m' ↦ propext ⟨h2.post m m', h1.post m m'⟩
  have e3 : ba = ca := h1.ab.trans h1.ac.symm
  subst e1 e2 e3
  rfl

theorem stepX_mono {B C : Contract} (h : Le B C) {s : MachineState} {P : MachineState → Prop}
    (hs : @stepX (hostOf B) s P) : @stepX (hostOf C) s P := by
  letI := codeHost
  change (match extOf B s.pc with | some c => extCall c s P | none => step1 Host.exe s P) at hs
  change (match extOf C s.pc with | some c => extCall c s P | none => step1 Host.exe s P)
  unfold extOf at hs ⊢
  by_cases hp : s.pc = Labels.label End.dispatchLabel
  · rw [ite_eq_left hp] at hs ⊢
    exact ⟨h.pre _ hs.1, fun ha ↦ absurd (h.ac.symm.trans ha) Bool.noConfusion,
      fun d hd hr ↦ hs.2.2 d (h.post _ _ hd) hr⟩
  · rw [ite_eq_right hp] at hs ⊢
    exact hs

theorem ev_mono {B C : Contract} (h : Le B C) {Q : MachineState → Prop} (s : MachineState)
    (he : Eventually (@stepX (hostOf B)) Q s) : Eventually (@stepX (hostOf C)) Q s := by
  induction he with
  | done s hq => exact .done s hq
  | step s mid hs' _ ih => exact .step s mid (stepX_mono h hs') ih

theorem spec_mono {B C : Contract} (h : Le B C) {a : Int64} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (hs : @Spec (hostOf B) a P Q) : @Spec (hostOf C) a P Q :=
  fun m hm ↦ ev_mono h _ (hs m hm)

/-- `dispC` in `vh C`. -/
noncomputable def phi (D : Nat) (X : Family → MachineData → Prop) (C : Contract) : Contract :=
  @dispC (vh C) D X

theorem pre_mono {B C : Contract} (h : Le B C) {D : Nat} {F : Family} {m : MachineData} (hp : @Pre (vh B) D F m) :
    @Pre (vh C) D F m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hp
  letI := vh C
  exact ⟨h1, h2, h3, h4, h5, h6, fun s e hs he ↦ spec_mono h (h7 s e hs he)⟩

theorem phi_mono {D : Nat} {X : Family → MachineData → Prop} {B C : Contract} (h : Le B C) :
    Le (phi D X B) (phi D X C) :=
  ⟨rfl, rfl, fun _ ⟨F, hP, hX⟩ ↦ ⟨F, pre_mono h hP, hX⟩,
    fun _ _ ⟨hall, hfs⟩ ↦ ⟨fun F hP hX ↦ hall F (pre_mono h hP) hX, hfs⟩⟩

/-! ## The fixed point -/

/-- A prefixed point of `phi`. -/
def Pref (D : Nat) (X : Family → MachineData → Prop) (C : Contract) : Prop := C.aborts = true ∧ Le (phi D X C) C

/-- The meet of the prefixed points. -/
def fixC (D : Nat) (X : Family → MachineData → Prop) : Contract :=
  ⟨fun m ↦ ∀ C, Pref D X C → C.pre m, fun m m' ↦ ∃ C, Pref D X C ∧ C.post m m', true⟩

theorem fixC_le {D : Nat} {X : Family → MachineData → Prop} {C : Contract} (hC : Pref D X C) : Le (fixC D X) C :=
  ⟨rfl, hC.1, fun _ h ↦ h C hC, fun _ _ h ↦ ⟨C, hC, h⟩⟩

theorem fixC_pref (D : Nat) (X : Family → MachineData → Prop) : Pref D X (fixC D X) := by
  refine ⟨rfl, rfl, rfl, fun m hm C hC ↦ ?_, fun m m' ⟨C, hC, hq⟩ ↦ ?_⟩
  · exact (phi_mono (fixC_le hC)).trans hC.2 |>.pre m hm
  · exact (phi_mono (fixC_le hC)).trans hC.2 |>.post m m' hq

/-- **The fixed point**: `vh (fixC D X)` has `dispC D X` at `dispatch`. -/
theorem fixC_eq (D : Nat) (X : Family → MachineData → Prop) : phi D X (fixC D X) = fixC D X :=
  Le.antisymm (fixC_pref D X).2 (fixC_le ⟨rfl, phi_mono (fixC_pref D X).2⟩)

end

end X86.Pilot.EndMTGateHost
