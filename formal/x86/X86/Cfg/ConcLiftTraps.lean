module

public import X86.Cfg.ConcLift
public import X86.Cfg.ConcVacuity
public import X86.Cfg.PoolOracle

/-!
# The lifting theorem's oracle facts for the binary: external entries are traps, the pool's model normalized

* `ExtTraps`: an oracle whose every external entry is the label of a trap placed in the program (a label then
  nonempty data) meets it (`extTraps_of_traps`, from `trap_stuck`); oracles over such names join
  (`ExtTraps.join`). In the program `fv_entry` links (`X86.Code.prog`), the allocator's five functions are traps
  (`X86.Code.trap0` .. `trap5` but `dispatch`'s), so the allocator oracle over their labels meets it
  (`extTraps_binAlloc`). The pool's functions (`syscall`, `pthread_*`) are no traps of this program: its pool,
  `dispatch`, is itself a trap here, so `ExtTraps` for `poolOracle` is a fact about the program the pool's code is
  linked into, given by `extTraps_of_traps` once it is ingested. With `dispatch` a trap, no pool obligation holds at
  a `dispatch` entry of this program (`poolCode2_dead`, `X86.Pilot.MTPoolTrap`).
* `InvNorm`: a model whose invariant and bytes read threads only up to the memory field they carry
  (`PoolModel.ofNorm`) meets it (`invNorm_ofNorm`), and every model has a normal form (`PoolModel.norm`, the
  invariant closed under that equivalence) meeting it (`invNorm_norm`), equal to the model when it meets it already
  (`norm_inv_iff`, `norm_uses_iff`).
-/

namespace X86.Conc

open Std

@[expose] public section

section
variable [Host]

/-- **An oracle whose entries are placed traps has no Kraken step there.** -/
theorem extTraps_of_traps {O : Oracle}
    (h : ∀ a, O.isExt a → ∃ (l : Label) (bs : ByteArray) (k : Nat),
      Placed [.label l, .byteArray bs] k ∧ bs.isEmpty = false ∧ a = Labels.label l) : ExtTraps O := by
  rintro ⟨d, pc⟩ P hx
  obtain ⟨l, bs, k, hp, hbs, rfl⟩ := h pc hx
  exact trap_stuck hp hbs d P

theorem ExtTraps.join {O1 O2 : Oracle} (h1 : ExtTraps O1) (h2 : ExtTraps O2) : ExtTraps (O1.join O2) :=
  fun s P hx ↦ hx.elim (h1 s P) (h2 s P)

/-- **The binary's allocator functions** by label. -/
def binAllocExt (a : Int64) : Option AllocFn :=
  if a = Labels.label "malloc" then some .malloc
  else if a = Labels.label "calloc" then some .calloc
  else if a = Labels.label "posix_memalign" then some .posixMemalign
  else if a = Labels.label "realloc" then some .realloc
  else if a = Labels.label "free" then some .free
  else none

theorem binAllocExt_isSome {a : Int64} (h : (binAllocExt a).isSome) :
    a = Labels.label "malloc" ∨ a = Labels.label "calloc" ∨ a = Labels.label "posix_memalign" ∨
      a = Labels.label "realloc" ∨ a = Labels.label "free" := by
  unfold binAllocExt at h
  by_cases h1 : a = Labels.label "malloc"
  · exact .inl h1
  by_cases h2 : a = Labels.label "calloc"
  · exact .inr (.inl h2)
  by_cases h3 : a = Labels.label "posix_memalign"
  · exact .inr (.inr (.inl h3))
  by_cases h4 : a = Labels.label "realloc"
  · exact .inr (.inr (.inr (.inl h4)))
  by_cases h5 : a = Labels.label "free"
  · exact .inr (.inr (.inr (.inr h5)))
  simp [h1, h2, h3, h4, h5] at h

/-- **The allocator's entries are traps of the binary's program.** -/
theorem extTraps_binAlloc (hprog : Host.prog = X86.Code.prog) (stack : Nat) :
    ExtTraps (allocOracle stack binAllocExt) := by
  refine extTraps_of_traps fun a ha ↦ ?_
  have u : ByteArray.isEmpty (ByteArray.mk #[(15 : UInt8), (11 : UInt8)]) = false := rfl
  rcases binAllocExt_isSome ha with rfl | rfl | rfl | rfl | rfl
  · exact ⟨"malloc", _, _, malloc_placed hprog, u, rfl⟩
  · exact ⟨"calloc", ByteArray.mk #[15, 11], _, Placed.of_labelsAt (by rw [hprog]; exact X86.Code.labels_ok)
      (by rw [hprog]; exact X86.Code.p313_in), u, rfl⟩
  · exact ⟨"posix_memalign", ByteArray.mk #[15, 11], _, Placed.of_labelsAt (by rw [hprog]; exact X86.Code.labels_ok)
      (by rw [hprog]; exact X86.Code.p309_in), u, rfl⟩
  · exact ⟨"realloc", ByteArray.mk #[15, 11], _, Placed.of_labelsAt (by rw [hprog]; exact X86.Code.labels_ok)
      (by rw [hprog]; exact X86.Code.p311_in), u, rfl⟩
  · exact ⟨"free", ByteArray.mk #[15, 11], _, Placed.of_labelsAt (by rw [hprog]; exact X86.Code.labels_ok)
      (by rw [hprog]; exact X86.Code.p308_in), u, rfl⟩

end

/-! ## The pool's model up to the threads' memory field -/

/-- Two machines equal up to the memory field threads carry. -/
def NormEq (σ σ' : CState) : Prop :=
  σ'.mem = σ.mem ∧ σ'.live = σ.live ∧ ∀ j, normT (σ'.threads j) = normT (σ.threads j)

theorem NormEq.symm {σ σ' : CState} (h : NormEq σ σ') : NormEq σ' σ :=
  ⟨h.1.symm, h.2.1.symm, fun j ↦ (h.2.2 j).symm⟩

theorem NormEq.trans {σ σ' σ'' : CState} (h : NormEq σ σ') (h' : NormEq σ' σ'') : NormEq σ σ'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, fun j ↦ (h'.2.2 j).trans (h.2.2 j)⟩

/-- **A model read through normalized threads**: `I` and `U` see the memory, the live blocks and the threads with
their memory field cleared. -/
def PoolModel.ofNorm (I : DataMem → (BitVec 64 → Option Nat) → (Nat → Option Thread) → Prop)
    (U : DataMem → (BitVec 64 → Option Nat) → (Nat → Option Thread) → BitVec 64 → Prop) : PoolModel :=
  ⟨fun σ ↦ I σ.mem σ.live fun j ↦ normT (σ.threads j), fun σ ↦ U σ.mem σ.live fun j ↦ normT (σ.threads j)⟩

theorem invNorm_ofNorm (I : DataMem → (BitVec 64 → Option Nat) → (Nat → Option Thread) → Prop)
    (U : DataMem → (BitVec 64 → Option Nat) → (Nat → Option Thread) → BitVec 64 → Prop) :
    InvNorm (PoolModel.ofNorm I U) := by
  intro σ σ' hm hl ht
  have e : (fun j ↦ normT (σ'.threads j)) = fun j ↦ normT (σ.threads j) := funext ht
  refine ⟨fun hi ↦ ?_, fun p ↦ ?_⟩
  · show I σ'.mem σ'.live (fun j ↦ normT (σ'.threads j))
    rw [hm, hl, e]; exact hi
  · show U σ'.mem σ'.live (fun j ↦ normT (σ'.threads j)) p ↔ U σ.mem σ.live (fun j ↦ normT (σ.threads j)) p
    rw [hm, hl, e]

/-- **A model's normal form**: its invariant and bytes closed under `NormEq`. -/
def PoolModel.norm (P : PoolModel) : PoolModel :=
  ⟨fun σ ↦ ∃ σ0, NormEq σ σ0 ∧ P.Inv σ0, fun σ p ↦ ∃ σ0, NormEq σ σ0 ∧ P.uses σ0 p⟩

theorem invNorm_norm (P : PoolModel) : InvNorm P.norm := by
  intro σ σ' hm hl ht
  have e : NormEq σ' σ := ⟨hm.symm, hl.symm, fun j ↦ (ht j).symm⟩
  refine ⟨fun ⟨σ0, h0, hi⟩ ↦ ⟨σ0, e.trans h0, hi⟩, fun p ↦ ⟨fun ⟨σ0, h0, hu⟩ ↦ ⟨σ0, e.symm.trans h0, hu⟩,
    fun ⟨σ0, h0, hu⟩ ↦ ⟨σ0, e.trans h0, hu⟩⟩⟩

theorem norm_inv_iff {P : PoolModel} (h : InvNorm P) (σ : CState) : P.norm.Inv σ ↔ P.Inv σ :=
  ⟨fun ⟨_, h0, hi⟩ ↦ (h _ σ h0.1.symm h0.2.1.symm fun j ↦ (h0.2.2 j).symm).1 hi,
    fun hi ↦ ⟨σ, ⟨rfl, rfl, fun _ ↦ rfl⟩, hi⟩⟩

theorem norm_uses_iff {P : PoolModel} (h : InvNorm P) (σ : CState) (p : BitVec 64) : P.norm.uses σ p ↔ P.uses σ p :=
  ⟨fun ⟨_, h0, hu⟩ ↦ ((h _ σ h0.1.symm h0.2.1.symm fun j ↦ (h0.2.2 j).symm).2 p).2 hu,
    fun hu ↦ ⟨σ, ⟨rfl, rfl, fun _ ↦ rfl⟩, hu⟩⟩

end

end X86.Conc
