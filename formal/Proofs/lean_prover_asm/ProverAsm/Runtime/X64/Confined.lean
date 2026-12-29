module

public import Bridge.ProverAsm.Statement.Prove
public import Bridge.ProverAsm.Statement.Runtime.Alloc
public import Elf.X64.Sym.Cfg.Acc

/-!
# Runs whose own steps stay off the runtime's memory

A thread that runs pinned code while other threads run may read only what the others leave alone. This module states it
of a run: `Off N` is a step relation, one machine step that reads and writes no byte of `N`, or one whole call of a
library function (`libLabels`), of which nothing is said here.

The proofs of the pinned functions already show that no region of their walks holds a byte that the runtime owns. So
they are stated for any step relation `tr` that takes such steps (`Takes rt tr`):

- `step1 Host.exe`, one machine step: the functions' contracts;
- `Off N`, for a runtime that owns `N`: the contracts, by runs that stay off `N`.

`SpecOrStopR`, `SpecOrAllocR`: `SpecOrStop` and `SpecOrAlloc` (`ProverX64V3Clmul/Shim/Spec.lean`) under `tr`;
`FormatConfined.lean` has `FormatInnerSpec` under `tr`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement (AtAllocFailure)

@[expose] public section

/-- A step relation. -/
abbrev Steps := MachineState → (MachineState → Prop) → Prop

/-- The library's functions that the pool's spawn loop and its pinned callees call. -/
def libLabels : List Label :=
  ["malloc", "realloc", "free", "posix_memalign", "memcpy", "getenv", "strlen", "dlsym", "sysconf",
    "__pthread_get_minstack", "pthread_attr_init", "pthread_attr_setstacksize", "pthread_attr_destroy",
    "pthread_create", "pthread_detach", "__tls_get_addr", "__cxa_thread_atexit_impl"]

/-- **One step off `N`**: a machine step that reads and writes no byte of `N`, or a whole call of a library function,
from its entry. -/
def Off [Host] (N : BitVec 64 → Prop) : Steps := fun s P ↦
  step1Acc (fun q ↦ ¬ N q) (fun q ↦ ¬ N q) Host.exe s P ∨
    ∃ l ∈ libLabels, s.pc = Kraken.label! l ∧ Eventually (step1 Host.exe) P s

/-- **`tr` takes the steps that stay off what the runtime owns, and the library's calls.** -/
class Takes [Host] (rt : Runtime) (tr : Steps) : Prop where
  lift : ∀ σ d, rt.Inv σ d → ∀ s P, step1Acc (fun q ↦ ¬ σ.own q) (fun q ↦ ¬ σ.own q) Host.exe s P → tr s P
  lib : ∀ l ∈ libLabels, ∀ (P : MachineData → Prop) (Q : MachineData → MachineData → Prop),
    Spec (Kraken.label! l) P Q → SpecR tr (Kraken.label! l) P Q

/-- `tr` also takes the steps that read the `n` bytes at `a`, a constant of the image. -/
def TakesRd [Host] (rt : Runtime) (tr : Steps) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ σ d, rt.Inv σ d → ∀ s P, step1Acc (fun q ↦ ¬ σ.own q ∨ InRange a n q) (fun q ↦ ¬ σ.own q) Host.exe s P → tr s P

/-- `SpecOrStop` under `tr`. -/
def SpecOrStopR [Host] (tr : Steps) (entry : Int64) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) :
    Prop :=
  ∀ m, P m → Eventually tr
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ AtStop st) ⟨m, entry⟩

/-- `SpecOrAlloc` under `tr`: a run that may stop on an allocation failure. -/
def SpecOrAllocR [Host] (tr : Steps) (entry : Int64) (P : MachineData → Prop) (Q : MachineData → MachineData → Prop) :
    Prop :=
  ∀ m, P m → Eventually tr
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ AtAllocFailure st) ⟨m, entry⟩

end

public section

section
variable [Host] {rt : Runtime} {tr : Steps} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} {l : Label}

/-- One machine step takes them. -/
instance takes_step1 : Takes rt (step1 Host.exe) where
  lift := fun _ _ _ _ _ h ↦ Kraken.Effects.AllAcc.all h
  lib := fun _ _ _ _ h ↦ h

/-- A library function's contract, as a callee that may stop. -/
theorem orStopR (rt : Runtime) [Takes rt tr] (h : Spec (Kraken.label! l) P Q)
    (hl : l ∈ libLabels := by simp [libLabels]) : SpecOrStopR tr (Kraken.label! l) P Q :=
  fun m hm ↦ (Takes.lib rt l hl P Q h m hm).monoR fun _ ↦ .inl

/-- A library function's contract, as a callee that may stop. -/
theorem orAllocR (rt : Runtime) [Takes rt tr] (h : Spec (Kraken.label! l) P Q)
    (hl : l ∈ libLabels := by simp [libLabels]) : SpecOrAllocR tr (Kraken.label! l) P Q :=
  fun m hm ↦ (Takes.lib rt l hl P Q h m hm).monoR fun _ ↦ .inl

/-- **A library call**, from a state at its entry. -/
theorem lib_apply (rt : Runtime) [Takes rt tr] (h : Spec (Kraken.label! l) P Q) {s : MachineState}
    (hpc : s.pc = Kraken.label! l) (hP : P s.data) (hl : l ∈ libLabels := by simp [libLabels]) :
    Eventually tr (fun st ↦ st.pc = retOf s.data ∧ rspOf st.data = rspOf s.data + 8#64 ∧ Q s.data st.data) s := by
  obtain ⟨m, pc⟩ := s
  have hpc : pc = Kraken.label! l := hpc
  subst hpc
  exact Takes.lib rt l hl P Q h m hP

/-- `Off N` takes the library's calls. -/
theorem off_lib {N : BitVec 64 → Prop} (hl : l ∈ libLabels) (h : Spec (Kraken.label! l) P Q) :
    SpecR (Off N) (Kraken.label! l) P Q := fun m hm ↦
  .step _ _ (.inr ⟨l, hl, rfl, h m hm⟩) fun _ hq ↦ .done _ hq

/-- **A walk, under `tr`**, by its regions: none of their bytes is the runtime's. -/
theorem walk_casesO [Takes rt tr] {σ : RtState} {d : DataMem} (hi : rt.Inv σ d) {code : List Directive} {k : Nat}
    {jt : List (Nat × Nat)} {cuts : List Nat} {i : Nat} {S : SState} {lv : List Leaf} (hp : NativeRustcX64.Placed code k)
    (hw : run code jt cuts i S = some lv) {env : Env} (hwf : env.WFRo) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k)
    (ho : ∀ r ∈ env.regions, ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i)) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) {R : MachineState → Prop}
    (cont : ∀ lf ∈ lv, ∀ st', lf.Holds env k st' → Eventually tr R st') : Eventually tr R st := by
  obtain ⟨m, pc⟩ := st
  have hpc : pc = Host.addrOf (k + i) := hpc
  subst hpc
  exact Eventually.thenR (Takes.lift (rt := rt) σ d hi) (run_reachesAcc hp hw hwf hret hm
    (fun _ b n h ↦ ho (b, n) (List.mem_of_getElem? h)) fun _ b n h _ ↦ ho (b, n) (List.mem_of_getElem? h))
    fun st ⟨lf, hlf, h⟩ ↦ cont lf hlf st h

end

end

end ProverAsm.Runtime
