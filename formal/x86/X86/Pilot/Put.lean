module

public import X86.Pilot.PutH

/-!
# Pilot: `cpu::execute::Mem::put`

`put(&mut self, cell, v)` (`crates/stable_prover/lean_vm_core/src/cpu/execute.rs`): the entry through `store`
(`stepA`), its result (`stepB`: the returns or `malloc(4)`), the work list `[cell]` (`stepB28`), then the loop over the
cuts `H36`, `H85`, `H56` (`Sym.loop`), measured by the model's fuels: `2 N f + 1` at the outer head, `2 N f + 2` at its
test, `2 N f + 3 + g` at the inner head, `N` the edges' count plus two. `spec`: `Mem::put`'s contract, given its
callees' (`store`, `malloc`, `WordMap::get`, `grow_one`, `free`).
-/

namespace X86.Pilot.Put

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ExecPages
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.PutModel X86.Pilot.ExecScalarsMemCall
  X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCuts X86.Code.F.Put_b99e3a94

@[expose] public section

variable [AllocModel]

/-- The edges' count plus two. -/
def NN (m : MachineData) : Nat := (memOf m.dmem (MOf m)).ned + 2

variable [XHostV]

/-- The loop's invariant at measure `μ`. -/
def Inv (k : Nat) (m : MachineData) (μ : Nat) (st : MachineState) : Prop :=
  (∃ f, μ = 2 * NN m * f + 1 ∧ H36 k m st f) ∨ (∃ f, μ = 2 * NN m * f + 2 ∧ H85 k m st f) ∨
    ∃ f g e, g ≤ (memOf m.dmem (MOf m)).ned + 1 ∧ μ = 2 * NN m * f + 3 + g ∧ H56 k m st f g e

section
variable {k : Nat} (hp : Placed code k) (hst : Spec (Labels.label storeL) Store.Pre Store.PostX)
  (hma : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost))
  (hget : Spec (Labels.label getL) WordMapGet.Pre WordMapGet.Post)
  (hgo : Spec (Labels.label goL) (GrowOne.PreNN 4 4) (GrowOne.Post 4 4))
  (hfree : Spec (Labels.label "free") FreePre FreePost)
include hp hst hget hgo hfree

omit hget in
/-- **The inner loop's turn**: back to its head with less walk fuel, to the outer test, or a return. -/
theorem turn56 {m : MachineData} (hpre : Pre m) {st : MachineState} {f g e : Nat} (hH : H56 k m st f g e)
    (hg : g ≤ (memOf m.dmem (MOf m)).ned + 1) :
    Eventually (stepX) (fun s => Ret m s ∨ ∃ μ' < 2 * NN m * f + 3 + g, Inv k m μ' s) st := by
  refine (stepE hp hst hpre hH).bind fun s1 ⟨P, cap, n, mw, g', p, nx, hgg, hA⟩ => ?_
  subst hgg
  refine (stepF hp hpre hA).bind fun s2 h2 => ?_
  rcases h2 with ⟨P', cap', h95⟩ | h56 | h85 | ⟨mw', hap⟩
  · exact (stepH hp hfree hpre h95).mono fun s h => .inl h
  · exact .done _ (.inr ⟨_, by omega, .inr (.inr ⟨f, g', nx, by omega, rfl, h56⟩)⟩)
  · exact .done _ (.inr ⟨_, by omega, .inr (.inl ⟨f, rfl, h85⟩)⟩)
  · refine (stepGrow hp hgo hpre hap).bind fun s3 ⟨P', cap', h78, hlt⟩ => ?_
    refine (stepPush hp hpre h78 hlt).mono fun s h => ?_
    rcases h with h | h
    · exact .inr ⟨_, by omega, .inr (.inr ⟨f, g', nx, by omega, rfl, h⟩)⟩
    · exact .inr ⟨_, by omega, .inr (.inl ⟨f, rfl, h⟩)⟩

omit hst hgo hfree in
/-- **The outer loop's turn**: from its head to its test or the inner head. -/
theorem turn36 {m : MachineData} (hpre : Pre m) {st : MachineState} {f : Nat} (hH : H36 k m st f) :
    Eventually (stepX) (fun s => ∃ μ' < 2 * NN m * f + 1, Inv k m μ' s) st := by
  have hN : 2 ≤ NN m := by unfold NN; omega
  refine (stepC hp hget hpre hH).bind fun s1 ⟨P, cap, n, mw, hA⟩ => ?_
  refine (stepD hp hpre hA).bind fun s2 ⟨f', hff, h2⟩ => ?_
  subst hff
  rcases h2 with h85 | ⟨i, h46⟩
  · exact .done _ ⟨_, by rw [Nat.mul_add]; omega, .inr (.inl ⟨f', rfl, h85⟩)⟩
  · have hned : mw.ned = (memOf m.dmem (MOf m)).ned := h46.mm.ned
    refine (stepD2 hp hpre h46).mono fun s h => ?_
    rcases h with h | ⟨e, h⟩
    · exact ⟨_, by rw [Nat.mul_add]; omega, .inr (.inl ⟨f', rfl, h⟩)⟩
    · refine ⟨_, ?_, .inr (.inr ⟨f', mw.ned + 1, e, by omega, rfl, h⟩)⟩
      rw [hned, Nat.mul_add]
      unfold NN at hN ⊢
      omega

/-- **The loop**: from the outer head, a return. -/
theorem loopRet {m : MachineData} (hpre : Pre m) :
    ∀ {μ : Nat} {st : MachineState}, Inv k m μ st → Eventually (stepX) (Ret m) st :=
  Sym.loop (Inv k m) fun μ st h => by
    rcases h with ⟨f, rfl, hH⟩ | ⟨f, rfl, hH⟩ | ⟨f, g, e, hg, rfl, hH⟩
    · exact (turn36 hp hget hpre hH).mono fun s ⟨μ', h1, h2⟩ => .inr ⟨μ', h1, h2⟩
    · exact (stepG hp hfree hpre hH).mono fun s h => h.elim .inl fun h => .inr ⟨_, by omega,
        .inl ⟨f, rfl, h⟩⟩
    · exact turn56 hp hst hgo hfree hpre hH hg

include hma in
/-- **`Mem::put`'s contract**, given its callees'. -/
theorem spec : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine (stepA hp hst hpre).bind fun st hA => (stepB hp hma hpre hA).bind fun st' h => ?_
  rcases h with h | h
  · exact .done _ h
  · exact (stepB28 hp hpre h).bind fun st'' ⟨f, hH⟩ =>
      loopRet hp hst hget hgo hfree hpre (μ := 2 * NN m * f + 1) (.inl ⟨f, rfl, hH⟩)

end

end

end X86.Pilot.Put
