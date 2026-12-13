/-
  Guest.CompletenessBounds.BoundedR

  The two ways a callee's pops reach a tree predicate of the memory, in bounded placed completeness.
-/

module

public import Guest.CompletenessBounds.Bounded
public import Guest.Functions.Main.RelAtInP
public import Guest.Memory.SizeTotal

/-!
# Bounded completeness with predicates of the memory

* `CompleteAtDTB.withPops`, `CompleteAtDTBR.withPops`: a tree predicate and validity, on the memories the callee serves, giving the pops `ps rd` add them to the predicate; `CompleteAtDTBR.lowMono`.
* `completeAtDTBR_of_relAtInP`: a callee placed at every frame pointer in a size fixed before the memory, popping `ps rd`, its valid trees within `B` words (`TotalLe`, `TotalLeOn`), is complete within `B` by trees popping `ps rd`.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory Common.Parameters
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-! ## Pops in the predicate -/

variable {k : ℕ} {f : FnId} {Lin : Layout} {args : List E} {Out : List E → Layout → Prop} {B : ℕ}
  {ps : Reader → List Pop}

/-- A bounded completeness on memories defined below `2^k` holds on those defined below `2^k'`, `k ≤ k'`. -/
theorem CompleteAtDTBR.lowMono {k' : ℕ} {T : Reader → Tree → Prop} (h : CompleteAtDTBR fs cert k f Lin args Out T B)
    (hk : k ≤ k') : CompleteAtDTBR fs cert k' f Lin args Out T B := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm => hr rd (hl.mono hk) hm⟩

/-- A bounded completeness reading fewer words holds reading more. -/
theorem CompleteAtDTBR.linMono {Lin' : Layout} {T : Reader → Tree → Prop}
    (h : CompleteAtDTBR fs cert k f Lin args Out T B) (hm : ∀ rd, MemL rd Lin' → MemL rd Lin)
    (hr : ∀ i, RegionL Lin i → RegionL Lin' i) : CompleteAtDTBR fs cert k f Lin' args Out T B := by
  intro fp
  obtain ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hR⟩ := h fp
  refine ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hM => ?_⟩
  obtain ⟨t, ⟨hn', hv, hb, hp, ht, hlo, hdd⟩, hT⟩ := hR rd hl (by
    rw [Main.memL_append] at hM ⊢; exact ⟨hM.1, hm rd hM.2⟩)
  exact ⟨t, ⟨hn', hv, hb, hp, ht, loadsIn_mono t _ hr hlo, hdd⟩, hT⟩

/-- **A tree predicate whose valid trees pop `ps rd`** on the memories the callee serves, the pops added to it. -/
theorem CompleteAtDTBR.withPops {T : Reader → Tree → Prop} (h : CompleteAtDTBR fs cert k f Lin args Out T B)
    (hp : ∀ rd, LowDef k rd → MemL rd Lin → ∀ t rets, t.Valid coreProgram rd args rets → T rd t →
      t.pops coreProgram rd = ps rd) :
    CompleteAtDTBR fs cert k f Lin args Out (fun rd t => T rd t ∧ t.pops coreProgram rd = ps rd) B := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm =>
    let ⟨t, ht, hT⟩ := hr rd hl hm
    ⟨t, ht, hT, hp rd hl (Main.memL_append.mp hm).2 t rets ht.2.1 hT⟩⟩

/-- **`CompleteAtDTB T` with pops**: `T` and validity give the pops `ps rd`. -/
theorem CompleteAtDTB.withPops {T : Tree → Prop} (h : CompleteAtDTB fs cert k f Lin args Out T B)
    (hp : ∀ rd, LowDef k rd → MemL rd Lin → ∀ t rets, t.Valid coreProgram rd args rets → T t →
      t.pops coreProgram rd = ps rd) :
    CompleteAtDTBR fs cert k f Lin args Out (fun rd t => T t ∧ t.pops coreProgram rd = ps rd) B :=
  h.toR.withPops hp

/-- **A callee placed with its pops in a size fixed before the memory, its valid trees within `B`**, is complete
within `B` by trees popping `ps rd`. -/
theorem completeAtDTBR_of_relAtInP {rets : List E}
    (h : ∀ fp, ∃ n, ∀ rd, LowDef k rd → MemL rd Lin →
      RelAtInP coreProgram fs cert rd (RegionL Lin) (RegionL []) fp n f args rets (ps rd))
    (hB : ∀ (rd : Reader) (t : Tree) (rets' : List E), t.name = f → t.Valid coreProgram rd args rets' →
      t.BufsOk coreProgram → t.total fs ≤ B) :
    CompleteAtDTBR fs cert k f Lin args (Returns rets) (fun rd t => t.pops coreProgram rd = ps rd) B := by
  intro fp
  classical
  obtain ⟨n, hn⟩ := h fp
  by_cases hex : ∃ rd, LowDef k rd ∧ MemL rd Lin
  · obtain ⟨rd1, hl1, hL1⟩ := hex
    obtain ⟨t, ⟨hnm, hv, hb, -, ht, -⟩, -⟩ := hn rd1 hl1 hL1
    exact ⟨n, [], rets, [], ht ▸ hB rd1 t rets hnm hv hb, ⟨rfl, rfl⟩, by simp [Within], disj_nil,
      fun rd hl hL => hn rd hl (by simpa using hL)⟩
  · exact ⟨0, [], rets, [], Nat.zero_le _, ⟨rfl, rfl⟩, by simp [Within], disj_nil,
      fun rd hl hL => absurd ⟨rd, hl, by simpa using hL⟩ hex⟩

/-- `completeAtDTBR_of_relAtInP` on a precondition's bound (`TotalLeOn`). -/
theorem completeAtDTBR_of_relAtInP_on {rets : List E} {Pre : List E → Prop} {Bf : List E → ℕ}
    (h : ∀ fp, ∃ n, ∀ rd, LowDef k rd → MemL rd Lin →
      RelAtInP coreProgram fs cert rd (RegionL Lin) (RegionL []) fp n f args rets (ps rd))
    (hT : TotalLeOn coreProgram fs f Pre Bf) (hpre : Pre args) (hB : Bf args ≤ B) :
    CompleteAtDTBR fs cert k f Lin args (Returns rets) (fun rd t => t.pops coreProgram rd = ps rd) B :=
  completeAtDTBR_of_relAtInP h fun rd t rets' hn hv hb => (hT rd t args rets' hn hpre hv hb).trans hB

end
end LeanVM.Guest.Functions
