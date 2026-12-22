module

public import ProverAsm.Runtime.MerkleSite
public import ProverAsm.Runtime.Order
public import ProverAsm.Heavy

/-!
# A claim's steps over `RepL`

What a claim's machine steps do to memory, from the simulation `hs : cx.SimulatesL (RepL …) cstep`
that `merkle_obligations` takes, the claim's effect its steps from `l0 c`,
`(runSteps (Ctx.mStepsL cstep first c) (d, l0 c)).1`:

- `Ctx.sim_claim`: from memory and claims' states that represent `x`, the claim's steps represent
  the model's steps of its tasks' labels;
- `Ctx.runLabels_claim`: those steps, from the claim's blocks at their first step, absorb the blocks
  in index order (`absorbAll`) and leave the claim's tasks done;
- `merkle_frame` (**FRAME**): with `Out` reading the places only at `F` (`MerkleOutOk`), the claim's
  effect keeps every byte outside the builder's nodes and counters, `Arena`, `Free`, the flags'
  pointer and `F`; `merkle_frame_hdr`, the builder's header outside the pointer and `F`;
- `merkle_absorb` (**ABSORB**): from memory that represents a configuration whose claim's blocks are
  at their first step, the claim's effect represents the builder with the blocks absorbed and the
  claim's tasks done; `merkle_absorb_done`, from a dispatch's start with the blocks `done` begun
  (`Ctx.pcsOf`), the start with the claim's blocks begun too;
- `mStepsL_eff_blocks`: when the claims' steps do not depend on the claim and each block's steps
  return the claim's state to its start, a claim's effect is its one-block claims' effects in turn.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder LeanVM.Parameters
  LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash ProverAsm.Statement.Commit.X64

@[expose] public section

namespace Ctx

variable {cx : Ctx}

/-- The blocks of claim `c`, task `i` absorbing block `first + i`. -/
def claimBlocks (first : Nat) (c : Claim) : List Nat := (claimTasks c).map (first + ·)

theorem claimBlocks_nodup (first : Nat) (c : Claim) : (claimBlocks first c).Nodup :=
  nodup_map_add first (List.nodup_range' 1 (by decide))

/-- A claim's labels: `130` steps of each of its blocks, in turn. -/
theorem claimLabels_eq (first : Nat) (c : Claim) :
    claimLabels first c = (claimBlocks first c).flatMap fun k ↦ List.replicate 130 k := by
  rw [claimLabels, claimBlocks, List.flatMap_map]

/-- **A claim's steps simulate its tasks' labels**: from memory and claims' states that represent
`x`, the claim's own steps from its state represent the model's steps of the claim's labels, the
claim's state the steps' last, the other claims' kept. -/
theorem sim_claim {D L : Type} {Rep : D × (Claim → L) → Conf → Prop}
    {cstep : Claim → Nat → D × L → D × L} (hs : SimulatesL cx Rep cstep) (first : Nat) (c : Claim)
    {d : D} {ls : Claim → L} {x : Conf} (hR : Rep (d, ls) x) :
    Rep ((runSteps (mStepsL cstep first c) (d, ls c)).1,
        fun c' ↦ if c' = c then (runSteps (mStepsL cstep first c) (d, ls c)).2 else ls c')
      (cx.runLabels (claimLabels first c) x) := by
  have h := sim_run hs (claimPairs first c) (d, ls) x hR
  have e : (claimPairs first c).map (fun a : Claim × Nat ↦ a.2) = claimLabels first c :=
    claimPairs_snd first c
  rw [e, ← runSteps_eq_foldl, claimPairs_map, runSteps_lift] at h
  exact h

/-- The blocks of `l` run in turn, `130` steps each from their first: `absorbAll` over them, and
their tasks done. -/
theorem runTrace_blocks (b : Nat) (rows : Nat → List (List UInt8)) :
    ∀ (l : List Nat) (pcs : Nat → AbsorbPc) (st : Builder), l.Nodup →
      (∀ k ∈ l, pcs k = .start (k * 2 ^ b) (rows k)) →
      runTrace cx.π (l.flatMap fun k ↦ List.replicate 130 k) pcs st =
        (absorbAll cx.π b rows l st, fun t ↦ if t ∈ l then .done else pcs t)
  | [], pcs, st, _, _ => by
    refine Prod.ext rfl (funext fun t ↦ ?_)
    simp [runTrace]
  | k :: l, pcs, st, hnd, hpcs => by
    obtain ⟨hk, hnd⟩ := List.nodup_cons.mp hnd
    rw [List.flatMap_cons, runTrace_append, runTrace_replicate, absorbAll_cons,
      hpcs k List.mem_cons_self, runAbsorb_start cx.π st _ _ (Nat.le_refl _)]
    rw [runTrace_blocks b rows l _ _ hnd fun k' hk' ↦ by
      have hne : k' ≠ k := fun e ↦ hk (e ▸ hk')
      simp only [ite_eq_right hne]
      exact hpcs k' (List.mem_cons_of_mem _ hk')]
    refine Prod.ext rfl (funext fun t ↦ ?_)
    by_cases htk : t = k
    · subst htk; simp
    · simp [htk]

/-- **A claim's labels absorb its blocks**: from its blocks at their first step, the model's steps of
a claim's labels leave `absorbAll` over its blocks in index order, and the claim's tasks done. -/
theorem runLabels_claim (first : Nat) (c : Claim) {x : Conf}
    (hfresh : ∀ β ∈ claimBlocks first c, x.2 β = .start (β * 2 ^ cx.sh.b) (cx.rows β)) :
    cx.runLabels (claimLabels first c) x =
      (absorbAll cx.π cx.sh.b cx.rows (claimBlocks first c) x.1,
        fun t ↦ if t ∈ claimBlocks first c then .done else x.2 t) := by
  obtain ⟨st, pcs⟩ := x
  rw [claimLabels_eq, runLabels_runTrace]
  exact runTrace_blocks cx.sh.b cx.rows _ pcs st (claimBlocks_nodup first c) hfresh

/-- The places of a dispatch's start with the claim's blocks begun too. -/
theorem pcsOf_claim (first : Nat) (c : Claim) (done : Nat → Bool) :
    (fun t ↦ if t ∈ claimBlocks first c then .done else cx.pcsOf done t) =
      cx.pcsOf fun t ↦ done t || decide (t ∈ claimBlocks first c) := by
  funext t
  by_cases ht : t ∈ claimBlocks first c <;> simp [pcsOf, ht]

end Ctx

/-! ## The claims' effects in blocks -/

/-- Steps that each return the local state to `l0`, in turn: each one's effect from `l0`, in turn. -/
theorem runSteps_flatMap_reset {D L : Type} (l0 : L) (f : Nat → List (D × L → D × L))
    (hret : ∀ i d, (runSteps (f i) (d, l0)).2 = l0) :
    ∀ (l : List Nat) (d : D),
      (runSteps (l.flatMap f) (d, l0)).1 = l.foldl (fun d i ↦ (runSteps (f i) (d, l0)).1) d
  | [], _ => rfl
  | i :: l, d => by
    have e : runSteps (f i) (d, l0) = ((runSteps (f i) (d, l0)).1, l0) := Prod.ext rfl (hret i d)
    rw [List.flatMap_cons, runSteps_append, e, List.foldl_cons]
    exact runSteps_flatMap_reset l0 f hret l _

/-- **A claim's effect is its one-block claims' effects in turn**, when a claim's step does not depend
on the claim (`step`), every claim starts from one local state `l0`, and the `130` steps of a block
return it there. -/
theorem mStepsL_eff_blocks {D L : Type} {cstep : Claim → Nat → D × L → D × L}
    {step : Nat → D × L → D × L} (hc : ∀ c t, cstep c t = step t) {l0 : L}
    (hret : ∀ t d, (runSteps (List.replicate 130 (step t)) (d, l0)).2 = l0) (first : Nat) (c : Claim)
    (d : D) :
    (runSteps (Ctx.mStepsL cstep first c) (d, l0)).1 =
      (claimTasks c).foldl
        (fun d i ↦ (runSteps (Ctx.mStepsL cstep first ⟨i, i + 1, c.worker⟩) (d, l0)).1) d := by
  have hm : ∀ c', Ctx.mStepsL cstep first c' =
      (claimTasks c').flatMap fun i ↦ List.replicate 130 (step (first + i)) := fun c' ↦ by
    simp only [Ctx.mStepsL, claimLabels, List.map_flatMap, List.map_replicate, hc]
  have h1 : ∀ i, Ctx.mStepsL cstep first ⟨i, i + 1, c.worker⟩ =
      List.replicate 130 (step (first + i)) := fun i ↦ by
    rw [hm]; simp [claimTasks]
  rw [hm, runSteps_flatMap_reset l0 _ (fun i d ↦ hret (first + i) d)]
  simp only [h1]

/-! ## FRAME and ABSORB -/

variable {L : Type} {cx : Ctx} {p base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
  {d0 : DataMem} {Arena Free : BitVec 64 → Prop} {Out : (Nat → AbsorbPc) → BitVec 64 → Option UInt8}
  {OutFlags : (Nat → AbsorbPc) → Nat → Option UInt8} {Loc : (Claim → L) → (Nat → AbsorbPc) → Prop}
  {cstep : Claim → Nat → DataMem × L → DataMem × L}

/-- The claim's steps from `l0 c` represent the model's steps of its labels. -/
theorem rep_claim (hs : cx.SimulatesL (RepL p base uptr N cut d0 Arena Free Out OutFlags Loc) cstep)
    (l0 : Claim → L) (first : Nat) (c : Claim) {d : DataMem} {ls : Claim → L} {x : Conf}
    (hR : RepL p base uptr N cut d0 Arena Free Out OutFlags Loc (d, ls) x) (hl : ls c = l0 c) :
    RepL p base uptr N cut d0 Arena Free Out OutFlags Loc
      ((runSteps (Ctx.mStepsL cstep first c) (d, l0 c)).1,
        fun c' ↦ if c' = c then (runSteps (Ctx.mStepsL cstep first c) (d, l0 c)).2 else ls c')
      (cx.runLabels (claimLabels first c) x) := by
  have h := Ctx.sim_claim hs first c hR
  rw [hl] at h
  exact h

/-- **FRAME: a claim's effect keeps memory outside its footprint**: with `Out` reading the places
only at `F`, from memory and claims' states that represent a configuration, the claim's own state
`l0 c`, the claim's effect keeps every byte outside the builder's nodes and counters, `Arena`, `Free`,
the flags' pointer and `F`. -/
theorem merkle_frame (hs : cx.SimulatesL (RepL p base uptr N cut d0 Arena Free Out OutFlags Loc) cstep)
    (l0 : Claim → L) (first : Nat) (c : Claim) {F : BitVec 64 → Prop} (hOut : MerkleOutOk F Out)
    {d : DataMem} {ls : Claim → L} {x : Conf}
    (hR : RepL p base uptr N cut d0 Arena Free Out OutFlags Loc (d, ls) x) (hl : ls c = l0 c) :
    ∀ q, ¬ InBuilder base uptr N cut q → ¬ Arena q → ¬ Free q → ¬ PtrWord p q → ¬ F q →
      (runSteps (Ctx.mStepsL cstep first c) (d, l0 c)).1.get? q = d.get? q := by
  intro q h1 h2 h3 h4 h5
  obtain ⟨-, hd', -⟩ := rep_claim hs l0 first c hR hl
  obtain ⟨-, hd, -⟩ := hR
  rw [hd' q h1 h2 h3 h4, hd q h1 h2 h3 h4]
  exact hOut _ _ q h5

/-- **FRAME on the builder's header**: with the header off the builder's nodes and counters, `Arena`
and `Free`, a byte of it outside the flags' pointer and `F` is kept. -/
theorem merkle_frame_hdr (hs : cx.SimulatesL (RepL p base uptr N cut d0 Arena Free Out OutFlags Loc) cstep)
    (l0 : Claim → L) (first : Nat) (c : Claim) {F : BitVec 64 → Prop} (hOut : MerkleOutOk F Out)
    (hH : ∀ i < mbBytes, ¬ Arena (p + BitVec.ofNat 64 i) ∧ ¬ Free (p + BitVec.ofNat 64 i))
    (hB : ∀ i < mbBytes, ¬ InBuilder base uptr N cut (p + BitVec.ofNat 64 i)) {d : DataMem}
    {ls : Claim → L} {x : Conf} (hR : RepL p base uptr N cut d0 Arena Free Out OutFlags Loc (d, ls) x)
    (hl : ls c = l0 c) :
    ∀ i < mbBytes, ¬ (mbFlagsPtr ≤ i ∧ i < mbFlagsPtr + 8) → ¬ F (p + BitVec.ofNat 64 i) →
      (runSteps (Ctx.mStepsL cstep first c) (d, l0 c)).1.get? (p + BitVec.ofNat 64 i) =
        d.get? (p + BitVec.ofNat 64 i) := fun i hi hp hF ↦
  merkle_frame hs l0 first c hOut hR hl _ (hB i hi) (hH i hi).1 (hH i hi).2
    (fun h ↦ hp ((ptrWord_hdr p hi).mp h)) hF

/-- **ABSORB: a claim's effect absorbs its blocks**: from memory and claims' states that represent a
configuration whose claim's blocks are at their first step, the claim's own state `l0 c`, the
claim's effect, with the claim's state its steps' last and the others kept, represents the builder
with the claim's blocks absorbed in index order and the claim's tasks done. -/
theorem merkle_absorb (hs : cx.SimulatesL (RepL p base uptr N cut d0 Arena Free Out OutFlags Loc) cstep)
    (l0 : Claim → L) (first : Nat) (c : Claim) {d : DataMem} {ls : Claim → L} {x : Conf}
    (hR : RepL p base uptr N cut d0 Arena Free Out OutFlags Loc (d, ls) x) (hl : ls c = l0 c)
    (hfresh : ∀ β ∈ Ctx.claimBlocks first c, x.2 β = .start (β * 2 ^ cx.sh.b) (cx.rows β)) :
    RepL p base uptr N cut d0 Arena Free Out OutFlags Loc
      ((runSteps (Ctx.mStepsL cstep first c) (d, l0 c)).1,
        fun c' ↦ if c' = c then (runSteps (Ctx.mStepsL cstep first c) (d, l0 c)).2 else ls c')
      (absorbAll cx.π cx.sh.b cx.rows (Ctx.claimBlocks first c) x.1,
        fun t ↦ if t ∈ Ctx.claimBlocks first c then .done else x.2 t) := by
  have h := rep_claim hs l0 first c hR hl
  rw [Ctx.runLabels_claim first c hfresh] at h
  exact h

/-- **ABSORB from a dispatch's start**: from memory that represents the builder `st` at the start with
the blocks `done` begun (`Ctx.pcsOf`), the claim's blocks inside the tree and not begun, the claim's
effect represents the builder with them absorbed at the start with them begun too. -/
theorem merkle_absorb_done
    (hs : cx.SimulatesL (RepL p base uptr N cut d0 Arena Free Out OutFlags Loc) cstep)
    (l0 : Claim → L) (first : Nat) (c : Claim) {d : DataMem} {ls : Claim → L} {st : Builder}
    {done : Nat → Bool}
    (hR : RepL p base uptr N cut d0 Arena Free Out OutFlags Loc (d, ls) (st, cx.pcsOf done))
    (hl : ls c = l0 c) (hnew : ∀ β ∈ Ctx.claimBlocks first c, β < cx.G0 ∧ done β = false) :
    RepL p base uptr N cut d0 Arena Free Out OutFlags Loc
      ((runSteps (Ctx.mStepsL cstep first c) (d, l0 c)).1,
        fun c' ↦ if c' = c then (runSteps (Ctx.mStepsL cstep first c) (d, l0 c)).2 else ls c')
      (absorbAll cx.π cx.sh.b cx.rows (Ctx.claimBlocks first c) st,
        cx.pcsOf fun t ↦ done t || decide (t ∈ Ctx.claimBlocks first c)) := by
  have hfresh : ∀ β ∈ Ctx.claimBlocks first c,
      cx.pcsOf done β = .start (β * 2 ^ cx.sh.b) (cx.rows β) := fun β hβ ↦ by
    obtain ⟨h1, h2⟩ := hnew β hβ
    simp [Ctx.pcsOf, h2, Nat.not_le.mpr h1]
  have h := merkle_absorb hs l0 first c hR hl hfresh
  rw [Ctx.pcsOf_claim] at h
  exact h

end

#guard_axioms merkle_frame
#guard_axioms merkle_frame_hdr
#guard_axioms merkle_absorb
#guard_axioms merkle_absorb_done
#guard_axioms mStepsL_eff_blocks
#guard_axioms merkle_invSame
#guard_axioms merkle_invFrame

end ProverAsm.Runtime
