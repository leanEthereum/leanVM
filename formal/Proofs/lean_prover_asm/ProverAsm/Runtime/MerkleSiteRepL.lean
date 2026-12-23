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

/-- **A claim's steps simulate its tasks' labels**: from memory and claims' states that represent
`x`, no other claim holding one of the claim's blocks, the claim's own steps from its state
represent the model's steps of the claim's labels, the claim's state the steps' last, the other
claims' kept. -/
theorem sim_claim {D L : Type} {Rep : D × (Claim → L) → Conf → Prop} {held : L → Nat → Prop}
    {cstep : Claim → Nat → D × L → D × L} {first : Nat} (hs : SimulatesL cx Rep held cstep first)
    (hown : ∀ d ls x, Rep (d, ls) x → ∀ c t, held (ls c) t → t ∈ claimBlocks first c) (c : Claim)
    {d : D} {ls : Claim → L} {x : Conf} (hR : Rep (d, ls) x)
    (hfree : ∀ c', c' ≠ c → ∀ t ∈ claimBlocks first c, ¬ held (ls c') t) :
    Rep ((runSteps (mStepsL cstep first c) (d, ls c)).1,
        fun c' ↦ if c' = c then (runSteps (mStepsL cstep first c) (d, ls c)).2 else ls c')
      (cx.runLabels (claimLabels first c) x) := by
  have hap : BlocksApart first [c] := fun c₁ h₁ c₂ h₂ hne ↦ by
    rw [List.mem_singleton] at h₁ h₂; exact absurd (h₁.trans h₂.symm) hne
  have h := sim_runL hs hown hap (claimPairs first c) (d, ls) x
    (fun _ ha ↦ by
      obtain ⟨h1, h2⟩ := mem_claimPairs ha
      exact ⟨by rw [h1]; exact List.mem_singleton_self _, by rw [h1]; exact h2⟩)
    hR fun c' hc' c₀ hc₀ t ht ↦ by
      rw [List.mem_singleton] at hc₀; subst hc₀
      exact hfree c' (fun e ↦ hc' (e ▸ List.mem_singleton_self _)) t ht
  rw [claimPairs_snd, ← runSteps_eq_foldl, claimPairs_map, runSteps_lift] at h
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

section Blocks

/-- `l` with its entry for `t` set to `v`. -/
def setLoc {M : Type} (l : Nat → M) (t : Nat) (v : M) : Nat → M := fun t' ↦ if t' = t then v else l t'

@[simp] theorem setLoc_same {M : Type} (l : Nat → M) (t : Nat) (v : M) : setLoc l t v t = v := by
  simp [setLoc]

theorem setLoc_ne {M : Type} (l : Nat → M) {t t' : Nat} (v : M) (h : t' ≠ t) : setLoc l t v t' = l t' := by
  simp [setLoc, h]

@[simp] theorem setLoc_idem {M : Type} (l : Nat → M) (t : Nat) (v w : M) :
    setLoc (setLoc l t v) t w = setLoc l t w := by
  funext t'; by_cases h : t' = t <;> simp [setLoc, h]

theorem setLoc_self {M : Type} (l : Nat → M) (t : Nat) : setLoc l t (l t) = l := by
  funext t'; by_cases h : t' = t <;> simp [setLoc, h]

variable {D M : Type} {step : Nat → D × (Nat → M) → D × (Nat → M)}

/-- Steps of task `t` that read and write only the claim's entry for `t` (`hloc`): from two states
that agree at `t`, the same memory, and the first state with its entry for `t` the second's. -/
theorem runSteps_replicate_loc
    (hloc : ∀ t d (l l' : Nat → M), l t = l' t →
      (step t (d, l)).1 = (step t (d, l')).1 ∧
        (step t (d, l)).2 = setLoc l t ((step t (d, l')).2 t)) (t : Nat) :
    ∀ (k : Nat) (d : D) (l l' : Nat → M), l t = l' t →
      (runSteps (List.replicate k (step t)) (d, l)).1 = (runSteps (List.replicate k (step t)) (d, l')).1 ∧
        (runSteps (List.replicate k (step t)) (d, l)).2 =
          setLoc l t ((runSteps (List.replicate k (step t)) (d, l')).2 t)
  | 0, _, l, l', h => ⟨rfl, by
    show l = setLoc l t (l' t)
    rw [← h, setLoc_self]⟩
  | k + 1, d, l, l', h => by
    obtain ⟨e1, e2⟩ := hloc t d l l' h
    obtain ⟨-, f2⟩ := hloc t d l' l' rfl
    obtain ⟨A, hA⟩ : ∃ A, (step t (d, l')).1 = A := ⟨_, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a, (step t (d, l')).2 t = a := ⟨_, rfl⟩
    rw [hA] at e1
    rw [ha] at e2 f2
    have hs : step t (d, l) = (A, setLoc l t a) := Prod.ext e1 e2
    have hs' : step t (d, l') = (A, setLoc l' t a) := Prod.ext hA f2
    simp only [List.replicate_succ, runSteps]
    rw [hs, hs']
    obtain ⟨g1, g2⟩ := runSteps_replicate_loc hloc t k A (setLoc l t a)
      (setLoc l' t a) (by simp)
    exact ⟨g1, by rw [g2, setLoc_idem]⟩

/-- **A claim's effect is its one-block claims' effects in turn**, when a claim's step does not depend
on the claim (`step`), the claims' states are maps from tasks (`Nat → M`), every claim starts from one
state `l0`, and a step of task `t` reads and writes only the entry for `t` (`hloc`). -/
theorem mStepsL_eff_blocks {cstep : Claim → Nat → D × (Nat → M) → D × (Nat → M)}
    (hc : ∀ c t, cstep c t = step t) {l0 : Nat → M}
    (hloc : ∀ t d (l l' : Nat → M), l t = l' t →
      (step t (d, l)).1 = (step t (d, l')).1 ∧
        (step t (d, l)).2 = setLoc l t ((step t (d, l')).2 t))
    (first : Nat) (c : Claim) (d : D) :
    (runSteps (Ctx.mStepsL cstep first c) (d, l0)).1 =
      (claimTasks c).foldl
        (fun d i ↦ (runSteps (Ctx.mStepsL cstep first ⟨i, i + 1, c.worker⟩) (d, l0)).1) d := by
  have hm : ∀ c', Ctx.mStepsL cstep first c' =
      (claimTasks c').flatMap fun i ↦ List.replicate 130 (step (first + i)) := fun c' ↦ by
    simp only [Ctx.mStepsL, claimLabels, List.map_flatMap, List.map_replicate, hc]
  have h1 : ∀ i, Ctx.mStepsL cstep first ⟨i, i + 1, c.worker⟩ =
      List.replicate 130 (step (first + i)) := fun i ↦ by
    rw [hm]; simp [claimTasks]
  -- Blocks of distinct tasks, from a state that agrees with `l0` on them.
  have key : ∀ (is : List Nat) (d : D) (l : Nat → M), is.Nodup → (∀ i ∈ is, l (first + i) = l0 (first + i)) →
      (runSteps (is.flatMap fun i ↦ List.replicate 130 (step (first + i))) (d, l)).1 =
        is.foldl (fun d i ↦ (runSteps (List.replicate 130 (step (first + i))) (d, l0)).1) d := by
    intro is
    induction is with
    | nil => intro _ _ _ _; rfl
    | cons i is ih =>
      intro d l hnd hl
      obtain ⟨hi, hnd⟩ := List.nodup_cons.mp hnd
      obtain ⟨g1, g2⟩ := runSteps_replicate_loc hloc (first + i) 130 d l l0 (hl i List.mem_cons_self)
      have hX : runSteps (List.replicate 130 (step (first + i))) (d, l) =
          ((runSteps (List.replicate 130 (step (first + i))) (d, l0)).1,
            setLoc l (first + i) ((runSteps (List.replicate 130 (step (first + i))) (d, l0)).2
              (first + i))) := Prod.ext g1 g2
      rw [List.flatMap_cons, runSteps_append, List.foldl_cons, hX]
      refine ih _ _ hnd fun i' hi' ↦ ?_
      have hne : first + i' ≠ first + i := fun e ↦ hi (by
        have : i' = i := by omega
        exact this ▸ hi')
      rw [setLoc_ne _ _ hne]
      exact hl i' (List.mem_cons_of_mem _ hi')
  rw [hm, key (claimTasks c) d l0 (List.nodup_range' 1 (by decide)) fun _ _ ↦ rfl]
  simp only [h1]

end Blocks

/-! ## FRAME and ABSORB -/

variable {L : Type} {cx : Ctx} {p base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
  {d0 : DataMem} {Arena Free : BitVec 64 → Prop} {Out : (Nat → AbsorbPc) → BitVec 64 → Option UInt8}
  {OutFlags : (Nat → AbsorbPc) → Nat → Option UInt8} {Loc : (Claim → L) → (Nat → AbsorbPc) → Prop}
  {cstep : Claim → Nat → DataMem × L → DataMem × L} {held : L → Nat → Prop} {first : Nat}

/-- The claim's steps from `l0 c` represent the model's steps of its labels, no other claim holding
one of its blocks. -/
theorem rep_claim
    (hs : cx.SimulatesL (RepL cx p base uptr N cut d0 Arena Free Out OutFlags Loc) held cstep first)
    (hheld : MerkleHeldOk first held Loc) (l0 : Claim → L) (c : Claim) {d : DataMem}
    {ls : Claim → L} {x : Conf} (hR : RepL cx p base uptr N cut d0 Arena Free Out OutFlags Loc (d, ls) x)
    (hl : ls c = l0 c) (hfree : ∀ c', c' ≠ c → ∀ t ∈ Ctx.claimBlocks first c, ¬ held (ls c') t) :
    RepL cx p base uptr N cut d0 Arena Free Out OutFlags Loc
      ((runSteps (Ctx.mStepsL cstep first c) (d, l0 c)).1,
        fun c' ↦ if c' = c then (runSteps (Ctx.mStepsL cstep first c) (d, l0 c)).2 else ls c')
      (cx.runLabels (claimLabels first c) x) := by
  have h := Ctx.sim_claim hs hheld.own c hR hfree
  rw [hl] at h
  exact h

/-- **FRAME: a claim's effect keeps memory outside its footprint**: with `Out` reading the places
only at `F`, from memory and claims' states that represent a configuration, the claim's own state
`l0 c` and no other claim holding one of its blocks, the claim's effect keeps every byte outside the
builder's nodes and counters, `Arena`, `Free`, the flags' pointer and `F`. -/
theorem merkle_frame
    (hs : cx.SimulatesL (RepL cx p base uptr N cut d0 Arena Free Out OutFlags Loc) held cstep first)
    (hheld : MerkleHeldOk first held Loc) (l0 : Claim → L) (c : Claim) {F : BitVec 64 → Prop}
    (hOut : MerkleOutOk F Out) {d : DataMem} {ls : Claim → L} {x : Conf}
    (hR : RepL cx p base uptr N cut d0 Arena Free Out OutFlags Loc (d, ls) x) (hl : ls c = l0 c)
    (hfree : ∀ c', c' ≠ c → ∀ t ∈ Ctx.claimBlocks first c, ¬ held (ls c') t) :
    ∀ q, ¬ InBuilder base uptr N cut q → ¬ Arena q → ¬ Free q → ¬ PtrWord p q → ¬ F q →
      (runSteps (Ctx.mStepsL cstep first c) (d, l0 c)).1.get? q = d.get? q := by
  intro q h1 h2 h3 h4 h5
  obtain ⟨-, hd', -⟩ := rep_claim hs hheld l0 c hR hl hfree
  obtain ⟨-, hd, -⟩ := hR
  rw [hd' q h1 h2 h3 h4, hd q h1 h2 h3 h4]
  exact hOut _ _ q h5

/-- **FRAME on the builder's header**: with the header off the builder's nodes and counters, `Arena`
and `Free`, a byte of it outside the flags' pointer and `F` is kept. -/
theorem merkle_frame_hdr
    (hs : cx.SimulatesL (RepL cx p base uptr N cut d0 Arena Free Out OutFlags Loc) held cstep first)
    (hheld : MerkleHeldOk first held Loc) (l0 : Claim → L) (c : Claim) {F : BitVec 64 → Prop}
    (hOut : MerkleOutOk F Out)
    (hH : ∀ i < mbBytes, ¬ Arena (p + BitVec.ofNat 64 i) ∧ ¬ Free (p + BitVec.ofNat 64 i))
    (hB : ∀ i < mbBytes, ¬ InBuilder base uptr N cut (p + BitVec.ofNat 64 i)) {d : DataMem}
    {ls : Claim → L} {x : Conf} (hR : RepL cx p base uptr N cut d0 Arena Free Out OutFlags Loc (d, ls) x)
    (hl : ls c = l0 c) (hfree : ∀ c', c' ≠ c → ∀ t ∈ Ctx.claimBlocks first c, ¬ held (ls c') t) :
    ∀ i < mbBytes, ¬ (mbFlagsPtr ≤ i ∧ i < mbFlagsPtr + 8) → ¬ F (p + BitVec.ofNat 64 i) →
      (runSteps (Ctx.mStepsL cstep first c) (d, l0 c)).1.get? (p + BitVec.ofNat 64 i) =
        d.get? (p + BitVec.ofNat 64 i) := fun i hi hp hF ↦
  merkle_frame hs hheld l0 c hOut hR hl hfree _ (hB i hi) (hH i hi).1 (hH i hi).2
    (fun h ↦ hp ((ptrWord_hdr p hi).mp h)) hF

/-- **ABSORB: a claim's effect absorbs its blocks**: from memory and claims' states that represent a
configuration whose claim's blocks are at their first step, the claim's own state `l0 c` and no other
claim holding one of its blocks, the claim's effect, with the claim's state its steps' last and the
others kept, represents the builder with the claim's blocks absorbed in index order and the claim's
tasks done. -/
theorem merkle_absorb
    (hs : cx.SimulatesL (RepL cx p base uptr N cut d0 Arena Free Out OutFlags Loc) held cstep first)
    (hheld : MerkleHeldOk first held Loc) (l0 : Claim → L) (c : Claim) {d : DataMem}
    {ls : Claim → L} {x : Conf} (hR : RepL cx p base uptr N cut d0 Arena Free Out OutFlags Loc (d, ls) x)
    (hl : ls c = l0 c) (hfree : ∀ c', c' ≠ c → ∀ t ∈ Ctx.claimBlocks first c, ¬ held (ls c') t)
    (hfresh : ∀ β ∈ Ctx.claimBlocks first c, x.2 β = .start (β * 2 ^ cx.sh.b) (cx.rows β)) :
    RepL cx p base uptr N cut d0 Arena Free Out OutFlags Loc
      ((runSteps (Ctx.mStepsL cstep first c) (d, l0 c)).1,
        fun c' ↦ if c' = c then (runSteps (Ctx.mStepsL cstep first c) (d, l0 c)).2 else ls c')
      (absorbAll cx.π cx.sh.b cx.rows (Ctx.claimBlocks first c) x.1,
        fun t ↦ if t ∈ Ctx.claimBlocks first c then .done else x.2 t) := by
  have h := rep_claim hs hheld l0 c hR hl hfree
  rw [Ctx.runLabels_claim first c hfresh] at h
  exact h

/-- **ABSORB from a dispatch's start**: from memory that represents the builder `st` at the start with
the blocks `done` begun (`Ctx.pcsOf`), the claim's blocks inside the tree and not begun, the claim's
effect represents the builder with them absorbed at the start with them begun too. No claim holds a
block at its first step (`MerkleHeldOk`), so no other claim holds one of the claim's. -/
theorem merkle_absorb_done
    (hs : cx.SimulatesL (RepL cx p base uptr N cut d0 Arena Free Out OutFlags Loc) held cstep first)
    (hheld : MerkleHeldOk first held Loc) (l0 : Claim → L) (c : Claim) {d : DataMem}
    {ls : Claim → L} {st : Builder} {done : Nat → Bool}
    (hR : RepL cx p base uptr N cut d0 Arena Free Out OutFlags Loc (d, ls) (st, cx.pcsOf done))
    (hl : ls c = l0 c) (hnew : ∀ β ∈ Ctx.claimBlocks first c, β < cx.G0 ∧ done β = false) :
    RepL cx p base uptr N cut d0 Arena Free Out OutFlags Loc
      ((runSteps (Ctx.mStepsL cstep first c) (d, l0 c)).1,
        fun c' ↦ if c' = c then (runSteps (Ctx.mStepsL cstep first c) (d, l0 c)).2 else ls c')
      (absorbAll cx.π cx.sh.b cx.rows (Ctx.claimBlocks first c) st,
        cx.pcsOf fun t ↦ done t || decide (t ∈ Ctx.claimBlocks first c)) := by
  have hfresh : ∀ β ∈ Ctx.claimBlocks first c,
      cx.pcsOf done β = .start (β * 2 ^ cx.sh.b) (cx.rows β) := fun β hβ ↦ by
    obtain ⟨h1, h2⟩ := hnew β hβ
    simp [Ctx.pcsOf, h2, Nat.not_le.mpr h1]
  have hfree : ∀ c', c' ≠ c → ∀ t ∈ Ctx.claimBlocks first c, ¬ held (ls c') t :=
    fun c' _ t ht hh ↦ (hheld _ _ hR.2.2.2.2.1 c' t hh).2 _ _ (hfresh t ht)
  have h := merkle_absorb hs hheld l0 c hR hl hfree hfresh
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
