module

public import ProverAsm.Runtime.MerkleInst.Step

/-!
# The Merkle instance's steps keep memory mapped and touch one task

- `eff_kept`: a claim's effect keeps memory mapped (`EffKept`'s step);
- `eff_blocks`: a claim's effect is its one-block claims' effects in turn (`mStepsL_eff_blocks`, with
  `cstep_loc`: a step of task `t` reads and writes only the claim's entry for `t`);
- the nodes' writes (`putNodes_get_out`, `putNodes_get_node`) the simulation uses.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder LeanVM.Parameters
  LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash ProverAsm.Statement.Commit.X64

@[expose] public section

namespace MerkleInst

open Classical

/-! ## Writes of memory -/

section Mem

variable {cx : Ctx} {base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}

theorem putNodes_cons (d : DataMem) (x : Nat × Nat) (l : List (Nat × Nat)) :
    putNodes cx base N cut d (x :: l) = putNodes cx base N cut (putNode cx base N cut d x) l := rfl

/-- Writing nodes keeps the bytes off them. -/
theorem putNodes_get_out (l : List (Nat × Nat)) (q : BitVec 64)
    (hq : ∀ ji ∈ l, InTree N cut ji.1 ji.2 → ¬ InRange (nodeAddr base N cut ji.1 ji.2) 32 q) :
    ∀ d, (putNodes cx base N cut d l).get? q = d.get? q := by
  induction l with
  | nil => intro d; rfl
  | cons x l ih =>
    intro d
    rw [putNodes_cons, ih (fun ji h ↦ hq ji (List.mem_cons_of_mem _ h))]
    unfold putNode
    by_cases hx : InTree N cut x.1 x.2
    · have h : ¬ (q - nodeAddr base N cut x.1 x.2).toNat < 32 := hq x List.mem_cons_self hx
      rw [ite_eq_left hx, get?_writeBytes _ _ _ _ 32 (by decide), ite_eq_right h]
    · rw [ite_eq_right hx]

/-- A builder's byte off the nodes and counters: writing nodes keeps it. -/
theorem putNodes_get_outB (l : List (Nat × Nat)) {q : BitVec 64} (hq : ¬ InBuilder base uptr N cut q)
    (d : DataMem) : (putNodes cx base N cut d l).get? q = d.get? q :=
  putNodes_get_out l q (fun ji _ hin hr ↦ hq (.inl ⟨ji.1, ji.2, hin, hr⟩)) d

/-- **A node's bytes after writing nodes**: the specification's digest's if written, else kept. -/
theorem putNodes_get_node
    (hap : ∀ j i j' i', InTree N cut j i → InTree N cut j' i' → (j, i) ≠ (j', i') →
      ∀ k < 32, ¬ InRange (nodeAddr base N cut j' i') 32 (nodeAddr base N cut j i + BitVec.ofNat 64 k))
    {j i k : Nat} (hin : InTree N cut j i) (hk : k < 32) (l : List (Nat × Nat)) :
    ∀ d, (putNodes cx base N cut d l).get? (nodeAddr base N cut j i + BitVec.ofNat 64 k) =
      if (j, i) ∈ l then some (nodeByte cx j i k)
      else d.get? (nodeAddr base N cut j i + BitVec.ofNat 64 k) := by
  induction l with
  | nil => intro d; simp [putNodes]
  | cons x l ih =>
    intro d
    rw [putNodes_cons, ih]
    have hx : (putNode cx base N cut d x).get? (nodeAddr base N cut j i + BitVec.ofNat 64 k) =
        if x = (j, i) then some (nodeByte cx j i k)
        else d.get? (nodeAddr base N cut j i + BitVec.ofNat 64 k) := by
      unfold putNode
      by_cases hxe : x = (j, i)
      · subst hxe
        rw [ite_eq_left hin, get?_writeBytes _ _ _ _ 32 (by decide), off_sub _ (by omega),
          ite_eq_left hk, ite_eq_left rfl]
      · rw [ite_eq_right hxe]
        by_cases hxt : InTree N cut x.1 x.2
        · have h : ¬ (nodeAddr base N cut j i + BitVec.ofNat 64 k -
              nodeAddr base N cut x.1 x.2).toNat < 32 :=
            hap j i x.1 x.2 hin hxt (fun e ↦ hxe (by rw [e])) k hk
          rw [ite_eq_left hxt, get?_writeBytes _ _ _ _ 32 (by decide), ite_eq_right h]
        · rw [ite_eq_right hxt]
    rw [hx]
    by_cases hm : (j, i) ∈ l
    · simp [hm]
    · by_cases hxe : x = (j, i)
      · subst hxe; simp [hm]
      · have h' : ¬ (j, i) = x := fun e ↦ hxe e.symm
        simp [hm, hxe, h']

theorem kept_trans {a b c : DataMem} (h1 : Kept a b) (h2 : Kept b c) : Kept a c :=
  fun q h ↦ h2 q (h1 q h)

theorem kept_refl (a : DataMem) : Kept a a := fun _ h ↦ h

theorem kept_putNodes (l : List (Nat × Nat)) : ∀ d, Kept d (putNodes cx base N cut d l) := by
  induction l with
  | nil => intro d; exact kept_refl d
  | cons x l ih =>
    intro d
    rw [putNodes_cons]
    refine kept_trans ?_ (ih _)
    unfold putNode
    split
    · exact kept_writeBytes _ _ _ _
    · exact kept_refl d

theorem kept_memStep (pc : AbsorbPc) (d : DataMem) : Kept d (memStep cx base uptr N cut pc d).1 := by
  match pc with
  | .start _ _ => exact kept_refl d
  | .claimed _ _ => exact kept_putNodes _ d
  | .node 0 _ _ _ => exact kept_refl d
  | .node (_ + 1) _ _ _ => exact kept_putNodes _ d
  | .arrive _ _ _ _ =>
    simp only [memStep]
    split <;> first | exact kept_writeBytes _ _ _ _ | exact kept_refl d
  | .done => exact kept_refl d

theorem memStep_not_start (pc : AbsorbPc) (d : DataMem) :
    ¬ AtStart (memStep cx base uptr N cut pc d).2 := by
  rintro ⟨f, r, h⟩
  revert h
  match pc with
  | .start _ _ => simp [memStep]
  | .claimed _ _ => simp only [memStep]; split <;> simp
  | .node 0 _ _ _ => simp [memStep]
  | .node (_ + 1) _ _ _ => simp only [memStep]; split <;> simp
  | .arrive _ _ _ _ => simp only [memStep]; split <;> simp
  | .done => simp [memStep]

end Mem

theorem kept_claimMem (cx : Ctx) (p : BitVec 64) (fa : DataMem → BitVec 64) (d : DataMem) (t : Nat) :
    Kept d (claimMem cx p fa d t) := by
  unfold claimMem setFlag
  refine kept_trans ?_ (kept_writeBytes _ _ _ _)
  split
  · exact kept_refl d
  · unfold initFlags
    exact kept_trans (kept_trans (kept_trans (kept_writeBytes _ _ _ _) (kept_writeBytes _ _ _ _))
      (kept_writeBytes _ _ _ _)) (kept_writeBytes _ _ _ _)

/-- **A claim's step keeps memory mapped** (`EffKept`'s step). -/
theorem cstep_kept (cx : Ctx) (p base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat)
    (Arena : BitVec 64 → Prop) (fa : DataMem → BitVec 64) (c : Claim) (t : Nat) (s : DataMem × MLoc) :
    Kept s.1 (cstep cx p base uptr N cut Arena fa c t s).1 := by
  unfold cstep
  split
  · exact kept_memStep _ _
  · split
    · exact kept_refl _
    · exact kept_trans (kept_claimMem cx p fa s.1 t) (kept_memStep _ _)

/-- A claim's steps keep memory mapped. -/
theorem runSteps_kept (cx : Ctx) (p base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat)
    (Arena : BitVec 64 → Prop) (fa : DataMem → BitVec 64) (c : Claim) :
    ∀ (ts : List Nat) (s : DataMem × MLoc),
      Kept s.1 (runSteps (ts.map (cstep cx p base uptr N cut Arena fa c)) s).1
  | [], s => kept_refl s.1
  | t :: ts, s => kept_trans (cstep_kept cx p base uptr N cut Arena fa c t s) (runSteps_kept cx p base uptr N cut Arena fa c ts _)

/-- **A claim's effect keeps memory mapped.** -/
theorem eff_kept (cx : Ctx) (p base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat)
    (Arena : BitVec 64 → Prop) (fa : DataMem → BitVec 64) (first : Nat) (c : Claim) (d : DataMem) :
    Kept d (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena fa) first c) (d, l0 c)).1 :=
  runSteps_kept cx p base uptr N cut Arena fa c _ (d, l0 c)

/-- A claim's step does not depend on the claim. -/
theorem cstep_indep (cx : Ctx) (p base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat)
    (Arena : BitVec 64 → Prop) (fa : DataMem → BitVec 64) (c : Claim) (t : Nat) :
    cstep cx p base uptr N cut Arena fa c t = cstep cx p base uptr N cut Arena fa ⟨0, 0, 0⟩ t := rfl

/-- **A claim's step of task `t` reads and writes only its state's entry for `t`.** -/
theorem cstep_loc (cx : Ctx) (p base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat)
    (Arena : BitVec 64 → Prop) (fa : DataMem → BitVec 64) (t : Nat) (d : DataMem) (l l' : MLoc) (h : l t = l' t) :
    (cstep cx p base uptr N cut Arena fa ⟨0, 0, 0⟩ t (d, l)).1 =
        (cstep cx p base uptr N cut Arena fa ⟨0, 0, 0⟩ t (d, l')).1 ∧
      (cstep cx p base uptr N cut Arena fa ⟨0, 0, 0⟩ t (d, l)).2 =
        setLoc l t ((cstep cx p base uptr N cut Arena fa ⟨0, 0, 0⟩ t (d, l')).2 t) := by
  unfold cstep
  simp only
  rw [← h]
  cases hl : l t with
  | some pc => simp
  | none =>
    simp only
    split
    · exact ⟨rfl, by show l = setLoc l t (l' t); rw [← h, setLoc_self]⟩
    · simp

/-- **The instance's claims' effect is its one-block claims' effects in turn.** -/
theorem eff_blocks (cx : Ctx) (p base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat)
    (Arena : BitVec 64 → Prop) (fa : DataMem → BitVec 64) (first : Nat) (c : Claim) (d : DataMem) :
    (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena fa) first c) (d, l0 c)).1 =
      (claimTasks c).foldl (fun d i ↦
        (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena fa) first ⟨i, i + 1, c.worker⟩)
          (d, l0 ⟨i, i + 1, c.worker⟩)).1) d :=
  mStepsL_eff_blocks (cstep_indep cx p base uptr N cut Arena fa) (cstep_loc cx p base uptr N cut Arena fa) first c d

end MerkleInst

end

end ProverAsm.Runtime
