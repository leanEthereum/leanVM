module

public import ProverAsm.Model.Execute.Machine

/-!
# What the interpreter over a machine keeps

The interpreter (`ProverAsm.Model.Execute.Machine`) changes its machine only through the
operations of `Machine`, composed in the state monad `MachineM`. So a property of the machine that
every operation keeps, a successful one where it can fail (`Preserves`), is kept by every
computation of the interpreter (`PresS`), which the tactic `pres` shows by the computation's
structure; in particular by a pass of the loop (`walkStepM_pres`).
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover Machine

@[expose] public section

variable {M : Type}

/-- The computation `x` keeps `P` where it succeeds. -/
def PresS {α : Type} (P : M → Prop) (x : MachineM M α) : Prop :=
  ∀ m a m', P m → x m = .ok (a, m') → P m'

namespace PresS

variable {P : M → Prop} {α β : Type}

theorem pure (a : α) : PresS P (Pure.pure a : MachineM M α) := by
  intro m _ m' hm h; cases h; exact hm

theorem throw (e : Fault) : PresS P (MonadExcept.throw e : MachineM M α) := by
  intro _ _ _ _ h; cases h

theorem lift (x : Except Fault α) : PresS P (MonadLiftT.monadLift x : MachineM M α) := by
  intro m a m' hm h
  cases x with
  | error => cases h
  | ok => cases h; exact hm

theorem bind {x : MachineM M α} {f : α → MachineM M β} (hx : PresS P x)
    (hf : ∀ a, PresS P (f a)) : PresS P (x >>= f) := by
  intro m b m' hm h
  rw [MachineM.bind_apply] at h
  cases hxm : x m with
  | error => rw [hxm] at h; cases h
  | ok p => rw [hxm] at h; exact hf p.1 p.2 b m' (hx m p.1 p.2 hm hxm) h

theorem map {f : α → β} {x : MachineM M α} (hx : PresS P x) : PresS P (f <$> x) := by
  intro m b m' hm h
  rw [MachineM.map_apply] at h
  cases hxm : x m with
  | error => rw [hxm] at h; cases h
  | ok p => rw [hxm] at h; cases h; exact hx m p.1 p.2 hm hxm

theorem discard {x : MachineM M α} (hx : PresS P x) : PresS P (Functor.discard x) := by
  intro m b m' hm h
  rw [MachineM.discard_apply] at h
  cases hxm : x m with
  | error => rw [hxm] at h; cases h
  | ok p => rw [hxm] at h; cases h; exact hx m p.1 p.2 hm hxm

theorem forM {γ : Type} {f : γ → MachineM M PUnit} (hf : ∀ a, PresS P (f a)) :
    ∀ l : List γ, PresS P (l.forM f)
  | [] => pure _
  | a :: l => bind (hf a) fun _ ↦ forM hf l

theorem foldlM {γ : Type} {f : β → γ → MachineM M β} (hf : ∀ b a, PresS P (f b a)) :
    ∀ (l : List γ) (b : β), PresS P (l.foldlM f b)
  | [], b => pure b
  | a :: l, b => bind (hf b a) fun b' ↦ foldlM hf l b'

theorem mapM {γ : Type} {f : γ → MachineM M β} (hf : ∀ a, PresS P (f a)) :
    ∀ l : List γ, PresS P (l.mapM f)
  | [] => by
    intro m a m' hm h
    exact pure (P := P) ([] : List β) m a m' hm h
  | a :: l => by
    rw [List.mapM_cons]
    exact bind (hf a) fun b ↦ bind (mapM hf l) fun bs ↦ pure _

end PresS

variable [Machine M]

/-- `P` is kept by every operation of the machine, by a failing one where it succeeds. -/
structure Preserves (P : M → Prop) : Prop where
  ensure : ∀ m c, P m → P (Machine.ensure m c)
  written : ∀ m c, P m → P (Machine.written m c).2
  get : ∀ m c, P m → P (Machine.get m c).2
  read : ∀ m c, P m → P (Machine.read m c).2.2
  put : ∀ m c v m', P m → Machine.put m c v = .ok m' → P m'
  bump : ∀ m c, P m → P (Machine.bump m c).2
  derefCell : ∀ m a b m', P m → Machine.derefCell m a b = .ok m' → P m'
  row : ∀ m t, P m → P (Machine.row m t)
  gNote : ∀ m k, P m → P (Machine.gNote m k)
  gGrow : ∀ m k, P m → P (Machine.gGrow m k)
  gPow : ∀ m k, P m → P (Machine.gPow m k).2
  gLogBelow : ∀ m x b, P m → P (Machine.gLogBelow m x b).2

namespace PresS

variable {P : M → Prop}

omit [Machine M] in
/-- A primitive's step, as `Prod.snd` of its result. -/
private theorem snd_eq {α : Type} {m' : M} {a : α} {p : α × M}
    (h : (Except.ok p : Except Fault _) = .ok (a, m')) : m' = p.2 :=
  (congrArg Prod.snd (Except.ok.inj h)).symm

section Ops

variable (hP : Preserves P)
include hP

theorem ensureS (c : Nat) : PresS P (ensureS c : MachineM M Unit) := by
  intro m _ m' hm h; rw [snd_eq h]; exact hP.ensure m c hm
theorem writtenS (c : Nat) : PresS P (writtenS c : MachineM M Bool) := by
  intro m _ m' hm h; rw [snd_eq h]; exact hP.written m c hm
theorem getS (c : Nat) : PresS P (getS c : MachineM M E) := by
  intro m _ m' hm h; rw [snd_eq h]; exact hP.get m c hm
theorem readS (c : Nat) : PresS P (readS c : MachineM M E) := by
  intro m _ m' hm h; rw [snd_eq h]; exact hP.read m c hm
theorem putS (c : Nat) (v : E) : PresS P (putS c v : MachineM M Unit) := by
  intro m _ m' hm h
  simp only [Machine.putS] at h
  rcases hp : Machine.put m c v with _ | m1
  · rw [hp] at h; cases h
  · rw [hp] at h; rw [snd_eq h]; exact hP.put m c v m1 hm hp
theorem bumpS (c : Nat) : PresS P (bumpS c : MachineM M Unit) := by
  intro m _ m' hm h; rw [snd_eq h]; exact hP.bump m c hm
theorem derefCellS (a b : Nat) : PresS P (derefCellS a b : MachineM M Unit) := by
  intro m _ m' hm h
  simp only [Machine.derefCellS] at h
  rcases hp : Machine.derefCell m a b with _ | m1
  · rw [hp] at h; cases h
  · rw [hp] at h; rw [snd_eq h]; exact hP.derefCell m a b m1 hm hp
theorem rowS (t : Nat) : PresS P (rowS t : MachineM M Unit) := by
  intro m _ m' hm h; rw [snd_eq h]; exact hP.row m t hm
theorem gNoteS (k : Nat) : PresS P (gNoteS k : MachineM M Unit) := by
  intro m _ m' hm h; rw [snd_eq h]; exact hP.gNote m k hm
theorem gGrowS (k : Nat) : PresS P (gGrowS k : MachineM M Unit) := by
  intro m _ m' hm h; rw [snd_eq h]; exact hP.gGrow m k hm
theorem gPowS (k : Nat) : PresS P (gPowS k : MachineM M K) := by
  intro m _ m' hm h; rw [snd_eq h]; exact hP.gPow m k hm
theorem gNotePowS (k : Nat) : PresS P (gNotePowS k : MachineM M K) := by
  intro m _ m' hm h; rw [snd_eq h]; exact hP.gPow _ k (hP.gNote m k hm)
theorem gGrowPowS (k : Nat) : PresS P (gGrowPowS k : MachineM M K) := by
  intro m _ m' hm h; rw [snd_eq h]; exact hP.gPow _ k (hP.gGrow m k hm)
theorem gLogBelowS (x : K) (b : Nat) : PresS P (gLogBelowS x b : MachineM M (Option Nat)) := by
  intro m _ m' hm h; rw [snd_eq h]; exact hP.gLogBelow m x b hm

end Ops

end PresS

section Lemmas

variable {P : M → Prop} (hP : Preserves P)
include hP

/-- One step of `pres`: a primitive, a combinator, or a split. -/
local syntax "pres_step" : tactic

set_option hygiene false in
local macro_rules | `(tactic| pres_step) => `(tactic| first
  | split
  | dsimp only
  | with_reducible exact PresS.pure _ | with_reducible exact PresS.throw _
  | with_reducible exact PresS.lift _
  | with_reducible exact PresS.ensureS hP _ | with_reducible exact PresS.writtenS hP _
  | with_reducible exact PresS.getS hP _ | with_reducible exact PresS.readS hP _
  | with_reducible exact PresS.putS hP _ _ | with_reducible exact PresS.bumpS hP _
  | with_reducible exact PresS.derefCellS hP _ _ | with_reducible exact PresS.rowS hP _
  | with_reducible exact PresS.gNoteS hP _ | with_reducible exact PresS.gGrowS hP _
  | with_reducible exact PresS.gNotePowS hP _ | with_reducible exact PresS.gGrowPowS hP _
  | with_reducible exact PresS.gPowS hP _ | with_reducible exact PresS.gLogBelowS hP _ _
  | with_reducible refine PresS.bind ?_ fun _ ↦ ?_ | with_reducible refine PresS.map ?_
  | with_reducible refine PresS.discard ?_
  | with_reducible refine PresS.forM (fun _ ↦ ?_) _
  | with_reducible refine PresS.foldlM (fun _ _ ↦ ?_) _ _
  | with_reducible refine PresS.mapM (fun _ ↦ ?_) _)

/-- Close a goal `PresS P x` by `x`'s structure. -/
local macro "pres" : tactic => `(tactic| repeat' pres_step)

theorem putCountedS_pres (c : Nat) (v : E) : PresS P (putCountedS c v : MachineM M Unit) := by
  unfold putCountedS; pres

theorem gLogOrS_pres (x : K) (b : Nat) (f : Fault) : PresS P (gLogOrS x b f : MachineM M Nat) := by
  unfold gLogOrS; pres

set_option hygiene false in
local macro_rules | `(tactic| pres_step) => `(tactic| first
  | with_reducible exact putCountedS_pres hP _ _ | with_reducible exact gLogOrS_pres hP _ _ _)

theorem heapBaseS_pres (c : Nat) : PresS P (heapBaseS c : MachineM M Nat) := by
  unfold heapBaseS; pres

set_option hygiene false in
local macro_rules | `(tactic| pres_step) => `(tactic| with_reducible exact heapBaseS_pres hP _)

theorem bitsBaseS_pres (fp : Nat) (d : Exec.BitsDest) (len : Nat) :
    PresS P (bitsBaseS fp d len : MachineM M Nat) := by
  unfold bitsBaseS; pres

theorem putRunS_pres (b : Nat) (vs : List E) : PresS P (putRunS b vs : MachineM M Unit) := by
  unfold putRunS; pres

theorem putEachS_pres (b n : Nat) (f : Nat → E) : PresS P (putEachS b n f : MachineM M Unit) := by
  unfold putEachS; pres

theorem allocateS_pres (r : Run) (ptr size : Nat) :
    PresS P (allocateS r ptr size : MachineM M Run) := by
  unfold allocateS; pres

theorem log2CeilWordS_pres (b nbits : Nat) : PresS P (log2CeilWordS b nbits : MachineM M Nat) := by
  unfold log2CeilWordS; pres

set_option hygiene false in
local macro_rules | `(tactic| pres_step) => `(tactic| first
  | with_reducible exact bitsBaseS_pres hP _ _ _ | with_reducible exact putRunS_pres hP _ _
  | with_reducible exact putEachS_pres hP _ _ _ | with_reducible exact allocateS_pres hP _ _ _
  | with_reducible exact log2CeilWordS_pres hP _ _)

theorem runHintS_pres (r : Run) (h : RHint) (sid : Nat) :
    PresS P (runHintS r h sid : MachineM M Run) := by
  unfold runHintS; cases h <;> pres

theorem runArithS_pres (isXor : Bool) (r : Run) (a b c : Nat) :
    PresS P (runArithS isXor r a b c : MachineM M Run) := by
  unfold runArithS; pres

theorem keccakReadsS_pres : ∀ cs : List Nat, PresS P (keccakReadsS cs : MachineM M (List (K × K)))
  | [] => PresS.pure _
  | c :: cs => by
    unfold keccakReadsS
    have ih := keccakReadsS_pres cs
    repeat' (first | with_reducible exact ih | pres_step)

theorem keccakWriteS_pres (base : Nat) (flags : KeccakFlags) (output : KeccakState) :
    PresS P (keccakWriteS base flags output : MachineM M Unit) := by
  unfold keccakWriteS; pres

set_option hygiene false in
local macro_rules | `(tactic| pres_step) => `(tactic| first
  | with_reducible exact runHintS_pres hP _ _ _
  | with_reducible exact runArithS_pres hP _ _ _ _ _
  | with_reducible exact keccakReadsS_pres hP _ | with_reducible exact keccakWriteS_pres hP _ _ _)

theorem runOpS_pres (plan : Plan) (ks : Array KeccakState) (r : Run) (op : Op) :
    PresS P (runOpS plan ks r op : MachineM M (Run × Array KeccakState)) := by
  unfold runOpS; cases op <;> pres

theorem stepAtS_pres (plan : Plan) (ks : Array KeccakState) (r : Run) :
    PresS P (stepAtS plan ks r : MachineM M (Run × Array KeccakState)) := by
  unfold stepAtS
  refine PresS.bind (PresS.foldlM (fun _ _ ↦ runHintS_pres hP _ _ _) _ _) fun _ ↦ ?_
  exact PresS.bind (PresS.gGrowS hP _) fun _ ↦ runOpS_pres hP _ _ _ _

/-- **A pass of the loop keeps what every operation keeps.** -/
theorem walkStepM_pres {plan : Plan} {ks : Array KeccakState} {m : M} {r : Run}
    {y : M × Run × Array KeccakState} (hm : P m) (hy : walkStepM plan ks m r = .ok y) :
    P y.1 := by
  unfold walkStepM at hy
  split at hy
  · cases hy
  · split at hy
    · cases hy
    · rename_i r' ks' m' heq
      cases hy
      exact stepAtS_pres hP plan ks r m _ m' hm heq

end Lemmas

end

end ProverAsm.Model.Execute
