/-
  LeanVM.Guest.Memory.CountFast

  The count families' walks as the kernel evaluates them in fewer steps (`kernel_copy`), each equal to its original.
-/

module

public import LeanVM.Guest.CoreMode.Fam.LoopIdx
public import LeanVM.Guest.ListK
import LeanVM.Guest.CheckFast
meta import LeanVM.Guest.KernelCopy
public import LeanVM.Guest.Memory.LoopsFast

/-!
# The count families' walks, for the kernel

`Memory/GuestCnt` and `Memory/GuestWords` (`scripts/count/gen.py`) decide a range's checks (`Res.chkVT`, `Res.chkST`
over `walkOk`) and a cut's run (`runS` of `Res.stepVK` or `Res.stepSK`) on their copies (`kernel_copy`,
`LeanVM.Guest.KernelCopy`), each equal to its original (`Res.chkVT.kc_eq`, `runS.kc_eq`, …).

## A block's atoms, a step each

In `Res.blockRVK` and `Res.blockRK` a statement gives its bound and the constants after it, and the block adds that
bound to the rest's (`consK`). Most statements are atoms, whose bound is zero: the vector family's always
(`envAtom`), the scalar family's but for a product, an allocation and a hint (`atomRC`). Adding the zero costs the
kernel a dozen steps per atom. `blockRVC` and `blockRC` walk a block with each statement's bound added to the rest's
`k` by the statement itself (`stmtRVC s k ρ` is `consK AccV.addK (Res.stmtRVK s ρ) k`, `stmtRVC_eq_all`), so that an
atom of zero bound hands `k` its constants in one step. `stmtRVF` and `stmtRF` are `Res.stmtRVK` and `Res.stmtRK`
with their blocks walked so (`stmtRVF_eq`, `stmtRF_eq`); the copies read them (`kernel_copy … replace`).
-/

namespace LeanVM.Guest.Memory

open LeanVM.Core.Memory LeanVM.Parameters LeanVM.Semantics LeanVM.Core

@[expose] public section

/-! ## The vector family -/

section Vec

variable (cert : FnId → CertV) (ks : List (V × ℕ)) (ps : List V) (self : FnId)

/-- `Res.stmtRVK`'s arms. -/
noncomputable def armsRVK : List (List Stmt) → Env × BEnv → Option AccV :=
  @Stmt.rec_2 (fun _ => Env × BEnv → Option (AccV × Option (Env × BEnv))) (fun _ => Env × BEnv → Option AccV)
    (fun _ => Env × BEnv → Option AccV)
    (fun a ρ => some (AccV.zero, some (envAtom ks ρ a)))
    (fun _ _ _ hz hn ρ => Option.rec none (fun r => some (r, some ρ)) (Option.maxAccVK (hz ρ) (hn ρ)))
    (fun _ _ ha ρ => Option.rec none (fun r => some (r, some ρ)) (ha ρ))
    (fun g args _ ρ => Option.rec none (fun r => some (r, some ρ)) (siteBV cert ρ.1 ps g args))
    (fun c g args ρ => if g = self then none
      else Option.rec none (fun r => some (r, some ρ)) (Option.addAccV (siteBVC cert ρ ps c g args) (some AccV.zero)))
    (fun _ gs args _ ρ =>
      Option.rec none (fun r => some (r, some ρ)) (maxBV (fun g => siteBV cert ρ.1 ps g args) gs))
    (fun _ _ => some (AccV.zero, none))
    (fun _ => some AccV.zero)
    (fun _ _ hs hss ρ => consK AccV.addK (hs ρ) hss)
    (fun _ => some AccV.zero)
    (fun _ _ ha has ρ => Option.maxAccVK (ha ρ) (has ρ))

set_option hygiene false in
/-- `Res.stmtRVK`'s steps, each statement's bound added to the rest's `k`, by the recursor `r`. -/
local macro "vecC% " r:ident : term => `(
  @$r (fun _ => (Env × BEnv → Option AccV) → Env × BEnv → Option AccV) (fun _ => Env × BEnv → Option AccV)
    (fun _ => Env × BEnv → Option AccV)
    (fun a k ρ => k (envAtom ks ρ a))
    (fun _ _ _ hz hn k ρ =>
      consK AccV.addK (Option.rec none (fun r => some (r, some ρ)) (Option.maxAccVK (hz ρ) (hn ρ))) k)
    (fun _ _ ha k ρ => consK AccV.addK (Option.rec none (fun r => some (r, some ρ)) (ha ρ)) k)
    (fun g args _ k ρ =>
      consK AccV.addK (Option.rec none (fun r => some (r, some ρ)) (siteBV cert ρ.1 ps g args)) k)
    (fun c g args k ρ => consK AccV.addK (if g = self then none else Option.rec none (fun r => some (r, some ρ))
      (Option.addAccV (siteBVC cert ρ ps c g args) (some AccV.zero))) k)
    (fun _ gs args _ k ρ => consK AccV.addK
      (Option.rec none (fun r => some (r, some ρ)) (maxBV (fun g => siteBV cert ρ.1 ps g args) gs)) k)
    (fun _ _ _ => some AccV.zero)
    (fun _ => some AccV.zero)
    (fun _ _ hs hss ρ => hs hss ρ)
    (fun _ => some AccV.zero)
    (fun _ _ ha has ρ => Option.maxAccVK (ha ρ) (has ρ)))

/-- **A statement's bound added to the rest's** `k` (`stmtRVC_eq_all`): an atom hands `k` its constants. -/
noncomputable def stmtRVC : Stmt → (Env × BEnv → Option AccV) → Env × BEnv → Option AccV := vecC% Stmt.rec

/-- `stmtRVC`'s blocks (`blockRVC_eq`). -/
noncomputable def blockRVC : List Stmt → Env × BEnv → Option AccV := vecC% Stmt.rec_1

/-- `stmtRVC`'s arms. -/
noncomputable def armsRVC : List (List Stmt) → Env × BEnv → Option AccV := vecC% Stmt.rec_2

/-- **`Res.stmtRVK`, its blocks walked by `blockRVC`** (`stmtRVF_eq`). -/
noncomputable def stmtRVF : Stmt → Env × BEnv → Option (AccV × Option (Env × BEnv)) :=
  @Stmt.rec (fun _ => Env × BEnv → Option (AccV × Option (Env × BEnv))) (fun _ => Unit) (fun _ => Unit)
    (fun a ρ => some (AccV.zero, some (envAtom ks ρ a)))
    (fun _ z n _ _ ρ => Option.rec none (fun r => some (r, some ρ))
      (Option.maxAccVK (blockRVC cert ks ps self z ρ) (blockRVC cert ks ps self n ρ)))
    (fun _ arms _ ρ => Option.rec none (fun r => some (r, some ρ)) (armsRVC cert ks ps self arms ρ))
    (fun g args _ ρ => Option.rec none (fun r => some (r, some ρ)) (siteBV cert ρ.1 ps g args))
    (fun c g args ρ => if g = self then none
      else Option.rec none (fun r => some (r, some ρ)) (Option.addAccV (siteBVC cert ρ ps c g args) (some AccV.zero)))
    (fun _ gs args _ ρ =>
      Option.rec none (fun r => some (r, some ρ)) (maxBV (fun g => siteBV cert ρ.1 ps g args) gs))
    (fun _ _ => some (AccV.zero, none))
    () (fun _ _ _ _ => ()) () (fun _ _ _ _ => ())

theorem consK_zeroV (ρ : Env × BEnv) (k : Env × BEnv → Option AccV) :
    consK AccV.addK (some (AccV.zero, some ρ)) k = k ρ := by
  show Option.rec none (fun b => some (AccV.addK AccV.zero b)) (k ρ) = k ρ
  cases k ρ with
  | none => rfl
  | some b => obtain ⟨⟨c, cs⟩, p⟩ := b; rfl

theorem stmtRVC_eq_all :
    (∀ s k ρ, stmtRVC cert ks ps self s k ρ = consK AccV.addK (Res.stmtRVK cert ks ps self s ρ) k) ∧
    (∀ l ρ, blockRVC cert ks ps self l ρ = Res.blockRVK cert ks ps self l ρ) ∧
    (∀ as ρ, armsRVC cert ks ps self as ρ = armsRVK cert ks ps self as ρ) := by
  let M1 (s : Stmt) : Prop :=
    ∀ k ρ, stmtRVC cert ks ps self s k ρ = consK AccV.addK (Res.stmtRVK cert ks ps self s ρ) k
  let M2 (l : List Stmt) : Prop := ∀ ρ, blockRVC cert ks ps self l ρ = Res.blockRVK cert ks ps self l ρ
  let M3 (as : List (List Stmt)) : Prop := ∀ ρ, armsRVC cert ks ps self as ρ = armsRVK cert ks ps self as ρ
  have hatom (a : Atom) : M1 (.atom a) := fun k ρ => (consK_zeroV _ k).symm
  have hite (c : V) (z n : List Stmt) (hz : M2 z) (hn : M2 n) : M1 (.ite c z n) := fun k ρ => by
    show consK AccV.addK (Option.rec none (fun r => some (r, some ρ))
        (Option.maxAccVK (blockRVC cert ks ps self z ρ) (blockRVC cert ks ps self n ρ))) k = consK AccV.addK
      (Option.rec none (fun r => some (r, some ρ))
        (Option.maxAccVK (Res.blockRVK cert ks ps self z ρ) (Res.blockRVK cert ks ps self n ρ))) k
    rw [hz, hn]
  have hmatch (x : V) (arms : List (List Stmt)) (ha : M3 arms) : M1 (.match_ x arms) := fun k ρ => by
    show consK AccV.addK (Option.rec none (fun r => some (r, some ρ)) (armsRVC cert ks ps self arms ρ)) k =
      consK AccV.addK (Option.rec none (fun r => some (r, some ρ)) (armsRVK cert ks ps self arms ρ)) k
    rw [ha]
  have hcons (s : Stmt) (ss : List Stmt) (hs : M1 s) (hss : M2 ss) : M2 (s :: ss) := fun ρ => by
    show stmtRVC cert ks ps self s (blockRVC cert ks ps self ss) ρ =
      consK AccV.addK (Res.stmtRVK cert ks ps self s ρ) (Res.blockRVK cert ks ps self ss)
    rw [hs, funext hss]
  have harms (a : List Stmt) (as : List (List Stmt)) (ha : M2 a) (has : M3 as) : M3 (a :: as) := fun ρ => by
    show Option.maxAccVK (blockRVC cert ks ps self a ρ) (armsRVC cert ks ps self as ρ) =
      Option.maxAccVK (Res.blockRVK cert ks ps self a ρ) (armsRVK cert ks ps self as ρ)
    rw [ha, has]
  exact ⟨fun s => Stmt.rec (motive_1 := M1) (motive_2 := M2) (motive_3 := M3) hatom hite hmatch
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) hcons
      (fun _ => rfl) harms s,
    fun l => Stmt.rec_1 (motive_1 := M1) (motive_2 := M2) (motive_3 := M3) hatom hite hmatch
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) hcons
      (fun _ => rfl) harms l,
    fun as => Stmt.rec_2 (motive_1 := M1) (motive_2 := M2) (motive_3 := M3) hatom hite hmatch
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) hcons
      (fun _ => rfl) harms as⟩

/-- A loop helper's walk (`Res.runBK` of `guardRet` of `Res.stmtRVK`, `runRVC_eq`): each top-level statement without
`ret` adds its bound to the rest's. -/
noncomputable def runRVC (l : List Stmt) : Env × BEnv → Option AccV :=
  List.rec (motive := fun _ => Env × BEnv → Option AccV) (fun _ => some AccV.zero)
    (fun s _ ih ρ => Bool.rec none (stmtRVC cert ks ps self s ih ρ) (noRetR s)) l

theorem runRVC_eq (l : List Stmt) (ρ : Env × BEnv) :
    runRVC cert ks ps self l ρ = Res.runBK AccV.addK AccV.zero (guardRet (Res.stmtRVK cert ks ps self)) l ρ := by
  induction l generalizing ρ with
  | nil => rfl
  | cons s ss ih =>
    show Bool.rec none (stmtRVC cert ks ps self s (runRVC cert ks ps self ss) ρ) (noRetR s) =
      consK AccV.addK (guardRet (Res.stmtRVK cert ks ps self) s ρ)
        (Res.runBK AccV.addK AccV.zero (guardRet (Res.stmtRVK cert ks ps self)) ss)
    rw [(stmtRVC_eq_all cert ks ps self).1, funext ih, guardRet]
    cases noRetR s <;> rfl

end Vec

theorem blockRVC_eq : @blockRVC = @Res.blockRVK := by
  funext cert ks ps self l ρ; exact (stmtRVC_eq_all cert ks ps self).2.1 l ρ

theorem stmtRVF_eq : @stmtRVF = @Res.stmtRVK := by
  funext cert ks ps self s ρ
  have h := stmtRVC_eq_all cert ks ps self
  cases s with
  | ite c z n =>
    show Option.rec (motive := fun _ => Option (AccV × Option (Env × BEnv))) none (fun r => some (r, some ρ))
        (Option.maxAccVK (blockRVC cert ks ps self z ρ) (blockRVC cert ks ps self n ρ)) =
      Option.rec none (fun r => some (r, some ρ))
        (Option.maxAccVK (Res.blockRVK cert ks ps self z ρ) (Res.blockRVK cert ks ps self n ρ))
    rw [h.2.1, h.2.1]
  | match_ x arms =>
    show Option.rec (motive := fun _ => Option (AccV × Option (Env × BEnv))) none (fun r => some (r, some ρ))
        (armsRVC cert ks ps self arms ρ) =
      Option.rec none (fun r => some (r, some ρ)) (armsRVK cert ks ps self arms ρ)
    rw [h.2.2]
  | _ => rfl

/-! ## The scalar family -/

/-- The constants after an atom of bound `Acc.zero` (`atomConst`, `atomCopy`). -/
def envOf (o : Option (Acc × (Env × BEnv))) (ρ : Env × BEnv) : Env × BEnv := Option.rec ρ (fun q => q.2) o

theorem atomConst_zero (ks : List (V × ℕ)) (ρ : Env × BEnv) (v : V) (w : E) :
    atomConst ks ρ v w = some (Acc.zero, envOf (atomConst ks ρ v w) ρ) := by
  unfold atomConst; split
  · split <;> rfl
  · rfl

theorem atomCopy_zero (ps : List V) (ρ : Env × BEnv) (d s : V) :
    atomCopy ps ρ d s = some (Acc.zero, envOf (atomCopy ps ρ d s) ρ) := by
  unfold atomCopy; split <;> rfl

/-- **An atom's bound added to the rest's** `k` (`atomRC_eq`): a constant, a copy, a sum and an atom of no bound hand
`k` their constants. -/
noncomputable def atomRC (α : Bool) (ks : List (V × ℕ)) (ps : List V) (a : Atom) (k : Env × BEnv → Option Acc)
    (ρ : Env × BEnv) : Option Acc :=
  Atom.rec (motive := fun _ => Option Acc)
    (fun v w => k (envOf (atomConst ks ρ v w) ρ))
    (fun d x y => k (guardAtom ks ρ d x y))
    (fun d x y => consK Acc.addK (Option.rec none (fun q => some (q.1, some q.2)) (atomMul α ks ps ρ d x y)) k)
    (fun d s => k (envOf (atomCopy ps ρ d s) ρ))
    (fun _ _ _ => k ρ) (fun _ _ => k ρ) (fun _ _ _ => k ρ) (fun _ _ _ _ _ => k ρ) (fun _ _ => k ρ)
    (fun _ _ _ => k ρ) (fun _ _ => k ρ)
    (fun h => consK Acc.addK (Option.rec none (fun q => some (q.1, some q.2)) (atomB α ks ps ρ (.hint h))) k)
    (fun _ _ => k ρ) a

theorem consK_zero (ρ : Env × BEnv) (k : Env × BEnv → Option Acc) :
    consK Acc.addK (some (Acc.zero, some ρ)) k = k ρ := by
  show Option.rec none (fun b => some (Acc.addK Acc.zero b)) (k ρ) = k ρ
  cases k ρ with
  | none => rfl
  | some b =>
    obtain ⟨⟨c, cs⟩, p⟩ := b
    show some ((⟨Nat.add 0 c, cs⟩, p) : Acc) = _
    rw [Nat.add_eq, Nat.zero_add]

theorem atomRC_eq (α : Bool) (ks : List (V × ℕ)) (ps : List V) (a : Atom) (k : Env × BEnv → Option Acc)
    (ρ : Env × BEnv) :
    atomRC α ks ps a k ρ =
      consK Acc.addK (Option.rec none (fun q => some (q.1, some q.2)) (atomB α ks ps ρ a)) k := by
  cases a with
  | const v w =>
    show k (envOf (atomConst ks ρ v w) ρ) =
      consK Acc.addK (Option.rec none (fun q => some (q.1, some q.2)) (atomConst ks ρ v w)) k
    conv => rhs; rw [atomConst_zero]
    exact (consK_zero _ k).symm
  | copy d s =>
    show k (envOf (atomCopy ps ρ d s) ρ) =
      consK Acc.addK (Option.rec none (fun q => some (q.1, some q.2)) (atomCopy ps ρ d s)) k
    conv => rhs; rw [atomCopy_zero]
    exact (consK_zero _ k).symm
  | mul => rfl
  | hint => rfl
  | _ => exact (consK_zero _ k).symm

section Scalar

variable (cert : FnId → Cert) (wl : FnId → Option ℕ) (α : Bool) (ks : List (V × ℕ)) (ps : List V)
  (self : FnId)

/-- `Res.stmtRK`'s arms. -/
noncomputable def armsRK : List (List Stmt) → Env × BEnv → Option Acc :=
  @Stmt.rec_2 (fun _ => Env × BEnv → Option (Acc × Option (Env × BEnv))) (fun _ => Env × BEnv → Option Acc)
    (fun _ => Env × BEnv → Option Acc)
    (fun a ρ => Option.rec none (fun q => some (q.1, some q.2)) (atomB α ks ps ρ a))
    (fun _ _ _ hz hn ρ => Option.rec none (fun r => some (r, some ρ)) (Option.maxAccK (hz ρ) (hn ρ)))
    (fun _ _ ha ρ => Option.rec none (fun r => some (r, some ρ)) (ha ρ))
    (fun g args _ ρ => Option.rec none (fun r => some (r, some ρ)) (siteB cert wl α ρ.1 ps g args))
    (fun c g args ρ => if g = self then none
      else Option.rec none (fun r => some (r, some ρ))
        (Option.addAcc (siteBC cert wl α ρ ps c g args) (phB wl α g)))
    (fun _ gs args _ ρ =>
      Option.rec none (fun r => some (r, some ρ)) (maxB (fun g => siteB cert wl α ρ.1 ps g args) gs))
    (fun _ _ => some (Acc.zero, none))
    (fun _ => some Acc.zero)
    (fun _ _ hs hss ρ => consK Acc.addK (hs ρ) hss)
    (fun _ => some Acc.zero)
    (fun _ _ ha has ρ => Option.maxAccK (ha ρ) (has ρ))

set_option hygiene false in
/-- `Res.stmtRK`'s steps, each statement's bound added to the rest's `k`, by the recursor `r`. -/
local macro "scalC% " r:ident : term => `(
  @$r (fun _ => (Env × BEnv → Option Acc) → Env × BEnv → Option Acc) (fun _ => Env × BEnv → Option Acc)
    (fun _ => Env × BEnv → Option Acc)
    (fun a k ρ => atomRC α ks ps a k ρ)
    (fun _ _ _ hz hn k ρ =>
      consK Acc.addK (Option.rec none (fun r => some (r, some ρ)) (Option.maxAccK (hz ρ) (hn ρ))) k)
    (fun _ _ ha k ρ => consK Acc.addK (Option.rec none (fun r => some (r, some ρ)) (ha ρ)) k)
    (fun g args _ k ρ =>
      consK Acc.addK (Option.rec none (fun r => some (r, some ρ)) (siteB cert wl α ρ.1 ps g args)) k)
    (fun c g args k ρ => consK Acc.addK (if g = self then none else Option.rec none (fun r => some (r, some ρ))
      (Option.addAcc (siteBC cert wl α ρ ps c g args) (phB wl α g))) k)
    (fun _ gs args _ k ρ => consK Acc.addK
      (Option.rec none (fun r => some (r, some ρ)) (maxB (fun g => siteB cert wl α ρ.1 ps g args) gs)) k)
    (fun _ _ _ => some Acc.zero)
    (fun _ => some Acc.zero)
    (fun _ _ hs hss ρ => hs hss ρ)
    (fun _ => some Acc.zero)
    (fun _ _ ha has ρ => Option.maxAccK (ha ρ) (has ρ)))

/-- **A statement's bound added to the rest's** `k` (`stmtRC_eq_all`): an atom of no bound hands `k` its
constants. -/
noncomputable def stmtRC : Stmt → (Env × BEnv → Option Acc) → Env × BEnv → Option Acc := scalC% Stmt.rec

/-- `stmtRC`'s blocks (`blockRC_eq`). -/
noncomputable def blockRC : List Stmt → Env × BEnv → Option Acc := scalC% Stmt.rec_1

/-- `stmtRC`'s arms. -/
noncomputable def armsRC : List (List Stmt) → Env × BEnv → Option Acc := scalC% Stmt.rec_2

/-- **`Res.stmtRK`, its blocks walked by `blockRC`** (`stmtRF_eq`). -/
noncomputable def stmtRF : Stmt → Env × BEnv → Option (Acc × Option (Env × BEnv)) :=
  @Stmt.rec (fun _ => Env × BEnv → Option (Acc × Option (Env × BEnv))) (fun _ => Unit) (fun _ => Unit)
    (fun a ρ => Option.rec none (fun q => some (q.1, some q.2)) (atomB α ks ps ρ a))
    (fun _ z n _ _ ρ => Option.rec none (fun r => some (r, some ρ))
      (Option.maxAccK (blockRC cert wl α ks ps self z ρ) (blockRC cert wl α ks ps self n ρ)))
    (fun _ arms _ ρ => Option.rec none (fun r => some (r, some ρ)) (armsRC cert wl α ks ps self arms ρ))
    (fun g args _ ρ => Option.rec none (fun r => some (r, some ρ)) (siteB cert wl α ρ.1 ps g args))
    (fun c g args ρ => if g = self then none
      else Option.rec none (fun r => some (r, some ρ))
        (Option.addAcc (siteBC cert wl α ρ ps c g args) (phB wl α g)))
    (fun _ gs args _ ρ =>
      Option.rec none (fun r => some (r, some ρ)) (maxB (fun g => siteB cert wl α ρ.1 ps g args) gs))
    (fun _ _ => some (Acc.zero, none))
    () (fun _ _ _ _ => ()) () (fun _ _ _ _ => ())

theorem stmtRC_eq_all :
    (∀ s k ρ, stmtRC cert wl α ks ps self s k ρ = consK Acc.addK (Res.stmtRK cert wl α ks ps self s ρ) k) ∧
    (∀ l ρ, blockRC cert wl α ks ps self l ρ = Res.blockRK cert wl α ks ps self l ρ) ∧
    (∀ as ρ, armsRC cert wl α ks ps self as ρ = armsRK cert wl α ks ps self as ρ) := by
  let M1 (s : Stmt) : Prop :=
    ∀ k ρ, stmtRC cert wl α ks ps self s k ρ = consK Acc.addK (Res.stmtRK cert wl α ks ps self s ρ) k
  let M2 (l : List Stmt) : Prop := ∀ ρ, blockRC cert wl α ks ps self l ρ = Res.blockRK cert wl α ks ps self l ρ
  let M3 (as : List (List Stmt)) : Prop :=
    ∀ ρ, armsRC cert wl α ks ps self as ρ = armsRK cert wl α ks ps self as ρ
  have hatom (a : Atom) : M1 (.atom a) := fun k ρ => atomRC_eq α ks ps a k ρ
  have hite (c : V) (z n : List Stmt) (hz : M2 z) (hn : M2 n) : M1 (.ite c z n) := fun k ρ => by
    show consK Acc.addK (Option.rec none (fun r => some (r, some ρ))
        (Option.maxAccK (blockRC cert wl α ks ps self z ρ) (blockRC cert wl α ks ps self n ρ))) k = consK Acc.addK
      (Option.rec none (fun r => some (r, some ρ))
        (Option.maxAccK (Res.blockRK cert wl α ks ps self z ρ) (Res.blockRK cert wl α ks ps self n ρ))) k
    rw [hz, hn]
  have hmatch (x : V) (arms : List (List Stmt)) (ha : M3 arms) : M1 (.match_ x arms) := fun k ρ => by
    show consK Acc.addK (Option.rec none (fun r => some (r, some ρ)) (armsRC cert wl α ks ps self arms ρ)) k =
      consK Acc.addK (Option.rec none (fun r => some (r, some ρ)) (armsRK cert wl α ks ps self arms ρ)) k
    rw [ha]
  have hcons (s : Stmt) (ss : List Stmt) (hs : M1 s) (hss : M2 ss) : M2 (s :: ss) := fun ρ => by
    show stmtRC cert wl α ks ps self s (blockRC cert wl α ks ps self ss) ρ =
      consK Acc.addK (Res.stmtRK cert wl α ks ps self s ρ) (Res.blockRK cert wl α ks ps self ss)
    rw [hs, funext hss]
  have harms (a : List Stmt) (as : List (List Stmt)) (ha : M2 a) (has : M3 as) : M3 (a :: as) := fun ρ => by
    show Option.maxAccK (blockRC cert wl α ks ps self a ρ) (armsRC cert wl α ks ps self as ρ) =
      Option.maxAccK (Res.blockRK cert wl α ks ps self a ρ) (armsRK cert wl α ks ps self as ρ)
    rw [ha, has]
  exact ⟨fun s => Stmt.rec (motive_1 := M1) (motive_2 := M2) (motive_3 := M3) hatom hite hmatch
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) hcons
      (fun _ => rfl) harms s,
    fun l => Stmt.rec_1 (motive_1 := M1) (motive_2 := M2) (motive_3 := M3) hatom hite hmatch
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) hcons
      (fun _ => rfl) harms l,
    fun as => Stmt.rec_2 (motive_1 := M1) (motive_2 := M2) (motive_3 := M3) hatom hite hmatch
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) hcons
      (fun _ => rfl) harms as⟩

/-- A loop helper's walk (`Res.runBK` of `guardRet` of `Res.stmtRK`, `runRC_eq`): each top-level statement without
`ret` adds its bound to the rest's. -/
noncomputable def runRC (l : List Stmt) : Env × BEnv → Option Acc :=
  List.rec (motive := fun _ => Env × BEnv → Option Acc) (fun _ => some Acc.zero)
    (fun s _ ih ρ => Bool.rec none (stmtRC cert wl α ks ps self s ih ρ) (noRetR s)) l

theorem runRC_eq (l : List Stmt) (ρ : Env × BEnv) :
    runRC cert wl α ks ps self l ρ =
      Res.runBK Acc.addK Acc.zero (guardRet (Res.stmtRK cert wl α ks ps self)) l ρ := by
  induction l generalizing ρ with
  | nil => rfl
  | cons s ss ih =>
    show Bool.rec none (stmtRC cert wl α ks ps self s (runRC cert wl α ks ps self ss) ρ) (noRetR s) =
      consK Acc.addK (guardRet (Res.stmtRK cert wl α ks ps self) s ρ)
        (Res.runBK Acc.addK Acc.zero (guardRet (Res.stmtRK cert wl α ks ps self)) ss)
    rw [(stmtRC_eq_all cert wl α ks ps self).1, funext ih, guardRet]
    cases noRetR s <;> rfl

end Scalar

theorem blockRC_eq : @blockRC = @Res.blockRK := by
  funext cert wl α ks ps self l ρ; exact (stmtRC_eq_all cert wl α ks ps self).2.1 l ρ

theorem stmtRF_eq : @stmtRF = @Res.stmtRK := by
  funext cert wl α ks ps self s ρ
  have h := stmtRC_eq_all cert wl α ks ps self
  cases s with
  | ite c z n =>
    show Option.rec (motive := fun _ => Option (Acc × Option (Env × BEnv))) none (fun r => some (r, some ρ))
        (Option.maxAccK (blockRC cert wl α ks ps self z ρ) (blockRC cert wl α ks ps self n ρ)) =
      Option.rec none (fun r => some (r, some ρ))
        (Option.maxAccK (Res.blockRK cert wl α ks ps self z ρ) (Res.blockRK cert wl α ks ps self n ρ))
    rw [h.2.1, h.2.1]
  | match_ x arms =>
    show Option.rec (motive := fun _ => Option (Acc × Option (Env × BEnv))) none (fun r => some (r, some ρ))
        (armsRC cert wl α ks ps self arms ρ) =
      Option.rec none (fun r => some (r, some ρ)) (armsRK cert wl α ks ps self arms ρ)
    rw [h.2.2]
  | _ => rfl

/-! ## The families' checks of a function -/

/-- **`Res.chkVT`, a loop helper's body walked by `runRVC`** (`chkVTF_eq`). -/
noncomputable def chkVTF (cert : ℕ → CertV) (om : ℕ → Vec) (j : ℕ) (fn : Fn) : Bool :=
  match cert j with
  | .loop endc .. => (Data.loopsJ j).2 == some endc &&
      match runRVC (lookV cert) (cert j).ks fn.params fn.id (dropLast2 fn.body) ([], []) with
      | some r => (cert j).final (om j) r
      | none => false
  | _ => Res.chkFnVK (lookV cert) (cert j) (om j) fn

/-- **`Res.chkST`, a loop helper's body walked by `runRC`** (`chkSTF_eq`). -/
noncomputable def chkSTF (α : Bool) (cert : ℕ → Cert) (om : ℕ → ℕ) (j : ℕ) (fn : Fn) : Bool :=
  match cert j with
  | .loop endc .. => (Data.loopsJ j).2 == some endc &&
      match runRC (lookS cert) (omLookS om j) α (cert j).ks fn.params fn.id (dropLast2 fn.body) ([], []) with
      | some r => (cert j).final (om j) r
      | none => false
  | _ => Res.chkFnK (lookS cert) (omLookS om j) α (cert j) (om j) fn

theorem chkVTF_eq : @chkVTF = @Res.chkVT := by
  funext cert om j fn
  unfold chkVTF Res.chkVT Res.stepVK
  cases cert j with
  | loop => simp only [CertV.guard, runRVC_eq]; rfl
  | _ => rfl

theorem chkSTF_eq : @chkSTF = @Res.chkST := by
  funext α cert om j fn
  unfold chkSTF Res.chkST Res.stepSK
  cases cert j with
  | loop => simp only [Cert.guard, runRC_eq]; rfl
  | _ => rfl

/-- **A vector family's ranges**, from `chkVTF`. -/
theorem chkV_rangeF {cert : ℕ → CertV} {om : ℕ → Vec} {a n : ℕ} (h : RangeOk (chkVTF cert om) a n) :
    RangeOk (chkV cert om) a n :=
  Res.chkV_range (by rwa [chkVTF_eq] at h)

/-- **A scalar family's ranges**, from `chkSTF`. -/
theorem chkS_rangeF {α : Bool} {cert : ℕ → Cert} {om : ℕ → ℕ} {a n : ℕ} (h : RangeOk (chkSTF α cert om) a n) :
    RangeOk (chkS α cert om) a n :=
  Res.chkS_range (by rwa [chkSTF_eq] at h)

kernel_copy walkOk runS chkVTF chkSTF Res.stepVK Res.stepSK AccV.addK Acc.addK
  within LeanVM.Guest.Memory LeanVM.Core.Memory LeanVM.Guest.Res
  unfold Option.getD List.isEmpty HAdd.hAdd instHAdd Add.add instAddNat HMul.hMul instHMul Mul.mul instMulNat
  replace ListK.allK_eq ListK.anyK_eq ListK.filterK_eq ListK.findK_eq ListK.foldlK_eq Check.setF.kc_eq
    stmtRVF_eq blockRVC_eq stmtRF_eq blockRC_eq dstIs.kc_eq vBeq.kc_eq
  lift_lambdas 8

end

end LeanVM.Guest.Memory
