/-
  LeanVM.Guest.B2C.ArmBound

  `main_loop2`'s separately counted arms, bounded for every valuation: `costW` within the sum
  over its counted `match`es of their largest arm (`costMaxW`), `xmssArmC` per opcode, the
  hypothesis `hC` of `cnt_le_weight_arm` (`xmssArmC_spec`), and the weights `ωArm` it bounds.
-/

module

public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.ListK
meta import LeanVM.Guest.KernelCopy
public import LeanVM.Guest.B2C.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.MinMax
import Mathlib.Algebra.Order.Group.Nat

/-!
# `main_loop2`'s arms, bounded

`costW acs σ ss op` adds, along the path `σ` takes through `ss`, the count of each separately
counted arm it passes. Whatever the path, it is at most `costMaxW acs op ss`: an `ite` its larger
side, a `match` its table's largest arm and its larger arm's own (`costMaxArms`). On
`main_loop2`'s body (`Data.armFn`) this is `xmssArmC op`, the values `guest-cert` computes
(`Data.armMax`; by `decide +kernel`, every opcode in one walk), so `cnt_le_weight_arm` holds at
`C := xmssArmC`. `ωArm C` is the weights: the most a path runs, and `main_loop2`'s arms within `C`.
-/

namespace LeanVM.Guest.B2C

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-- A counted `match`'s largest arm at `op`, `0` if not counted. -/
def keyMax (key : Option (List (List ℕ))) (op : Opcode) : ℕ :=
  match key with
  | some cs => (cs.map fun l => l.getD (opIdx op) 0).foldr max 0
  | none => 0

mutual
/-- The separately counted arms a statement can pass, at most. -/
def costMax1 (acs : List (ℕ × List (List ℕ))) (op : Opcode) : Stmt → ℕ
  | .ite _ z n => max (costMaxW acs op z) (costMaxW acs op n)
  | .match_ x arms => keyMax (armRaw acs x.idx) op + costMaxArms acs op arms
  | _ => 0

/-- The separately counted arms a block can pass, at most. -/
def costMaxW (acs : List (ℕ × List (List ℕ))) (op : Opcode) : List Stmt → ℕ
  | [] => 0
  | s :: ss => costMax1 acs op s + costMaxW acs op ss

/-- The separately counted arms an arm of a `match` can pass, at most. -/
def costMaxArms (acs : List (ℕ × List (List ℕ))) (op : Opcode) : List (List Stmt) → ℕ
  | [] => 0
  | a :: as => max (costMaxW acs op a) (costMaxArms acs op as)
end

theorem nth_getD_le_foldr (i : ℕ) : ∀ (cs : List (List ℕ)) (k : ℕ),
    (listElementOrDefault cs k []).getD i 0 ≤ (cs.map fun l => l.getD i 0).foldr max 0
  | [], _ => by simp [listElementOrDefault]
  | c :: cs, 0 => by simp [listElementOrDefault]
  | c :: cs, k + 1 => by
    simp only [listElementOrDefault, List.map_cons, List.foldr_cons]
    exact (nth_getD_le_foldr i cs k).trans (le_max_right _ _)

section Le

variable (acs : List (ℕ × List (List ℕ))) (σ : Val) (op : Opcode)

mutual
theorem cost1_le_max : ∀ s : Stmt, cost1 acs σ s op ≤ costMax1 acs op s
  | .atom _ => Nat.zero_le _
  | .ite c z n => by
    rw [cost1, costMax1]
    split
    · exact (costW_le_max z).trans (le_max_left _ _)
    · exact (costW_le_max n).trans (le_max_right _ _)
  | .match_ x arms => by
    rw [cost1, costMax1]
    exact costArms_le_max x arms 0 (armRaw acs x.idx)
  | .call .. => Nat.zero_le _
  | .callIf .. => Nat.zero_le _
  | .dispatch .. => Nat.zero_le _
  | .ret _ => Nat.zero_le _

theorem costW_le_max : ∀ ss : List Stmt, costW acs σ ss op ≤ costMaxW acs op ss
  | [] => by rw [costW, costMaxW]; exact Nat.zero_le _
  | s :: ss => by
    rw [costW, costMaxW, Pi.add_apply]
    exact Nat.add_le_add (cost1_le_max s) (costW_le_max ss)

theorem costArms_le_max (x : V) : ∀ (arms : List (List Stmt)) (k : ℕ) (key : Option (List (List ℕ))),
    costArms acs σ x key k arms op ≤ keyMax key op + costMaxArms acs op arms
  | [], _, _ => by rw [costArms]; exact Nat.zero_le _
  | a :: as, k, key => by
    rw [costArms, costMaxArms]
    split
    · rw [Pi.add_apply]
      refine Nat.add_le_add ?_ ((costW_le_max a).trans (le_max_left _ _))
      cases key with
      | none => exact Nat.zero_le _
      | some cs => exact nth_getD_le_foldr _ cs k
    · exact (costArms_le_max x as (k + 1) key).trans
        (Nat.add_le_add_left (le_max_right _ _) _)
end

end Le

/-! ## Every opcode at once

`costMaxW` at each opcode is one walk of the block; `costMaxA` takes the six in one walk (`OpCounts`),
added to the counts before the block, and agrees with it at each (`costMaxA_at`). It is written with
`Stmt`'s recursor and passes over an atom without building a count, the counts forced at each
statement (`OpCounts.forceK`, `OpCounts.maxS`, `OpCounts.addS`), so that no count refers back to the walk. -/

/-- A count per opcode, in `opIdx`'s order. -/
structure OpCounts where
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  deriving DecidableEq

/-- The count at an opcode. -/
def OpCounts.at (c : OpCounts) : Opcode → ℕ
  | .xor => c.c0
  | .mulNative => c.c1
  | .setConstant => c.c2
  | .deref => c.c3
  | .jump => c.c4
  | .keccak => c.c5

def OpCounts.zero : OpCounts := ⟨0, 0, 0, 0, 0, 0⟩

def OpCounts.max (a b : OpCounts) : OpCounts :=
  ⟨Nat.max a.c0 b.c0, Nat.max a.c1 b.c1, Nat.max a.c2 b.c2, Nat.max a.c3 b.c3, Nat.max a.c4 b.c4,
    Nat.max a.c5 b.c5⟩

def OpCounts.add (a b : OpCounts) : OpCounts :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4, a.c5 + b.c5⟩

/-- The counts of a list in `opIdx`'s order. -/
def OpCounts.ofList (l : List ℕ) : OpCounts := ⟨l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0, l.getD 4 0, l.getD 5 0⟩

theorem OpCounts.at_zero (op : Opcode) : OpCounts.zero.at op = 0 := by cases op <;> rfl

theorem OpCounts.at_max (a b : OpCounts) (op : Opcode) : (a.max b).at op = Max.max (a.at op) (b.at op) := by
  cases op <;> rfl

theorem OpCounts.at_add (a b : OpCounts) (op : Opcode) : (a.add b).at op = a.at op + b.at op := by
  cases op <;> rfl

theorem OpCounts.at_ofList (l : List ℕ) (op : Opcode) : (OpCounts.ofList l).at op = l.getD (opIdx op) 0 := by
  cases op <;> rfl

/-- `keyMax` at every opcode. -/
def keyMaxC (key : Option (List (List ℕ))) : OpCounts :=
  match key with
  | some cs => cs.foldr (fun l acc ↦ (OpCounts.ofList l).max acc) OpCounts.zero
  | none => OpCounts.zero

theorem keyMaxC_at (key : Option (List (List ℕ))) (op : Opcode) : (keyMaxC key).at op = keyMax key op := by
  rcases key with _ | cs
  · exact OpCounts.at_zero op
  · induction cs with
    | nil => exact OpCounts.at_zero op
    | cons l cs ih =>
      simp only [keyMaxC, keyMax, List.foldr_cons, List.map_cons] at ih ⊢
      rw [OpCounts.at_max, OpCounts.at_ofList, ih]

/-- `k c`, `c`'s constructor evaluated first. -/
def OpCounts.forceK (c : OpCounts) (k : OpCounts → OpCounts) : OpCounts :=
  OpCounts.casesOn (motive := fun _ ↦ OpCounts) c fun c0 c1 c2 c3 c4 c5 ↦ k ⟨c0, c1, c2, c3, c4, c5⟩

/-- `OpCounts.forceK c k` is `k c`. -/
theorem OpCounts.forceK_eq (c : OpCounts) (k : OpCounts → OpCounts) : c.forceK k = k c := by cases c; rfl

/-- `Nat.max`, by `Nat.ble`. -/
noncomputable def kmax (a b : ℕ) : ℕ := Bool.rec a b (Nat.ble a b)

theorem kmax_eq (a b : ℕ) : kmax a b = Nat.max a b := by
  unfold kmax
  by_cases h : a ≤ b
  · simp [Nat.ble_eq_true_of_le h, h]
  · simp [Bool.eq_false_iff.mpr fun hb ↦ h (Nat.le_of_ble_eq_true hb), Nat.max_def, h]

/-- The counts `⟨a0, …, a5⟩`, each evaluated first. -/
noncomputable def OpCounts.mkS (a0 a1 a2 a3 a4 a5 : ℕ) : OpCounts :=
  Exec.natSeq a0 fun a0 ↦ Exec.natSeq a1 fun a1 ↦ Exec.natSeq a2 fun a2 ↦ Exec.natSeq a3 fun a3 ↦
    Exec.natSeq a4 fun a4 ↦ Exec.natSeq a5 fun a5 ↦ ⟨a0, a1, a2, a3, a4, a5⟩

theorem OpCounts.mkS_eq (a0 a1 a2 a3 a4 a5 : ℕ) :
    OpCounts.mkS a0 a1 a2 a3 a4 a5 = ⟨a0, a1, a2, a3, a4, a5⟩ := by
  simp only [OpCounts.mkS, Exec.natSeq_eq]

/-- `OpCounts.max`, its counts evaluated. -/
noncomputable def OpCounts.maxS (a b : OpCounts) : OpCounts :=
  OpCounts.casesOn (motive := fun _ ↦ OpCounts) a fun a0 a1 a2 a3 a4 a5 ↦
    OpCounts.casesOn (motive := fun _ ↦ OpCounts) b fun b0 b1 b2 b3 b4 b5 ↦
      OpCounts.mkS (kmax a0 b0) (kmax a1 b1) (kmax a2 b2) (kmax a3 b3) (kmax a4 b4) (kmax a5 b5)

/-- `OpCounts.add`, its counts evaluated. -/
noncomputable def OpCounts.addS (a b : OpCounts) : OpCounts :=
  OpCounts.casesOn (motive := fun _ ↦ OpCounts) a fun a0 a1 a2 a3 a4 a5 ↦
    OpCounts.casesOn (motive := fun _ ↦ OpCounts) b fun b0 b1 b2 b3 b4 b5 ↦
      OpCounts.mkS (Nat.add a0 b0) (Nat.add a1 b1) (Nat.add a2 b2) (Nat.add a3 b3) (Nat.add a4 b4) (Nat.add a5 b5)

/-- `OpCounts.maxS` is `OpCounts.max`. -/
theorem OpCounts.maxS_eq (a b : OpCounts) : a.maxS b = a.max b := by
  cases a; cases b; simp only [OpCounts.maxS, OpCounts.mkS_eq, kmax_eq]; rfl

/-- `OpCounts.addS` is `OpCounts.add`. -/
theorem OpCounts.addS_eq (a b : OpCounts) : a.addS b = a.add b := by
  cases a; cases b; simp only [OpCounts.addS, OpCounts.mkS_eq]; rfl

/-- `acc` plus `costMax1` at every opcode, by the recursor. -/
noncomputable def stmtA (acs : List (ℕ × List (List ℕ))) (s : Stmt) : OpCounts → OpCounts :=
  Stmt.rec (motive_1 := fun _ ↦ OpCounts → OpCounts) (motive_2 := fun _ ↦ OpCounts → OpCounts) (motive_3 := fun _ ↦ OpCounts → OpCounts)
    (fun _ acc ↦ acc) (fun _ _ _ hz hn acc ↦ (hz acc).maxS (hn acc))
    (fun x _ ha acc ↦ ha (acc.addS (keyMaxC (armRaw acs x.idx)))) (fun _ _ _ acc ↦ acc)
    (fun _ _ _ acc ↦ acc) (fun _ _ _ _ acc ↦ acc) (fun _ acc ↦ acc)
    (fun acc ↦ acc) (fun _ _ h t acc ↦ (h acc).forceK t) (fun acc ↦ acc)
    (fun _ _ h t acc ↦ (h acc).maxS (t acc)) s

/-- `acc` plus `costMaxW` at every opcode, by the recursor: a branch's larger side, a `match` its
table's largest arm and its largest arm's own. -/
noncomputable def costMaxA (acs : List (ℕ × List (List ℕ))) (ss : List Stmt) : OpCounts → OpCounts :=
  Stmt.rec_1 (motive_1 := fun _ ↦ OpCounts → OpCounts) (motive_2 := fun _ ↦ OpCounts → OpCounts) (motive_3 := fun _ ↦ OpCounts → OpCounts)
    (fun _ acc ↦ acc) (fun _ _ _ hz hn acc ↦ (hz acc).maxS (hn acc))
    (fun x _ ha acc ↦ ha (acc.addS (keyMaxC (armRaw acs x.idx)))) (fun _ _ _ acc ↦ acc)
    (fun _ _ _ acc ↦ acc) (fun _ _ _ _ acc ↦ acc) (fun _ acc ↦ acc)
    (fun acc ↦ acc) (fun _ _ h t acc ↦ (h acc).forceK t) (fun acc ↦ acc)
    (fun _ _ h t acc ↦ (h acc).maxS (t acc)) ss

/-- `acc` plus `costMaxArms` at every opcode, by the recursor. -/
noncomputable def armsA (acs : List (ℕ × List (List ℕ))) (as : List (List Stmt)) : OpCounts → OpCounts :=
  Stmt.rec_2 (motive_1 := fun _ ↦ OpCounts → OpCounts) (motive_2 := fun _ ↦ OpCounts → OpCounts) (motive_3 := fun _ ↦ OpCounts → OpCounts)
    (fun _ acc ↦ acc) (fun _ _ _ hz hn acc ↦ (hz acc).maxS (hn acc))
    (fun x _ ha acc ↦ ha (acc.addS (keyMaxC (armRaw acs x.idx)))) (fun _ _ _ acc ↦ acc)
    (fun _ _ _ acc ↦ acc) (fun _ _ _ _ acc ↦ acc) (fun _ acc ↦ acc)
    (fun acc ↦ acc) (fun _ _ h t acc ↦ (h acc).forceK t) (fun acc ↦ acc)
    (fun _ _ h t acc ↦ (h acc).maxS (t acc)) as

/-- `costMaxA` at an opcode is the count before the block plus `costMaxW`. -/
theorem costMaxA_at (acs : List (ℕ × List (List ℕ))) (op : Opcode) (ss : List Stmt) (acc : OpCounts) :
    (costMaxA acs ss acc).at op = acc.at op + costMaxW acs op ss :=
  Stmt.rec_1 (motive_1 := fun s ↦ ∀ acc : OpCounts, (stmtA acs s acc).at op = acc.at op + costMax1 acs op s)
    (motive_2 := fun ss ↦ ∀ acc : OpCounts, (costMaxA acs ss acc).at op = acc.at op + costMaxW acs op ss)
    (motive_3 := fun as ↦ ∀ acc : OpCounts, (armsA acs as acc).at op = acc.at op + costMaxArms acs op as)
    (fun _ _ ↦ rfl)
    (fun _ z n hz hn acc ↦ by
      show ((costMaxA acs z acc).maxS (costMaxA acs n acc)).at op = _
      rw [OpCounts.maxS_eq, OpCounts.at_max, hz, hn, costMax1]
      exact max_add_add_left _ _ _)
    (fun x arms ha acc ↦ by
      show (armsA acs arms (acc.addS (keyMaxC (armRaw acs x.idx)))).at op = _
      rw [ha, OpCounts.addS_eq, OpCounts.at_add, keyMaxC_at, costMax1, Nat.add_assoc])
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl)
    (fun s ss hs hss acc ↦ by
      show ((stmtA acs s acc).forceK (costMaxA acs ss)).at op = _
      rw [OpCounts.forceK_eq, hss, hs, costMaxW, Nat.add_assoc])
    (fun _ ↦ rfl)
    (fun a as ha has acc ↦ by
      show ((costMaxA acs a acc).maxS (armsA acs as acc)).at op = _
      rw [OpCounts.maxS_eq, OpCounts.at_max, ha, has, costMaxArms]
      exact max_add_add_left _ _ _)
    ss acc

/-- **`main_loop2`'s separately counted arms, per opcode** (leanXMSS's check, inline in it): the sum
of its counted `match`es' largest arms, as `guest-cert` computes them (`Data.armMax`). -/
def xmssArmC (op : Opcode) : ℕ := Data.armMax.getD (opIdx op) 0

/-- The weights: the most a path runs, and for `main_loop2` its arms' counts `C`. -/
noncomputable def ωArm (C : Opcode → ℕ) (op : Opcode) (f : FnId) : ℕ :=
  pathMax f op + if f = fn_idx% «main_loop2» then C op else 0

-- `costMaxA` for the kernel: matchers unfolded, `List.find?` and `listElementOrDefault` by the recursors
kernel_copy costMaxA within LeanVM.Guest.B2C replace LeanVM.Guest.elemR_csimp ListK.findK_eq

-- a kernel evaluation over the body of the function with counted arms (`Data.armFn`)
theorem costMaxA_arm :
    costMaxA (listElementOrDefault Data.cplArms Data.armFn []) (coreOf Data.armFn).body OpCounts.zero =
      OpCounts.ofList Data.armMax := by
  rw [← costMaxA.kc_eq]; decide +kernel

theorem costMaxW_xmss (op : Opcode) :
    costMaxW (listElementOrDefault Data.cplArms Data.armFn []) op (coreOf Data.armFn).body = xmssArmC op := by
  have h := costMaxA_at (listElementOrDefault Data.cplArms Data.armFn []) op (coreOf Data.armFn).body OpCounts.zero
  rw [costMaxA_arm, OpCounts.at_ofList, OpCounts.at_zero, Nat.zero_add] at h
  exact h.symm

/-- **`cnt_le_weight_arm`'s `hC` at `xmssArmC`**: `main_loop2`'s arms within `xmssArmC`, on
every valuation. -/
theorem xmssArmC_spec : ∀ op σ bufs kids rd args rets,
    (Memory.Tree.node fn_idx% «main_loop2» σ bufs kids).Valid coreProgram rd args rets →
      costW (listElementOrDefault Data.cplArms Data.armFn []) σ (coreOf Data.armFn).body op ≤ xmssArmC op :=
  fun op σ _ _ _ _ _ _ => (costW_le_max _ σ op _).trans (costMaxW_xmss op).le

end
end LeanVM.Guest.B2C
