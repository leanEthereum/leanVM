module

public import X86Bridge.PinChildHintsOrdColPin

/-!
# C12's pieces: `block_group_order`'s members, owners and keys

`blockMs [P, Q, C]` is the three sides' members in side order (`blockMs_eq`, `mS`): each block at `(side, offset)`,
flagged where its owner starts a run. The owners are fixed (`owners_push`/`_pull`/`_count`: the framework's three
blocks own nothing, then each table's blocks), as are `formal/`'s keys (`keys_push`/`_pull`/`_count`), so the model's
groups and `formal/`'s `runGroups` are decided (`gNF_side0` to `gNF_side2`). The three sides' groups are apart
(`side_bounds`), so `runHeads` splits at the sides (`runHeads_append`).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Guest.Prover
open X86.Pilot.NewCall0CModel (Sm pushL pullL countL blockMs sideL bm0)
open X86.Pilot.LayoutOf (BlockM)

/-! ## The model's owners -/

/-- The push and pull sides' owners: the framework's three blocks, then each table's. -/
def ownP : List (Option (BitVec 64)) :=
  [none, none, none] ++ (List.range 6).flatMap fun t => List.replicate (flushN.getD t 0) (some (BitVec.ofNat 64 t))
/-- The count side's owners. -/
def ownC : List (Option (BitVec 64)) :=
  (List.range 6).flatMap fun t => List.replicate (countN.getD t 0) (some (BitVec.ofNat 64 t))

theorem owners_pushT (g : ℕ → BitVec 64) (rows : ℕ → ℕ) (fl : ℕ → X86.Pilot.LayoutOf.FlushM) (t : ℕ) :
    (X86.Pilot.LayoutOf.pushT g rows fl t).map (·.owner) =
      List.replicate (X86.Pilot.LayoutOf.flN.getD t 0) (some (BitVec.ofNat 64 t)) := by
  simp only [X86.Pilot.LayoutOf.pushT, List.map_map]
  exact map_const_range _ _

theorem owners_pullT (g : ℕ → BitVec 64) (rows : ℕ → ℕ) (fl : ℕ → X86.Pilot.LayoutOf.FlushM) (t : ℕ) :
    (X86.Pilot.LayoutOf.pullT g rows fl t).map (·.owner) =
      List.replicate (X86.Pilot.LayoutOf.flN.getD t 0) (some (BitVec.ofNat 64 t)) := by
  simp only [X86.Pilot.LayoutOf.pullT, List.map_map]
  exact map_const_range _ _

theorem owners_countT (g : ℕ → BitVec 64) (rows : ℕ → ℕ) (t : ℕ) :
    (X86.Pilot.LayoutOf.countT g rows t).map (·.owner) =
      List.replicate (X86.Pilot.LayoutOf.ccEnd.getD t 0 - X86.Pilot.LayoutOf.ccStart.getD t 0)
        (some (BitVec.ofNat 64 t)) := by
  simp only [X86.Pilot.LayoutOf.countT, List.map_map]
  exact map_const_range _ _

section
variable {hV : X86.XHostV}

theorem owners_push (d : DataMem) (kbc : BitVec 64) (sm : Sm) : (pushL d kbc sm).map (·.owner) = ownP := by
  simp only [pushL, X86.Pilot.LayoutOf.pushM, List.map_append, List.map_flatMap, owners_pushT, flN_eq, ownP]
  rfl

theorem owners_pull (d : DataMem) (kbc : BitVec 64) (sm : Sm) : (pullL d kbc sm).map (·.owner) = ownP := by
  simp only [pullL, X86.Pilot.LayoutOf.pullM, List.map_append, List.map_flatMap, owners_pullT, flN_eq, ownP]
  rfl

theorem owners_count (d : DataMem) (kbc : BitVec 64) (sm : Sm) : (countL d kbc sm).map (·.owner) = ownC := by
  simp only [X86.Pilot.NewCall0CModel.countL, X86.Pilot.LayoutOf.countM, List.map_flatMap, owners_countT, ccN_eq,
    ownC]

end

/-! ## The members -/

/-- A block's start flag, over the side's owners. -/
def flagO (O : List (Option (BitVec 64))) (b : Nat) : Bool :=
  b == 0 || (O.getD b none).isNone || O.getD b none != O.getD (b - 1) none

/-- Side `s`'s members. -/
def mS (s : Nat) (bs : List BlockM) : List ((BitVec 64 × BitVec 64) × Bool) :=
  (List.range bs.length).map fun b => ((BitVec.ofNat 64 s, (sideL bs).offs b), flagO (bs.map (·.owner)) b)

theorem owner_getD (bs : List BlockM) (b : Nat) : (bs.getD b bm0).owner = (bs.map (·.owner)).getD b none := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bs[b]? <;> rfl

theorem blockMs_eq (P Q C : List BlockM) : blockMs [P, Q, C] = mS 0 P ++ mS 1 Q ++ mS 2 C := by
  simp only [blockMs, mS, flagO, owner_getD, List.range_succ, List.range_zero, List.nil_append, List.flatMap_append,
    List.flatMap_singleton, List.append_assoc]
  rfl

/-- The flags of a side with owners `O`. -/
def flS (O : List (Option (BitVec 64))) : List Bool := (List.range O.length).map (flagO O)

theorem mS_snd (s : Nat) (bs : List BlockM) : (mS s bs).map (·.2) = flS (bs.map (·.owner)) := by
  simp [mS, flS]

theorem mS_length (s : Nat) (bs : List BlockM) : (mS s bs).length = bs.length := by simp [mS]

theorem mS_getD (s : Nat) (bs : List BlockM) {b : Nat} (hb : b < bs.length) :
    ((mS s bs).getD b ((0, 0), false)).1 = (BitVec.ofNat 64 s, (sideL bs).offs b) := by
  simp [mS, List.getD_eq_getElem?_getD, hb]

/-! ## The groups, decided -/

/-- The model's group of member `j`, over the flags `F`. -/
def gNF (F : List Bool) (j : Nat) : Nat := ((F.take (j + 1)).filter id).length - 1

/-- The three sides' flags. -/
def flAll : List Bool := flS ownP ++ flS ownP ++ flS ownC

/-- `formal/`'s keys: the push and pull sides' (the framework's three blocks, then each table's), the count side's. -/
def keysP : List Nat := [0, 1, 2] ++ (List.range 6).flatMap fun t => List.replicate (flushN.getD t 0) (3 + t)
def keysC : List Nat := (List.range 6).flatMap fun t => List.replicate (countN.getD t 0) (3 + t)

/-- `formal/`'s groups of the three sides, numbered on from the previous side's. -/
def grp0 : List Nat := runGroups 0 none keysP
def grp1 : List Nat := runGroups (0 + (runHeads grp0).length) none keysP
def grp2 : List Nat := runGroups (0 + (runHeads grp0).length + (runHeads grp1).length) none keysC

theorem ownP_length : ownP.length = 54 := by decide +kernel
theorem ownC_length : ownC.length = 45 := by decide +kernel

theorem gNF_side0 : ∀ b < 54, gNF flAll b = grp0.getD b 0 := by decide +kernel
theorem gNF_side1 : ∀ b < 54, gNF flAll (54 + b) = grp1.getD b 0 := by decide +kernel
theorem gNF_side2 : ∀ b < 45, gNF flAll (108 + b) = grp2.getD b 0 := by decide +kernel

theorem side_bounds : (∀ b < 54, grp0.getD b 0 < 9) ∧ (∀ b < 54, 9 ≤ grp1.getD b 0 ∧ grp1.getD b 0 < 18) ∧
    (∀ b < 45, 18 ≤ grp2.getD b 0 ∧ grp2.getD b 0 < 24) := by decide +kernel

/-! ## `runHeads` at a split -/

theorem runHeads_append : ∀ (l1 l2 : List Nat), (∀ x ∈ l1, ∀ y ∈ l2, x ≠ y) →
    runHeads (l1 ++ l2) = runHeads l1 ++ runHeads l2
  | [], _, _ => rfl
  | [a], [], _ => rfl
  | [a], b :: l2, h => by
    have : a ≠ b := h a (by simp) b (by simp)
    simp [runHeads, this]
  | a :: b :: l1, l2, h => by
    have ih := runHeads_append (b :: l1) l2 fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y hy
    rw [List.cons_append, List.cons_append, runHeads, ← List.cons_append, ih, runHeads]
    split <;> rfl

/-! ## `formal/`'s keys -/

theorem keys_side {α : Type} (f : Table → List α) (n : List ℕ) (hn : tables.map (fun t => (f t).length) = n)
    (hs rows : List ℕ) (hl : hs.length = 6) (hr : rows.length = 6) (blk : Table → ℕ → ℕ → α → BusBlock)
    (hblk : ∀ t h r a, blockKey (blk t h r a) = 3 + t.opcode) :
    ((List.zip tables (List.zip hs rows)).flatMap fun p => (f p.1).map (blk p.1 p.2.1 p.2.2)).map blockKey =
      (List.range 6).flatMap fun t => List.replicate (n.getD t 0) (3 + t) := by
  match hs, rows, hl, hr with
  | [h0, h1, h2, h3, h4, h5], [r0, r1, r2, r3, r4, r5], _, _ =>
    obtain ⟨t0, t1, t2, t3, t4, t5, ht⟩ : ∃ t0 t1 t2 t3 t4 t5, tables = [t0, t1, t2, t3, t4, t5] :=
      ⟨_, _, _, _, _, _, rfl⟩
    have ho := opcodes
    rw [ht] at hn ho ⊢
    subst hn
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at ho
    obtain ⟨o0, o1, o2, o3, o4, o5⟩ := ho
    simp [List.map_map, Function.comp_def, hblk, List.range_succ, List.map_const', o0, o1, o2, o3, o4, o5]

theorem keys_busBlocks (hs rows : List ℕ) (hl : hs.length = 6) (hr : rows.length = 6) :
    (busBlocks hs rows).1.map blockKey = (List.range 6).flatMap (fun t => List.replicate (flushN.getD t 0) (3 + t)) ∧
      (busBlocks hs rows).2.1.map blockKey =
        (List.range 6).flatMap (fun t => List.replicate (flushN.getD t 0) (3 + t)) ∧
      (busBlocks hs rows).2.2.map blockKey = keysC :=
  ⟨keys_side _ flushN pushLens _ _ hl hr (fun t h n c => ⟨h, n, c, t.opcode⟩) fun _ _ _ _ => rfl,
    keys_side _ flushN pullLens _ _ hl hr (fun t h n c => ⟨h, n, c, t.opcode⟩) fun _ _ _ _ => rfl,
    keys_side _ countN countLens _ _ hl hr (fun t h n l => ⟨h, n, [Form.col l], t.opcode⟩) fun _ _ _ _ => rfl⟩

end X86Bridge.Pin

end
