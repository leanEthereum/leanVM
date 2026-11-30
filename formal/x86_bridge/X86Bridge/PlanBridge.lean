module

public import X86Bridge.PlanSlots
public import X86.Pilot.NodeAggModel

/-!
# `Region::plan`: the x86 model is `formal/`'s coverage

On claims `formal/` holds typed (`α`, as `aggregate` and `honestPushes` hold leanXMSS or leanSPHINCS claims) whose
bytes `key` tell them apart (`Function.Injective key`), the x86 model's `PBModel.plan` of their bytes is what
`formal/` computes (`plan_eq`):

* `rawOrder` is `sortedFirsts key raw` (`aggregate`'s `xmssOrder`, the raw signatures' order);
* `signers` are the bytes of `declaredClaims key raw children` (the statement's claims);
* `dups` are the bytes of `coveragePlan`'s duplicates, and `slots` its direct slots then each child's, flattened
  (`honestPushes`' `raw_index` and the children's slot pushes), over the raw claims in `sortedFirsts` order;

given fewer claims in all than `usize::MAX` (the second loop's marker). `planOk_eq` restates it for the node's
`Fns.plan` where that is the model's.
-/

@[expose] public section

namespace X86Bridge.Plan

open X86.Pilot.PBModel (firsts cl allOf umax)
open LeanVM.FvEntry (sortedFirsts declaredClaims pick)
open LeanVM.Guest.Coverage (takeSlot takeSlots coveragePlan)

section
variable {α : Type} [BEq α] [LawfulBEq α] (key : α → List UInt8)

omit [BEq α] [LawfulBEq α] in
theorem pick_map (l : List α) : ∀ order : List ℕ, (∀ i ∈ order, i < l.length) →
    (pick l order).map key = order.map (cl (l.map key))
  | [], _ => rfl
  | i :: order, h => by
    have hi := h i List.mem_cons_self
    have ih := pick_map l order fun j hj => h j (List.mem_cons_of_mem _ hj)
    unfold pick at ih ⊢
    rw [List.filterMap_cons, List.getElem?_eq_getElem hi]
    simp only [List.map_cons, ih]
    congr 1
    simp [cl, List.getD_eq_getElem?_getD, hi]

/-! ## `takeSlots` through the bytes -/

variable {key}

theorem beq_key (hk : Function.Injective key) (x c : α) : (key x == key c) = (x == c) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact hk.eq_iff

theorem takeSlot_map (hk : Function.Injective key) (D : List α) (st : List Bool × List α) (c : α) :
    takeSlot (D.map key) (st.1, st.2.map key) (key c) =
      ((takeSlot D st c).1, ((takeSlot D st c).2.1, (takeSlot D st c).2.2.map key)) := by
  have hp : (fun j => (D.map key)[j]? == some (key c) && !((st.1, st.2.map key).1.getD j true)) =
      fun j => D[j]? == some c && !(st.1.getD j true) := by
    funext j
    rw [List.getElem?_map]
    cases D[j]? with
    | none => rfl
    | some x => simp only [Option.map_some]; rw [Option.some_beq_some, Option.some_beq_some, beq_key hk]
  unfold takeSlot
  rw [List.length_map, hp]
  cases (List.range D.length).find? fun j => D[j]? == some c && !(st.1.getD j true) <;> simp

theorem takeSlots_map (hk : Function.Injective key) (D : List α) : ∀ (cs : List α) (st : List Bool × List α),
    takeSlots (D.map key) (st.1, st.2.map key) (cs.map key) =
      ((takeSlots D st cs).1, ((takeSlots D st cs).2.1, (takeSlots D st cs).2.2.map key))
  | [], _ => rfl
  | c :: cs, st => by
    rw [List.map_cons, LeanVM.Guest.B1.Main.takeSlots_cons, LeanVM.Guest.B1.Main.takeSlots_cons,
      takeSlot_map hk]
    have := takeSlots_map hk D cs (takeSlot D st c).2
    rw [this]

end

/-! ## The plan -/

/-- **`Region::plan` of the claims' bytes is `formal/`'s coverage.** -/
theorem plan_eq {α : Type} [BEq α] [LawfulBEq α] (key : α → List UInt8) (hk : Function.Injective key)
    (raw : List α) (children : List (List α))
    (hN : (allOf (raw.map key) (children.map (List.map key))).length < umax) :
    let r := X86.Pilot.PBModel.plan (raw.map key) (children.map (List.map key))
    let declared := declaredClaims key raw children
    let region := coveragePlan declared (pick raw (sortedFirsts key raw)) children
    r.rawOrder = sortedFirsts key raw ∧ r.signers = declared.map key ∧
      r.dups = region.duplicates.map key ∧ r.slots = region.directSlots ++ region.childSlots.flatten := by
  intro r declared region
  -- The claims, raw ones first, as bytes.
  have hfr : firsts (raw.map key) = sortedFirsts key raw := firsts_eq key raw
  have hlt : ∀ i ∈ sortedFirsts key raw, i < raw.length := fun i hi => by
    rw [← hfr] at hi
    simpa using X86.Pilot.PBModel.firsts_lt _ hi
  let allT := pick raw (sortedFirsts key raw) ++ children.flatten
  have hall : allOf (raw.map key) (children.map (List.map key)) = allT.map key := by
    unfold allOf
    rw [hfr, ← pick_map key raw _ hlt, List.map_append, List.map_flatten]
  have hfa : firsts (allT.map key) = sortedFirsts key allT := firsts_eq key allT
  have hlt' : ∀ i ∈ sortedFirsts key allT, i < allT.length := fun i hi => by
    rw [← hfa] at hi
    simpa using X86.Pilot.PBModel.firsts_lt _ hi
  have hdecl : declared.map key = (firsts (allT.map key)).map (cl (allT.map key)) := by
    rw [hfa]
    exact pick_map key allT _ hlt'
  -- `formal/`'s slots, one list of claims.
  obtain ⟨hs1, hs2⟩ := LeanVM.Guest.B1.Main.plan_slots declared (pick raw (sortedFirsts key raw)) children
  have hst : LeanVM.Guest.B1.Main.st0 (declared.map key) =
      ((LeanVM.Guest.B1.Main.st0 declared).1, (LeanVM.Guest.B1.Main.st0 declared).2.map key) := by
    simp [LeanVM.Guest.B1.Main.st0]
  have hT := takeSlots_map hk declared allT (LeanVM.Guest.B1.Main.st0 declared)
  rw [← hst, hdecl] at hT
  obtain ⟨t1, t2⟩ := takeSlots_eq (allT.map key)
  rw [hT] at t1 t2
  rw [hall] at hN
  obtain ⟨l1, l2⟩ := plan_loops (allT.map key) hN
  refine ⟨hfr, ?_, ?_, ?_⟩
  · show (firsts _).map (cl _) = _
    rw [hall, hdecl]
  · show (X86.Pilot.PBModel.dupsL _ _ _).2.map (cl _) = _
    rw [hall, l2, hs2, ← t2]
    rfl
  · show (X86.Pilot.PBModel.dupsL _ _ _).1 = _
    rw [hall, l1, ← t1]
    exact hs1.symm

/-! ## The node's `Fns.plan` -/

/-- The node's region of the model's. -/
def regionOf (r : X86.Pilot.PBModel.Region) : X86.Pilot.NodeAggModel.Region :=
  ⟨r.signers, r.dups, r.rawOrder, r.slots⟩

/-- **`Fns.plan` is the model's** (what the plan's x86 contract would give). -/
def PlanOk (F : X86.Pilot.NodeAggModel.Fns) : Prop :=
  ∀ raw children, (allOf raw children).length < umax → F.plan raw children = some (regionOf (X86.Pilot.PBModel.plan
    raw children))

/-- **The node's region** on typed claims' bytes, where `Fns.plan` is the model's: `formal/`'s coverage. -/
theorem planOk_eq {F : X86.Pilot.NodeAggModel.Fns} (hF : PlanOk F) {α : Type} [BEq α] [LawfulBEq α]
    (key : α → List UInt8) (hk : Function.Injective key) (raw : List α) (children : List (List α))
    (hN : (allOf (raw.map key) (children.map (List.map key))).length < umax) :
    let region := coveragePlan (declaredClaims key raw children) (pick raw (sortedFirsts key raw)) children
    ∃ r, F.plan (raw.map key) (children.map (List.map key)) = some r ∧
      r.rawOrder = sortedFirsts key raw ∧ r.signers = (declaredClaims key raw children).map key ∧
      r.dups = region.duplicates.map key ∧ r.slots = region.directSlots ++ region.childSlots.flatten :=
  ⟨_, hF _ _ hN, plan_eq key hk raw children hN⟩

end X86Bridge.Plan

end
