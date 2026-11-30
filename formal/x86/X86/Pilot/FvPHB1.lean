module

public import X86.Pilot.FvPHG2

/-!
# `leanvm_fv_prove`'s guest: the last group's buffer moved, the instructions and the pending vector

`vb_self`: the pending `RHint` vector's block read at the state `HS` holds in. `ops_move`: the instructions' vector
through `grow_one` on the last group's vector (`Mv`), its block among the blocks kept.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.DropCoord (bufB szOf capOf ptrOf lenOf mem_buf SameB)
open X86.Pilot.Drop4 (eAt vv rAt)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn

@[expose] public section

section
variable [AllocModel] {m : MachineData}

/-- The pending vector's block, read where `HS` holds. -/
theorem vb_self {d d' : DataMem} {cap ptr : BitVec 64} (h : HS m d' (vb d cap ptr)) : vb d' cap ptr = vb d cap ptr := by
  unfold vb at h ⊢
  by_cases h0 : cap = 0
  · simp only [h0, ite_true]
  · simp only [h0, ite_false] at h ⊢
    have := (h.own _ (List.mem_append_right _ (List.mem_singleton_self _))).2.1
    unfold szOf at this ⊢
    rw [this]
    rfl

/-- The instructions' buffer, if any, as a block. -/
theorem bufB480 {d : DataMem} {ops : List (List Nat)} (ho : OpsAt d (fa m 480) ops) (h0 : capAt d (fa m 480) ≠ 0) :
    bufB d (fa m 480) = [(ptrAt d (fa m 480), capAt d (fa m 480) * 40)] := by
  have hw : word d (fa m 480) ≠ 0 := fun e => h0 (by unfold capAt; rw [e]; rfl)
  have hv := (ho.vec.own h0).2.1
  unfold bufB szOf
  rw [show capOf d (fa m 480) = word d (fa m 480) from rfl, ite_eq_right_of_eq_false _ _ (eq_false hw)]
  show [(ptrAt d (fa m 480), (live d (ptrAt d (fa m 480))).getD 0)] = _
  rw [hv]; rfl

/-- **The instructions' vector** through `grow_one` on the last group's vector. -/
theorem ops_move {d d' : DataMem} {F : List (BitVec 64 × Nat)} {hs : List (Nat × List HintV)} {n' : Nat}
    {ops : List (List Nat)} (hS : HS m d F) (hh : HintsAt d (fa m 6384) hs) (hn : hs.length = n' + 1)
    (hM : Mv m d d' n') (h496 : word d' (fa m 496) = word d (fa m 496)) (ho : OpsAt d (fa m 480) ops) :
    OpsAt d' (fa m 480) ops := by
  obtain ⟨hR, hoR, -, -, hlv, hby, -⟩ := rest_of hS hh hn hM
  have hc : capAt d' (fa m 480) = capAt d (fa m 480) := by unfold capAt; rw [hM.w480]
  have hp : ptrAt d' (fa m 480) = ptrAt d (fa m 480) := by rw [ptr_fa, ptr_fa]; exact hM.w488
  have hl : lenAt d' (fa m 480) = lenAt d (fa m 480) := by rw [len_fa, len_fa]; exact congrArg _ h496
  have hle := hh.vec.le
  rw [hh.len, hn] at hle
  have hcap0 : capAt d (fa m 6384) ≠ 0 := by omega
  obtain ⟨hHb, hE⟩ := hints_own hS hh hcap0
  have hnw := hE.2.2.2.1
  dsimp only at hnw
  have hsame : capAt d (fa m 480) ≠ 0 → ∀ i < capAt d (fa m 480) * 40,
      d'.get? (ptrAt d (fa m 480) + BitVec.ofNat 64 i) = d.get? (ptrAt d (fa m 480) + BitVec.ofNat 64 i) := by
    intro h0 i hi
    have hb := bufB480 ho h0
    have hm : (ptrAt d (fa m 480), capAt d (fa m 480) * 40) ∈ Rb m d n' F := by
      unfold Rb; rw [hb]; simp
    refine hby _ hm i hi ?_
    unfold Rb at hR
    obtain ⟨h1, -, -⟩ := List.pairwise_append.mp hR
    obtain ⟨-, -, h2⟩ := List.pairwise_append.mp h1
    have hd := h2 (ptrAt d (fa m 6384), capAt d (fa m 6384) * 32) (by rw [hHb]; simp) _
      (by rw [hb]; exact List.mem_singleton_self _)
    have ha := ap_sub hd.2 hnw (o := 32 * n' + 8) (w := 16) (by omega) (by decide)
    rw [lastV_eq]
    exact not_inRange_of_apart ha.symm (hoR _ hm).2.2.2.1 (hnw.shift (by omega) (by decide)) hi
  refine ⟨vec_keep ho.vec hM.w480 hp hl (fun h0 => ?_) (fun h0 i hi => ?_), by rw [hl]; exact ho.len,
    fun j hj => ?_, by rw [hc, hp]; exact ho.al⟩
  · have hb := bufB480 ho h0
    exact hlv (ptrAt d (fa m 480), capAt d (fa m 480) * 40) (by unfold Rb; rw [hb]; simp)
  · rw [hsame h0 i hi]; exact (ho.vec.own h0).2.2.1 i hi
  · obtain ⟨o1, o2, o3⟩ := ho.op j hj
    have hle' := ho.vec.le
    have hl' := ho.len
    have hc0 : capAt d (fa m 480) ≠ 0 := by omega
    have hs40 : ∀ i < 40, d'.get? (ptrAt d (fa m 480) + BitVec.ofNat 64 (40 * j) + BitVec.ofNat 64 i) =
        d.get? (ptrAt d (fa m 480) + BitVec.ofNat 64 (40 * j) + BitVec.ofNat 64 i) := fun i hi => by
      rw [← add_ofNat_add]; exact hsame hc0 _ (by omega)
    rw [hp]
    exact ⟨(FvPHd.opAt_keep hs40).trans o1, FvPHd.opOk_keep o2 fun i hi => hs40 i (by omega), o3⟩

end

end

end X86.Pilot.FvPH
