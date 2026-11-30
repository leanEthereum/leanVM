module

public import X86.Pilot.FvPHN4
public import X86.Pilot.RHintDecode

/-!
# `leanvm_fv_prove`'s guest: the stored `RHint`s decode

`VFit`: an `RHint`'s vector's bytes inside its owned block. `RDec`: an `RHint` means a hint (`RHint.rhintOf` of its
view) and fits. `rdec_shift`: through a change keeping its 40 bytes (or copying them elsewhere) and its block.
`HDec`: every `RHint` of the hints' vector decodes to the model's. `hdec_nil`, `hdec_same`.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.DropCoord (bufB szOf capOf ptrOf lenOf mem_buf SameB same_off)
open X86.Pilot.Drop4 (eAt vv rAt blks eblk ins rblk)
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.FvPModel X86.Pilot.FvPCuts
open X86.Pilot.ADCallees (bytesAt)

@[expose] public section

section
variable [AllocModel]

/-- **An `RHint`'s vector within its block**: where its tag owns one, its bytes empty or inside the block. -/
def VFit (d : DataMem) (r : BitVec 64) : Prop :=
  ∀ o e, rhVec (Drop4.tg d r) = some (o, e) → e * lenOf d (r + BitVec.ofNat 64 o) = 0 ∨
    (capOf d (r + BitVec.ofNat 64 o) ≠ 0 ∧
      e * lenOf d (r + BitVec.ofNat 64 o) ≤ szOf d (ptrOf d (r + BitVec.ofNat 64 o)))

/-- **An `RHint` decoded** to `hv`, its vector inside its block. -/
def RDec (d : DataMem) (r : BitVec 64) (hv : HintV) : Prop :=
  RHint.rhintOf (rhView d r).1 (rhView d r).2 = (hv.w, hv.sizes, hv.name) ∧ VFit d r

omit [AllocModel] in
theorem bytesAt_shift {d d' : DataMem} {a a' : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    bytesAt d' a' n = bytesAt d a n := by
  unfold bytesAt
  exact List.map_congr_left fun i hi => by rw [h i (List.mem_range.mp hi)]

/-- **An `RHint` decoded at another address** (or the same): its 40 bytes copied, its owned block kept. -/
theorem rdec_shift {d d' : DataMem} {r r' : BitVec 64} {hv : HintV} (h : RDec d r hv)
    (hs : ∀ i < 40, d'.get? (r' + BitVec.ofNat 64 i) = d.get? (r + BitVec.ofNat 64 i))
    (hb : ∀ b ∈ rblk d r, SameB d d' b.1 b.2 ∧ live d' b.1 = live d b.1) : RDec d' r' hv := by
  obtain ⟨hd, hf⟩ := h
  have htg : Drop4.tg d' r' = Drop4.tg d r := by
    unfold Drop4.tg; rw [FvPHd.wordN_shift fun i hi => hs i (by omega)]
  have hw : ∀ o, o + 8 ≤ 40 → word d' (r' + BitVec.ofNat 64 o) = word d (r + BitVec.ofNat 64 o) := fun o ho =>
    FvPHd.word_shift fun i hi => by rw [← add_ofNat_add, ← add_ofNat_add]; exact hs _ (by omega)
  have hw4 : ∀ o, o ≤ 16 → capOf d' (r' + BitVec.ofNat 64 o) = capOf d (r + BitVec.ofNat 64 o) ∧
      ptrOf d' (r' + BitVec.ofNat 64 o) = ptrOf d (r + BitVec.ofNat 64 o) ∧
      lenOf d' (r' + BitVec.ofNat 64 o) = lenOf d (r + BitVec.ofNat 64 o) := fun o ho =>
    ⟨hw o (by omega), by unfold ptrOf; rw [← add_ofNat_add, ← add_ofNat_add]; exact hw _ (by omega),
      by unfold lenOf; rw [← add_ofNat_add, ← add_ofNat_add, hw _ (by omega)]⟩
  have hcls : ∀ o e, rhVec (Drop4.tg d r) = some (o, e) → Drop4.cls (Drop4.tg d r) = some o ∧ o ≤ 16 := by
    intro o e hv
    unfold rhVec at hv
    cases hcl : Drop4.cls (Drop4.tg d r) with
    | none => rw [hcl] at hv; cases hv
    | some c =>
      rw [hcl] at hv
      cases hv
      exact ⟨rfl, by rcases RHint.cls_val hcl with rfl | rfl <;> decide⟩
  have hsb : ∀ o, Drop4.cls (Drop4.tg d r) = some o → capOf d (r + BitVec.ofNat 64 o) ≠ 0 →
      SameB d d' (ptrOf d (r + BitVec.ofNat 64 o)) (szOf d (ptrOf d (r + BitVec.ofNat 64 o))) ∧
        live d' (ptrOf d (r + BitVec.ofNat 64 o)) = live d (ptrOf d (r + BitVec.ofNat 64 o)) := fun o hc h0 =>
    hb _ (by unfold rblk; rw [hc]; exact mem_buf h0)
  have hview : rhView d' r' = rhView d r := by
    unfold rhView
    rw [htg]
    cases hv : rhVec (Drop4.tg d r) with
    | none =>
      simp only
      rw [bytesAt_shift fun i hi => hs i hi]
    | some p =>
      obtain ⟨o, e⟩ := p
      obtain ⟨hc, ho⟩ := hcls o e hv
      simp only
      have hpo : ptrOf d (r + BitVec.ofNat 64 o) = word d (r + BitVec.ofNat 64 (o + 8)) := by
        unfold ptrOf; rw [← add_ofNat_add]
      have hlo : lenOf d (r + BitVec.ofNat 64 o) = (word d (r + BitVec.ofNat 64 (o + 16))).toNat := by
        unfold lenOf; rw [← add_ofNat_add]
      rw [bytesAt_shift (a := r) (a' := r') (n := o) fun i hi => hs i (by omega),
        bytesAt_shift (a := r + BitVec.ofNat 64 (o + 16)) (a' := r' + BitVec.ofNat 64 (o + 16)) (n := 24 - o)
          fun i hi => by rw [← add_ofNat_add, ← add_ofNat_add]; exact hs _ (by omega),
        hw (o + 8) (by omega), hw (o + 16) (by omega)]
      congr 1
      rcases hf o e hv with h0 | ⟨h0, hle⟩
      · rw [← hlo, h0]
        rfl
      · rw [← hpo]
        refine bytesAt_shift fun i hi => (hsb o hc h0).1 i ?_
        rw [← hlo] at hi
        omega
  refine ⟨by rw [hview]; exact hd, fun o e hv => ?_⟩
  rw [htg] at hv
  obtain ⟨hc, ho⟩ := hcls o e hv
  obtain ⟨c1, p1, l1⟩ := hw4 o ho
  rw [c1, p1, l1]
  rcases hf o e hv with h0 | ⟨h0, hle⟩
  · exact .inl h0
  · refine .inr ⟨h0, ?_⟩
    unfold szOf
    rw [(hsb o hc h0).2]
    exact hle

end

end

end X86.Pilot.FvPH
