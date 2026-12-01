module

public import X86.Pilot.FvPHKeep
public import X86.Pilot.FvPGOpKit

/-!
# `leanvm_fv_prove`'s guest: the hints' loop's kit

`hprot`: the frame's words the loop keeps (region 0's ranges). `keepF_fw`: a walk's writes in region 0 off them are a
change off the blocks (`KeepF`); `hl_fw`: `HL`, `HS` and the hints' pointer's copy at 24 through them. `ops_own`: the
instructions' block owned.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.DropCoord (bufB szOf)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPG (FW offL offL_spec fw_word fw_wordN fw_ne fw_data fa_eq prot)

@[expose] public section

/-- The frame's words the hints' loop keeps, as region 0's ranges: the instructions' loop's, the copy at 24, the
hints' header. -/
def hprot : List (Nat × Nat) := prot ++ [(40, 48), (6400, 6424)]

section
variable [XHostV] [AllocModel] {K Kn : Nat} {M : Ms} {m : MachineData}

omit [XHostV] [AllocModel] in
theorem hp_mem {r : Nat × Nat} (h : r ∈ prot ∨ r = (40, 48) ∨ r = (6400, 6424)) : r ∈ hprot := by
  unfold hprot; rcases h with h | h | h
  · exact List.mem_append_left _ h
  · subst h; simp
  · subst h; simp

/-- **A walk's writes off the loop's words** are a change off the blocks. -/
theorem keepF_fw (hpre : Pre K Kn M m) {d d' : DataMem} {lim : List (Nat × Nat × Nat)}
    (hs : SameOutside d d' (FW m lim)) (hl : offL hprot lim = true) (hk : Kept d d') : KeepF m d d' := by
  have hl8 : ∀ p ∈ lim, 8 ≤ p.2.1 ∧ p.2.2 ≤ 19624 := fun p hp =>
    ⟨(offL_spec hl p hp).1, (offL_spec hl p hp).2.1⟩
  have m8 : ((496, 520) : Nat × Nat) ∈ hprot := hp_mem (.inl (by simp [prot]))
  have mh : ((6400, 6424) : Nat × Nat) ∈ hprot := hp_mem (.inr (.inr rfl))
  refine ⟨fun q hq => hs q fun h => ?_, fw_word hpre hs hl m8 (o := 480) (by decide) (by decide) (by decide),
    fw_word hpre hs hl m8 (o := 488) (by decide) (by decide) (by decide),
    fw_word hpre hs hl mh (o := 6384) (by decide) (by decide) (by decide),
    fw_word hpre hs hl mh (o := 6392) (by decide) (by decide) (by decide),
    fw_word hpre hs hl mh (o := 6400) (by decide) (by decide) (by decide),
    congrFun (live_congr fun j hj => hs (base + BitVec.ofNat 64 j) fun hq => (fw_data hpre hq hl8).2 j hj rfl), hk⟩
  have := (fw_data hpre h hl8).1
  rw [hq] at this
  cases this

omit [XHostV] in
/-- The instructions' block, if any: owned. -/
theorem ops_own {d : DataMem} {F : List (BitVec 64 × Nat)} (hS : HS m d F) {ops : List (List Nat)}
    (ho : OpsAt d (fa m 480) ops) (hc : capAt d (fa m 480) ≠ 0) :
    OwnF m d (ptrAt d (fa m 480), capAt d (fa m 480) * 40) := by
  have hw : word d (fa m 480) ≠ 0 := fun e => hc (by unfold capAt; rw [e]; rfl)
  have hm : (word d (fa m 488), szOf d (word d (fa m 488))) ∈ hbl m d ++ F := by
    unfold hbl; rw [bufB_fa d 480, ite_eq_right_of_eq_false _ _ (eq_false hw)]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
  have := hS.own _ hm
  have hv := (ho.vec.own hc).2.1
  rw [ptr_fa] at hv ⊢
  have hsz : szOf d (word d (fa m (480 + 8))) = capAt d (fa m 480) * 40 := by unfold szOf; rw [hv]; rfl
  rw [show (480 + 8 : Nat) = 488 from rfl] at hsz ⊢
  rw [hsz] at this
  exact this

/-- **`HL`, `HS` and the copy at 24 through a walk's writes** off the loop's words. -/
theorem hl_fw (hpre : Pre K Kn M m) {j : Nat} {hd : List Nat} {ops : List (List Nat)} {l : Nat}
    {hs : List (Nat × List HintV)} {rest : List UInt8} {F : List (BitVec 64 × Nat)} {d d' : DataMem}
    (h : HL m j hd ops l hs rest d) (hS : HS m d F) {lim : List (Nat × Nat × Nat)}
    (hs' : SameOutside d d' (FW m lim)) (hl : offL hprot lim = true) (hk : Kept d d') :
    HL m j hd ops l hs rest d' ∧ HS m d' F ∧ word d' (fa m 24) = word d (fa m 24) := by
  have hl8 : ∀ p ∈ lim, 8 ≤ p.2.1 ∧ p.2.2 ≤ 19624 := fun p hp =>
    ⟨(offL_spec hl p hp).1, (offL_spec hl p hp).2.1⟩
  have hK := keepF_fw hpre hs' hl hk
  obtain ⟨hS', hh', -⟩ := HS.keep hS h.hints hK
  have m1 : ((48, 56) : Nat × Nat) ∈ hprot := hp_mem (.inl (by simp [prot]))
  have m2 : ((64, 72) : Nat × Nat) ∈ hprot := hp_mem (.inl (by simp [prot]))
  have m3 : ((104, 112) : Nat × Nat) ∈ hprot := hp_mem (.inl (by simp [prot]))
  have m4 : ((120, 124) : Nat × Nat) ∈ hprot := hp_mem (.inl (by simp [prot]))
  have m5 : ((128, 132) : Nat × Nat) ∈ hprot := hp_mem (.inl (by simp [prot]))
  have m6 : ((272, 280) : Nat × Nat) ∈ hprot := hp_mem (.inl (by simp [prot]))
  have m7 : ((280, 288) : Nat × Nat) ∈ hprot := hp_mem (.inl (by simp [prot]))
  have m8 : ((496, 520) : Nat × Nat) ∈ hprot := hp_mem (.inl (by simp [prot]))
  have m9 : ((40, 48) : Nat × Nat) ∈ hprot := hp_mem (.inr (.inl rfl))
  obtain ⟨hw, h112, h104⟩ := h.hd
  refine ⟨⟨h.run, h.lt, ⟨hw.keep hs' fun p hp' j hj hq => ?_, ?_, ?_⟩,
    FvPG.OpsAt.keep h.ops hs' (fun j hj hq => ?_) (fun hc0 j hj hq => ?_) hK.lv hk, hh'⟩, hS',
    fw_word hpre hs' hl m9 (o := 24) (by decide) (by decide) (by decide)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl
    · exact fw_ne hpre hq hl m1 (j := 32 + j) (by omega) (by omega) (by omega) (fa_eq m 32 j)
    · exact fw_ne hpre hq hl m2 (j := 48 + j) (by omega) (by omega) (by omega) (fa_eq m 48 j)
    · exact fw_ne hpre hq hl m3 (j := 88 + j) (by omega) (by omega) (by omega) (fa_eq m 88 j)
    · exact fw_ne hpre hq hl m6 (j := 256 + j) (by omega) (by omega) (by omega) (fa_eq m 256 j)
    · exact fw_ne hpre hq hl m7 (j := 264 + j) (by omega) (by omega) (by omega) (fa_eq m 264 j)
  · exact (fw_wordN hpre hs' hl m5 (o := 112) (by decide) (by decide) (by decide)).trans h112
  · exact (fw_wordN hpre hs' hl m4 (o := 104) (by decide) (by decide) (by decide)).trans h104
  · exact fw_ne hpre hq hl m8 (j := 480 + j) (by omega) (by omega) (by omega) (FvPNode.fa_add m 480 j)
  · have := (ops_own hS h.ops hc0).2.2.2.2.2.2 j hj
    have hd0 := (fw_data hpre hq hl8).1
    rw [this] at hd0
    cases hd0

end

end

end X86.Pilot.FvPH
