module

public import X86.Auto.ProverStateV

/-!
# Bridges from the classic transcript contracts to the state's views

- `TEq`: two transcripts alike where `TAt` looks (the 25 lanes, the count); `absorb`/`observeAll` keep it, so a
  classic postcondition stated over the entry's state (`tOf`) gives the views' model value (`TAt.teq`, `teq_tOf`).
- `VecMov.ofOld`: the classic push-loop postcondition's block facts (`Old`, `LiveKeep`, the frame, `KeptOut`) as the
  stream's move.
- `PSV.groundOf`: the state's first word kept by a move writing only its last 232 bytes and other owned cells.
-/

namespace X86.Auto.V

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.PushKit X86.Pilot.ProverTr

@[expose] public section

/-- **Two transcripts alike where `TAt` looks**: the 25 lanes and the pending count. -/
def TEq (t t' : T) : Prop := (∀ j < 25, t.ln j = t'.ln j) ∧ t.n = t'.n

section
variable {t t' : T}

theorem stT_teq (h : TEq t t') : stT t = stT t' :=
  congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec (h.1 j.val j.isLt))

theorem absorb_teq (h : TEq t t') (c0 c1 tag : BitVec 64) : TEq (absorb t c0 c1 tag) (absorb t' c0 c1 tag) :=
  ⟨fun j hj => by simp only [absorb, h.2, stT_teq h, h.1 j hj], by simp only [absorb, h.2]⟩

theorem observeAll_teq (h : TEq t t') (xs : List (List (BitVec 64))) : TEq (observeAll t xs) (observeAll t' xs) := by
  induction xs generalizing t t' with
  | nil => exact h
  | cons x xs ih => exact ih (absorb_teq h _ _ _)

theorem TAt.teq {d : DataMem} {s : BitVec 64} (h : TAt d s t) (he : TEq t t') : TAt d s t' :=
  ⟨fun j hj => (h.1 j hj).trans (he.1 j hj), by rw [← he.2]; exact h.2⟩

/-- The entry's state read off memory is the views' model value. -/
theorem teq_tOf {d : DataMem} {s : BitVec 64} (h : TAt d s t) (hn : t.n < 2 ^ 64) : TEq (tOf d s) t :=
  ⟨fun j hj => h.1 j hj, by simp only [tOf]; rw [h.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]⟩

end

section
variable [AllocModel] {d d' : DataMem} {v : BitVec 64} {e : Nat} {F : List Rng}

/-- **The classic block facts as a move**: the new block's bytes the old block's or not data memory (`Old`), the
other registry entries kept (`LiveKeep`), the frame, data memory outside the old block kept (`KeptOut`). -/
theorem VecMov.ofOld
    (hold : ∀ i < capAt d' v * e, InRange (ptrAt d v) (blkAt d v e) (ptrAt d' v + BitVec.ofNat 64 i) ∨
      d.get? (ptrAt d' v + BitVec.ofNat 64 i) = none)
    (hlive : ∀ q, (d.get? q).isSome → ¬InRange (ptrAt d v) (blkAt d v e) q → AllocModel.live d' q = AllocModel.live d q)
    (hfr : SameOutside d d' fun q => (∃ c ∈ F, In c q) ∨ InRange (ptrAt d v) (blkAt d v e) q ∨
      InRange base size q ∨ d.get? q = none)
    (hko : ∀ q, ¬InRange (ptrAt d v) (blkAt d v e) q → (d.get? q).isSome → (d'.get? q).isSome) :
    VecMov d d' v e F := by
  refine ⟨hfr.mono fun a h => ?_, fun a ha => ?_, fun a hb hs => hko a (fun h => hb (inBlk_iff.mpr h)) hs,
    fun a hs hb => hlive a hs fun h => hb (inBlk_iff.mpr h)⟩
  · rcases h with h | h | h | h
    · exact .inr (.inl h)
    · exact .inl (inBlk_iff.mpr h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  · obtain ⟨b, hb, h⟩ := ha
    unfold blkCells at hb
    split at hb
    · cases hb
    · rw [List.mem_singleton.mp hb] at h
      obtain ⟨i, hi, rfl⟩ := in_off_eq h
      exact (hold i hi).imp_left inBlk_iff.mpr

variable {own ro : List Rng} {s : BitVec 64} {t : T} {xs : List (List (BitVec 64))}

/-- **The state's first word kept** by a move writing its last 232 bytes and other owned cells `G` (matched into
`I`, missing the state's cell `iS`). -/
theorem PSV.groundOf (hV : PSV d own ro s t xs) {iS : Nat} (hT : own[iS]? = some (s, 256)) {G : List Rng}
    (hm : VecMov d d' (vS s) 16 ((s + BitVec.ofNat 64 24, 232) :: G)) {I : List Nat} (hG : All2 (WIn own) I G)
    (hI : iS ∉ I) : word d' s = 0 := by
  have cS := hV.cell (c := (s, 256)) (List.mem_append_left _ (List.mem_of_getElem? hT))
  have hs0 : s.toNat + 256 ≤ 2 ^ 64 := cS.2.1
  have hS := hV.sepO
  rw [← hV.ps.ground]
  refine word_congr fun i hi => ?_
  have ha : In (s, 256) (s + BitVec.ofNat 64 i) := in_off _ (by omega)
  refine hm.keep (hV.sep.notBlk (List.mem_append_left _ (List.mem_of_getElem? hT)) ha) (fun ⟨c, hc, h'⟩ => ?_)
    (fun h' => not_in_apart cS.2.1 base_nw cS.2.2 ha h') (mapped_at cS.1 cS.2.1 ha)
  rcases List.mem_cons.mp hc with rfl | hc
  · have e : (s + BitVec.ofNat 64 24).toNat = s.toNat + 24 := toNat_add_ofNat _ _ (by omega)
    have h'' : InRange (s + BitVec.ofNat 64 24) 232 (s + BitVec.ofNat 64 i) := h'
    rw [inRange_iff (by rw [e]; omega), e, toNat_add_ofNat _ _ (by omega)] at h''
    omega
  · obtain ⟨j, hj, ⟨Y, hY, hw⟩⟩ := forall₂_mem hG hc
    have hYn := (hV.cell (c := Y) (List.mem_append_left _ (List.mem_of_getElem? hY))).2.1
    exact not_in_ap (hS.ap_own hT hY fun e => hI (e ▸ hj)) cS.2.1 hYn ha (in_wi hw hYn h')

end

end

end X86.Auto.V
