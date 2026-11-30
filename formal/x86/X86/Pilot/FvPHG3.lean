module

public import X86.Pilot.FvPHC5

/-!
# `leanvm_fv_prove`'s guest: the hint groups' elements at another address

`congrE_shift`, `congr_shift`: `Drop_4`'s facts and blocks of elements whose bytes were copied elsewhere, their
blocks' bytes and registry entries kept. `vec_shift`: a vector whose header was copied elsewhere.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.DropCoord (bufB szOf capOf ptrOf lenOf mem_buf SameB same_off)
open X86.Pilot.Drop4 (eAt vv rAt blks eblk ins rblk GoodE Good)

@[expose] public section

section
variable [AllocModel]

omit [AllocModel] in
/-- An element's vector's words, copied. -/
theorem vv_words {d d' : DataMem} {e e' : BitVec 64}
    (hs : ∀ i < 32, d'.get? (e' + BitVec.ofNat 64 i) = d.get? (e + BitVec.ofNat 64 i)) {o : Nat} (ho : o + 8 ≤ 24) :
    word d' (vv e' + BitVec.ofNat 64 o) = word d (vv e + BitVec.ofNat 64 o) :=
  FvPHd.word_shift fun i hi => by
    unfold vv
    rw [← add_ofNat_add, ← add_ofNat_add, ← add_ofNat_add, ← add_ofNat_add]
    exact hs _ (by omega)

/-- **An element's facts and blocks at another address**: its 32 bytes copied, its blocks' bytes and registry
entries kept. -/
theorem congrE_shift {d d' : DataMem} {e e' : BitVec 64} (hg : GoodE d e)
    (hs : ∀ i < 32, d'.get? (e' + BitVec.ofNat 64 i) = d.get? (e + BitVec.ofNat 64 i))
    (hb : ∀ b ∈ eblk d e, SameB d d' b.1 b.2 ∧ live d' b.1 = live d b.1) :
    GoodE d' e' ∧ eblk d' e' = eblk d e := by
  have hcv : capOf d' (vv e') = capOf d (vv e) := by
    have := vv_words hs (o := 0) (by omega)
    simp only [BitVec.add_zero] at this
    exact this
  have hpv : ptrOf d' (vv e') = ptrOf d (vv e) := vv_words hs (o := 8) (by omega)
  have hlv : lenOf d' (vv e') = lenOf d (vv e) := by unfold lenOf; rw [vv_words hs (o := 16) (by omega)]
  have hbv : capOf d (vv e) ≠ 0 → SameB d d' (ptrOf d (vv e)) (szOf d (ptrOf d (vv e))) ∧
      live d' (ptrOf d (vv e)) = live d (ptrOf d (vv e)) := fun h0 =>
    hb _ (List.mem_append_right _ (mem_buf h0))
  have hszv : capOf d (vv e) ≠ 0 → szOf d' (ptrOf d (vv e)) = szOf d (ptrOf d (vv e)) := fun h0 => by
    unfold szOf; rw [(hbv h0).2]
  have hia : ∀ j, rAt d' e' j = rAt d e j := fun j => by unfold rAt; rw [hpv]
  have hsr : ∀ j < lenOf d (vv e), SameB d d' (rAt d e j) 40 := by
    intro j hj
    have h0 : capOf d (vv e) ≠ 0 := fun h => by rw [hg.1 h] at hj; omega
    have h1 := hg.2.1 h0
    exact same_off (hbv h0).1 (by omega)
  have hin : ∀ j < lenOf d (vv e), rblk d' (rAt d e j) = rblk d (rAt d e j) := fun j hj =>
    Drop4.congrR (hsr j hj) fun b hb' => (hb b (List.mem_append_left _ (Drop4.mem_ins hj hb'))).2
  have hins : ins d' e' (lenOf d (vv e)) = ins d e (lenOf d (vv e)) := by
    unfold ins
    congr 1
    refine List.map_congr_left fun j hj => ?_
    rw [hia]
    exact hin j (List.mem_range.mp hj)
  have hbuf : bufB d' (vv e') = bufB d (vv e) := by
    unfold bufB
    rw [hcv, hpv]
    by_cases h0 : capOf d (vv e) = 0
    · simp only [h0, ↓reduceIte]
    · simp only [h0, ↓reduceIte, hszv h0]
  refine ⟨⟨fun h => ?_, fun h => ?_, fun j hj => ?_⟩, ?_⟩
  · rw [hlv]; exact hg.1 (hcv ▸ h)
  · rw [hcv] at h; rw [hlv, hpv, hszv h]; exact hg.2.1 h
  · rw [hlv] at hj
    rw [hia]
    unfold Drop4.tg; rw [wordN_congr fun i hi => hsr j hj i (by omega)]
    exact hg.2.2 j hj
  · unfold eblk
    rw [hlv, hins, hbuf]

/-- **`Drop_4`'s facts and blocks of `n` elements copied** from `p` to `p'`. -/
theorem congr_shift {d d' : DataMem} {p p' : BitVec 64} {n : Nat} (hg : Good d p n)
    (hs : ∀ i < 32 * n, d'.get? (p' + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i))
    (hb : ∀ b ∈ blks d p n, SameB d d' b.1 b.2 ∧ live d' b.1 = live d b.1) :
    Good d' p' n ∧ blks d' p' n = blks d p n := by
  have hE : ∀ i < n, GoodE d' (eAt p' i) ∧ eblk d' (eAt p' i) = eblk d (eAt p i) := fun i hi =>
    congrE_shift (hg i hi) (fun t ht => by
        unfold eAt
        rw [← add_ofNat_add, ← add_ofNat_add]
        exact hs _ (by omega))
      fun b hb' => hb b (Drop4.mem_blks hi hb')
  refine ⟨fun i hi => (hE i hi).1, ?_⟩
  unfold blks
  congr 1
  exact List.map_congr_left fun i hi => (hE i (List.mem_range.mp hi)).2

/-- **A vector whose header was copied** from `v` to `v'`: its block's registry entry and mapping kept, the block
apart from the new header. -/
theorem vec_shift {d d' : DataMem} {v v' : BitVec 64} {e : Nat} (h : VecAt d v e)
    (hw : ∀ i < 24, d'.get? (v' + BitVec.ofNat 64 i) = d.get? (v + BitVec.ofNat 64 i))
    (hlive : capAt d v ≠ 0 → live d' (ptrAt d v) = live d (ptrAt d v))
    (hmap : capAt d v ≠ 0 → Mapped d' (ptrAt d v) (capAt d v * e))
    (hap : capAt d v ≠ 0 → Apart (ptrAt d v) (capAt d v * e) v' 24) :
    VecAt d' v' e ∧ capAt d' v' = capAt d v ∧ ptrAt d' v' = ptrAt d v ∧ lenAt d' v' = lenAt d v := by
  have ww : ∀ o, o + 8 ≤ 24 → word d' (v' + BitVec.ofNat 64 o) = word d (v + BitVec.ofNat 64 o) := fun o ho =>
    FvPHd.word_shift fun i hi => by rw [← add_ofNat_add, ← add_ofNat_add]; exact hw _ (by omega)
  have hc : capAt d' v' = capAt d v := by unfold capAt; simpa using congrArg BitVec.toNat (ww 0 (by omega))
  have hp : ptrAt d' v' = ptrAt d v := ww 8 (by omega)
  have hl : lenAt d' v' = lenAt d v := by unfold lenAt; rw [ww 16 (by omega)]
  refine ⟨⟨by rw [hl, hc]; exact h.le, by rw [hc]; exact h.capOk, fun h0 => ?_⟩, hc, hp, hl⟩
  rw [hc] at h0 ⊢
  rw [hp]
  obtain ⟨o1, o2, -, o4, o5, -⟩ := h.own h0
  exact ⟨o1, by rw [hlive h0]; exact o2, hmap h0, o4, o5, hap h0⟩

end

end

end X86.Pilot.FvPH
