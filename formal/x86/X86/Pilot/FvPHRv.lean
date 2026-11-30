module

public import X86.Pilot.FvPHCuts
public import X86.Pilot.RHintView

/-!
# `leanvm_fv_prove`'s guest: the record the push stores

`rv_lt`: its `u32`s below `2 ^ 32`. `vb_rv`: its vector's capacity and pointer words are the ones `VR` names;
`hb_of_vb`: that vector's block kept. `rec_keep`: `RecOk` through a change keeping the block. `rvOf_congr`: the
record through the frame's `u32`s and the registers it reads.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.DropCoord (szOf SameB)
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.FvPModel X86.Pilot.FvPCuts

@[expose] public section

section
variable [AllocModel] {m : MachineData}

omit [AllocModel] in
theorem rv_lt (m : MachineData) (dm : DataMem) (d : MachineData) {t : Nat} (ht : t < 2 ^ 32) :
    ∀ i < 10, (rvOf m dm d t).getD i 0 < 2 ^ 32 := by
  intro i hi
  have hb := (reg d .rbx).isLt
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [rvOf, lo32, List.getD_cons_zero, List.getD_cons_succ] <;> omega

omit [AllocModel] in
/-- **The vector's words**: its capacity and pointer, the ones `VR` names. -/
theorem vb_rv {dm : DataMem} {d : MachineData} {t : Nat} {cap ptr : BitVec 64} (hvr : VR d t cap ptr) {o e : Nat}
    (hv : rhVec t = some (o, e)) :
    rw64 (rvOf m dm d t) (o / 4) = cap.toNat ∧ BitVec.ofNat 64 (rw64 (rvOf m dm d t) (o / 4 + 2)) = ptr := by
  unfold rhVec at hv
  unfold VR at hvr
  cases hc : Drop4.cls t with
  | none => rw [hc] at hv; cases hv
  | some c =>
    rw [hc] at hv
    cases hv
    have hb := (reg d .rbx).isLt
    rcases RHint.cls_val hc with rfl | rfl
    · rw [hc] at hvr
      obtain ⟨h1, h2⟩ := hvr
      refine ⟨by rw [h1]; rfl, BitVec.eq_of_toNat_eq ?_⟩
      rw [BitVec.toNat_ofNat, h2]
      show (lo32 (reg d .r9) + 2 ^ 32 * lo32 (reg d .r11)) % 2 ^ 64 = _
      unfold lo32
      omega
    · rw [hc] at hvr
      obtain ⟨h1, h2⟩ := hvr
      refine ⟨by rw [h1]; rfl, ?_⟩
      rw [h2]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]
      show (lo32 (reg d .rbx) + 2 ^ 32 * ((reg d .rbx).toNat / 2 ^ 32)) % 2 ^ 64 = _
      unfold lo32
      omega

/-- **The vector's block kept**, in the form `rdec_of` and `rec_keep` ask. -/
theorem hb_of_vb {dm dm' dF : DataMem} {d : MachineData} {t : Nat} {cap ptr : BitVec 64} (hvr : VR d t cap ptr)
    (hb : ∀ b ∈ vb dm cap ptr, SameB dm dm' b.1 b.2 ∧ live dm' b.1 = live dm b.1) :
    ∀ o e, rhVec ((rvOf m dF d t).getD 0 0) = some (o, e) → rw64 (rvOf m dF d t) (o / 4) ≠ 0 →
      SameB dm dm' (BitVec.ofNat 64 (rw64 (rvOf m dF d t) (o / 4 + 2)))
        (szOf dm (BitVec.ofNat 64 (rw64 (rvOf m dF d t) (o / 4 + 2)))) ∧
      live dm' (BitVec.ofNat 64 (rw64 (rvOf m dF d t) (o / 4 + 2))) =
        live dm (BitVec.ofNat 64 (rw64 (rvOf m dF d t) (o / 4 + 2))) := by
  intro o e hv hc
  obtain ⟨h1, h2⟩ := vb_rv (m := m) (dm := dF) hvr hv
  rw [h2]
  have hcap : cap ≠ 0 := fun e0 => hc (by rw [h1, e0]; rfl)
  refine hb (ptr, szOf dm ptr) ?_
  unfold vb
  rw [ite_eq_right_of_eq_false _ _ (eq_false hcap)]
  exact List.mem_singleton_self _

/-- **A record through a change** keeping its vector's block. -/
theorem rec_keep {d d' : DataMem} {rv : List Nat} {hv : HintV} (h : RecOk d rv hv)
    (hb : ∀ o e, rhVec (rv.getD 0 0) = some (o, e) → rw64 rv (o / 4) ≠ 0 →
      SameB d d' (BitVec.ofNat 64 (rw64 rv (o / 4 + 2))) (szOf d (BitVec.ofNat 64 (rw64 rv (o / 4 + 2)))) ∧
        live d' (BitVec.ofNat 64 (rw64 rv (o / 4 + 2))) = live d (BitVec.ofNat 64 (rw64 rv (o / 4 + 2)))) :
    RecOk d' rv hv := by
  obtain ⟨w, hl, hlt, hr, hsrc, hvec⟩ := h
  have h0 : rv.getD 0 0 = w.getD 0 0 := hsrc (0, 0) List.mem_cons_self
  refine ⟨w, hl, hlt, hr, hsrc, fun o e hve => ?_⟩
  obtain ⟨hby, hfit⟩ := hvec o e hve
  have hs : ∀ i < e * rw64 rv (o / 4 + 4), d'.get? (BitVec.ofNat 64 (rw64 rv (o / 4 + 2)) + BitVec.ofNat 64 i) =
      d.get? (BitVec.ofNat 64 (rw64 rv (o / 4 + 2)) + BitVec.ofNat 64 i) := fun i hi => by
    rcases hfit with hz | ⟨hc, hle⟩
    · omega
    · exact (hb o e (by rw [h0]; exact hve) hc).1 i (by omega)
  refine ⟨by rw [bytesAt_shift hs]; exact hby, ?_⟩
  rcases hfit with hz | ⟨hc, hle⟩
  · exact .inl hz
  · refine .inr ⟨hc, ?_⟩
    unfold szOf
    rw [(hb o e (by rw [h0]; exact hve) hc).2]
    exact hle

omit [AllocModel] in
/-- The record through the frame's `u32`s and the registers it reads. -/
theorem rvOf_congr {dm dm' : DataMem} {d d' : MachineData} {t : Nat}
    (h64 : wordN dm' (fa m 64) 4 = wordN dm (fa m 64) 4) (h72 : wordN dm' (fa m 72) 4 = wordN dm (fa m 72) 4)
    (h8 : lo32 (reg d' .r8) = lo32 (reg d .r8)) (h9 : lo32 (reg d' .r9) = lo32 (reg d .r9))
    (h10 : lo32 (reg d' .r10) = lo32 (reg d .r10)) (h11 : lo32 (reg d' .r11) = lo32 (reg d .r11))
    (h13 : lo32 (reg d' .r13) = lo32 (reg d .r13)) (hbx : reg d' .rbx = reg d .rbx) :
    rvOf m dm' d' t = rvOf m dm d t := by
  unfold rvOf
  rw [h64, h72, h8, h9, h10, h11, h13, hbx]

end

end

end X86.Pilot.FvPH
