module

public import X86.Pilot.FvPHOwn3
public import X86.Pilot.FvPHDecH

/-!
# `leanvm_fv_prove`'s guest: the hints' loop's blocks through a change off them

`KeepF`: a change keeping every byte not data memory at the entry, the two vectors' headers and the registry (a
walk's frame writes, `Reader::fill`). `HS.keep`: `HS` and `HintsAt` through it (every byte they read but the headers
in an owned block).
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.DropCoord (bufB szOf capOf ptrOf SameB same_off)
open X86.Pilot.Drop5 (same_word)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPCuts

@[expose] public section

section
variable [AllocModel] {m : MachineData}

/-- **A change off the loop's blocks**: every byte not data memory at the entry, the vectors' headers, the registry
kept; data memory kept. -/
structure KeepF (m : MachineData) (d d' : DataMem) : Prop where
  fr : ∀ q, m.dmem.get? q = none → d'.get? q = d.get? q
  w480 : word d' (fa m 480) = word d (fa m 480)
  w488 : word d' (fa m 488) = word d (fa m 488)
  w6384 : word d' (fa m 6384) = word d (fa m 6384)
  w6392 : word d' (fa m 6392) = word d (fa m 6392)
  w6400 : word d' (fa m 6400) = word d (fa m 6400)
  lv : ∀ q, live d' q = live d q
  kp : Kept d d'

theorem own_same {d d' : DataMem} (hK : KeepF m d d') {b : BitVec 64 × Nat} (h : OwnF m d b) : SameB d d' b.1 b.2 :=
  fun i hi => hK.fr _ (h.2.2.2.2.2.2 i hi)

theorem own_keep {d d' : DataMem} (hK : KeepF m d d') {b : BitVec 64 × Nat} (h : OwnF m d b) : OwnF m d' b := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1, by rw [hK.lv]; exact h2, fun i hi => by rw [hK.fr _ (h7 i hi)]; exact h3 i hi, h4, h5, h6, h7⟩

/-- **`HS` and `HintsAt` through a change off the blocks.** -/
theorem HS.keep {d d' : DataMem} {F : List (BitVec 64 × Nat)} {hs : List (Nat × List HintV)} (hS : HS m d F)
    (hh : HintsAt d (fa m 6384) hs) (hK : KeepF m d d') :
    HS m d' F ∧ HintsAt d' (fa m 6384) hs ∧ hbl m d' = hbl m d := by
  have hown := hS.own
  have hp : ptrAt d' (fa m 6384) = ptrAt d (fa m 6384) := by rw [FvPH.ptr_fa, FvPH.ptr_fa]; exact hK.w6392
  have hl : lenAt d' (fa m 6384) = lenAt d (fa m 6384) := by rw [FvPH.len_fa, FvPH.len_fa]; exact congrArg _ hK.w6400
  have hc : capAt d' (fa m 6384) = capAt d (fa m 6384) := by unfold capAt; rw [hK.w6384]
  -- the groups' buffer holds the elements
  have hbuf : bufB d (fa m 6384) = if word d (fa m 6384) = 0 then [] else
      [(word d (fa m 6392), szOf d (word d (fa m 6392)))] := by rw [FvPH.bufB_fa]
  have hE : capAt d (fa m 6384) ≠ 0 → OwnF m d (ptrAt d (fa m 6384), capAt d (fa m 6384) * 32) := fun h0 => by
    have hw : word d (fa m 6384) ≠ 0 := fun e => h0 (by unfold capAt; rw [e]; rfl)
    have hm : (word d (fa m 6392), szOf d (word d (fa m 6392))) ∈ hbl m d ++ F := by
      unfold hbl; rw [hbuf, ite_eq_right_of_eq_false _ _ (eq_false hw)]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
    have := hown _ hm
    have hv := (hh.vec.own h0).2.1
    rw [FvPH.ptr_fa] at hv ⊢
    have hsz : szOf d (word d (fa m (6384 + 8))) = capAt d (fa m 6384) * 32 := by unfold szOf; rw [hv]; rfl
    rw [show (6384 + 8 : Nat) = 6392 from rfl] at hsz ⊢
    rw [hsz] at this
    exact this
  have hel : SameB d d' (ptrAt d (fa m 6384)) (32 * hs.length) := by
    by_cases h0 : capAt d (fa m 6384) = 0
    · have := hh.vec.le; rw [h0, hh.len] at this
      intro i hi; omega
    · have := hh.vec.le; rw [hh.len] at this
      exact fun i hi => own_same hK (hE h0) i (by dsimp only; rw [Nat.mul_comm]; omega)
  have hg := hh.good
  have hpg : ptrAt d (fa m 6384) = word d (fa m 6392) := by rw [FvPH.ptr_fa]
  have hng : hs.length = (word d (fa m 6400)).toNat := by rw [← hh.len, FvPH.len_fa]
  have hblk : ∀ b ∈ Drop4.blks d (ptrAt d (fa m 6384)) hs.length, SameB d d' b.1 b.2 ∧ live d' b.1 = live d b.1 :=
    fun b hb => by
      have hm : b ∈ hbl m d ++ F := by
        unfold hbl; rw [← hpg, ← hng]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb))
      exact ⟨own_same hK (hown b hm), hK.lv _⟩
  obtain ⟨hg', hbl'⟩ := Drop4.congr hg hel hblk
  have b1 : bufB d' (fa m 6384) = bufB d (fa m 6384) :=
    Drop5.bufB_congr (by unfold capOf; exact hK.w6384) (by unfold ptrOf; rw [FvPNode.fa_add]; exact hK.w6392)
      (fun _ => hK.lv _)
  have b2 : bufB d' (fa m 480) = bufB d (fa m 480) :=
    Drop5.bufB_congr (by unfold capOf; exact hK.w480) (by unfold ptrOf; rw [FvPNode.fa_add]; exact hK.w488)
      (fun _ => hK.lv _)
  have hhb : hbl m d' = hbl m d := by
    unfold hbl
    rw [b1, b2, hK.w6392, hK.w6400, ← hpg, ← hng, hbl']
  refine ⟨⟨fun b hb => ?_, ?_⟩, ⟨?_, by rw [hl]; exact hh.len, fun g hg0 => ?_, by rw [hp]; exact hg',
    fun b hb => ?_, fun h0 => by rw [hp]; exact hh.p8 (hc ▸ h0), fun g hg0 => ?_, hh.pcLt,
    dec_keep hh hp hel hblk⟩, hhb⟩
  · rw [hhb] at hb; exact own_keep hK (hown b hb)
  · rw [hhb]; exact hS.dist
  · exact VecAt.keep hh.vec hK.w6384 hp hl hK.lv hK.kp
  · rw [hp, wordN_congr (same_off hel (o := 32 * g) (w := 4) (by omega))]
    exact hh.pc g hg0
  · rw [hp, hbl'] at hb
    exact hh.pos b hb
  · rw [hp]
    have hs32 : SameB d d' (Drop4.eAt (ptrAt d (fa m 6384)) g) 32 := same_off hel (o := 32 * g) (by omega)
    have hv : SameB d d' (Drop4.vv (Drop4.eAt (ptrAt d (fa m 6384)) g)) 24 := same_off hs32 (o := 8) (by omega)
    have w0 := same_word hv (o := 0) (by omega)
    have w8 := same_word hv (o := 8) (by omega)
    have w16 := same_word hv (o := 16) (by omega)
    rw [BitVec.add_zero] at w0
    obtain ⟨iv, il⟩ := hh.inner g hg0
    refine ⟨VecAt.keep iv w0 w8 (by unfold lenAt; rw [w16]) hK.lv hK.kp, ?_⟩
    unfold lenAt; rw [w16]; exact il

end

end

end X86.Pilot.FvPH
