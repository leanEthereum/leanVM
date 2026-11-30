module

public import X86.Pilot.FvPHPush1

/-!
# `leanvm_fv_prove`'s guest: an `RHint` pushed to the last group, `HS` and `HintsAt`

`push_last`: the model's push to a last group of the same pc. `hs_push`: after the push's change (`PW`, the length
one more), with the stored `RHint`'s tag below 16 and its blocks the pending `F`, `HS` with nothing pending and the
hints' vector holding the pushed groups.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.DropCoord (bufB szOf capOf ptrOf lenOf SameB same_off mem_buf)
open X86.Pilot.Drop5 (same_word same_cap same_ptr bufB_congr)
open X86.Pilot.Drop4 (eAt vv rAt blks eblk ins rblk tg)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPCuts

@[expose] public section

theorem push_last {hs : List (Nat × List HintV)} (hne : hs ≠ []) {pc : Nat} (hl : (hs.getLast hne).1 = pc)
    (h : HintV) : pushHint hs pc h = hs.dropLast ++ [(pc, (hs.getLast hne).2 ++ [h])] := by
  unfold pushHint
  rw [List.getLast?_eq_some_getLast hne]
  simp only [hl, ↓reduceIte]

theorem distR_symm {b b' : BitVec 64 × Nat} (h : FvPPg.DistR b b') : FvPPg.DistR b' b := ⟨h.1.symm, h.2.symm⟩

section
variable [AllocModel] {m : MachineData}

/-- The groups' buffer, if any: owned, in `hbl`. -/
theorem hints_own {d : DataMem} {F : List (BitVec 64 × Nat)} {hs : List (Nat × List HintV)} (hS : HS m d F)
    (hh : HintsAt d (fa m 6384) hs) (h0 : capAt d (fa m 6384) ≠ 0) :
    bufB d (fa m 6384) = [(ptrAt d (fa m 6384), capAt d (fa m 6384) * 32)] ∧
      OwnF m d (ptrAt d (fa m 6384), capAt d (fa m 6384) * 32) := by
  have hw : word d (fa m 6384) ≠ 0 := fun e => h0 (by unfold capAt; rw [e]; rfl)
  have hv := (hh.vec.own h0).2.1
  have hb : bufB d (fa m 6384) = [(ptrAt d (fa m 6384), capAt d (fa m 6384) * 32)] := by
    unfold bufB szOf
    rw [show capOf d (fa m 6384) = word d (fa m 6384) from rfl, ite_eq_right_of_eq_false _ _ (eq_false hw)]
    show [(ptrAt d (fa m 6384), (live d (ptrAt d (fa m 6384))).getD 0)] = _
    rw [hv]; rfl
  refine ⟨hb, hS.own _ ?_⟩
  unfold hbl
  rw [show bufB d (fa m 6384) = _ from hb]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))

/-- **`HS` and `HintsAt` after a push to the last group.** -/
theorem hs_push {d d' : DataMem} {hs : List (Nat × List HintV)} {F : List (BitVec 64 × Nat)} {n' : Nat}
    (hS : HS m d F) (hh : HintsAt d (fa m 6384) hs) (hn : hs.length = n' + 1)
    (hroom : lenOf d (vv (eAt (ptrAt d (fa m 6384)) n')) <
      capAt d (vv (eAt (ptrAt d (fa m 6384)) n')))
    (hW : PW m d d' (rAt d (eAt (ptrAt d (fa m 6384)) n') (lenOf d (vv (eAt (ptrAt d (fa m 6384)) n'))))
      (vv (eAt (ptrAt d (fa m 6384)) n') + BitVec.ofNat 64 16))
    (hlen : lenOf d' (vv (eAt (ptrAt d (fa m 6384)) n')) = lenOf d (vv (eAt (ptrAt d (fa m 6384)) n')) + 1)
    (w6384 : word d' (fa m 6384) = word d (fa m 6384))
    (w6392 : word d' (fa m 6392) = word d (fa m 6392)) (w6400 : word d' (fa m 6400) = word d (fa m 6400))
    (w480 : word d' (fa m 480) = word d (fa m 480)) (w488 : word d' (fa m 488) = word d (fa m 488))
    (hlv : ∀ q, live d' q = live d q) (hkp : Kept d d')
    (htg : tg d' (rAt d (eAt (ptrAt d (fa m 6384)) n') (lenOf d (vv (eAt (ptrAt d (fa m 6384)) n')))) < 16)
    (hrb : rblk d' (rAt d (eAt (ptrAt d (fa m 6384)) n') (lenOf d (vv (eAt (ptrAt d (fa m 6384)) n')))) = F)
    {pc : Nat} (hpc : (hs.getLast (List.ne_nil_of_length_eq_add_one hn)).1 = pc) {h : HintV}
    (hdn : (∀ b ∈ F, SameB d d' b.1 b.2) →
      RDec d' (rAt d (eAt (ptrAt d (fa m 6384)) n') (lenOf d (vv (eAt (ptrAt d (fa m 6384)) n')))) h) :
    HS m d' [] ∧ HintsAt d' (fa m 6384) (pushHint hs pc h) := by
  have hne := List.ne_nil_of_length_eq_add_one hn
  generalize hP : ptrAt d (fa m 6384) = P at hroom hW hlen htg hrb hdn
  generalize hL : lenOf d (vv (eAt P n')) = L at hroom hW hlen htg hrb hdn
  have hcap0 : capAt d (fa m 6384) ≠ 0 := by have := hh.vec.le; rw [hh.len, hn] at this; omega
  obtain ⟨hHb, hE⟩ := hints_own hS hh hcap0
  rw [hP] at hHb hE
  have hown := hS.own
  have hdist := hS.dist
  have hbl_d : hbl m d = blks d P (n' + 1) ++ bufB d (fa m 6384) ++ bufB d (fa m 480) := by
    unfold hbl; rw [← hn, ← hh.len, len_fa, ← hP, ptr_fa]
  have hbl_d' : hbl m d' = blks d' P (n' + 1) ++ bufB d (fa m 6384) ++ bufB d (fa m 480) := by
    unfold hbl
    rw [w6392, w6400, ← hn, ← hh.len, len_fa, ← hP, ptr_fa,
      bufB_congr (s := fa m 6384) (by unfold capOf; exact w6384)
        (by unfold ptrOf; rw [FvPNode.fa_add]; exact w6392) (fun _ => hlv _),
      bufB_congr (s := fa m 480) (by unfold capOf; exact w480)
        (by unfold ptrOf; rw [FvPNode.fa_add]; exact w488) (fun _ => hlv _)]
  rw [hbl_d, hHb] at hown hdist
  have hB : ∀ b ∈ blks d P (n' + 1), OwnF m d b := fun b hb =>
    hown b (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb)))
  have hdA := (List.pairwise_append.mp hdist).1
  have hdB := (List.pairwise_append.mp hdA).1
  have hD := (List.pairwise_append.mp hdB).1
  have hED : ∀ b ∈ blks d P (n' + 1), FvPPg.DistR b (P, capAt d (fa m 6384) * 32) := fun b hb =>
    (List.pairwise_append.mp hdB).2.2 b hb _ (List.mem_singleton_self _)
  have hg : Drop4.Good d P (n' + 1) := by have := hh.good; rw [hP, hn] at this; exact this
  have hiv := hh.inner n' (by omega)
  rw [hP] at hiv
  obtain ⟨hivA, hivL⟩ := hiv
  have hc : capOf d (vv (eAt P n')) ≠ 0 := fun e => by
    have : capAt d (vv (eAt P n')) = 0 := by unfold capAt; rw [show word d (vv (eAt P n')) = 0 from e]; rfl
    omega
  have hcA : capAt d (vv (eAt P n')) ≠ 0 := by omega
  have hlvq := (hivA.own hcA).2.1
  have hsz : 40 * (L + 1) ≤ szOf d (ptrOf d (vv (eAt P n'))) := by
    show 40 * (L + 1) ≤ (live d (ptrAt d (vv (eAt P n')))).getD 0
    rw [hlvq]; show 40 * (L + 1) ≤ capAt d (vv (eAt P n')) * 40; omega
  have hE32 : 32 * (n' + 1) ≤ capAt d (fa m 6384) * 32 := by
    have := hh.vec.le; rw [hh.len, hn] at this; omega
  obtain ⟨heq, sAll, sR, hg', sB, sAny⟩ :=
    blks_push (E := (P, capAt d (fa m 6384) * 32)) hg hB hD hE rfl hE32 hED hc
    (by rw [hL]; exact hsz) (by rw [hL]; exact hW) (by rw [hL]; exact hlen) hlv
  rw [hL, hrb] at heq
  rw [hL] at sR
  -- the blocks: a permutation
  have hperm : (hbl m d' ++ []).Perm
      (blks d P (n' + 1) ++ [(P, capAt d (fa m 6384) * 32)] ++ bufB d (fa m 480) ++ F) := by
    rw [List.append_nil, hbl_d', heq, hHb, Drop4.blks_succ]
    unfold eblk
    rw [hL]
    rw [List.perm_iff_count]
    intro a
    simp only [List.count_append]
    omega
  have hown' : ∀ b ∈ hbl m d' ++ [], OwnF m d' b := fun b hb => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hown b (hperm.subset hb)
    exact ⟨h1, by rw [hlv]; exact h2, fun i hi => hkp _ (h3 i hi), h4, h5, h6, h7⟩
  have hdist' : (hbl m d' ++ []).Pairwise FvPPg.DistR := (List.Perm.pairwise_iff distR_symm hperm).mpr hdist
  refine ⟨⟨hown', hdist'⟩, ?_⟩
  rw [push_last hne hpc h]
  have hpd : ptrAt d' (fa m 6384) = P := by rw [ptr_fa, w6392, ← ptr_fa, hP]
  have hld : lenAt d' (fa m 6384) = lenAt d (fa m 6384) := by rw [len_fa, len_fa, w6400]
  have hcd : capAt d' (fa m 6384) = capAt d (fa m 6384) := by unfold capAt; rw [w6384]
  have hlen' : (hs.dropLast ++ [(pc, (hs.getLast hne).2 ++ [h])]).length = n' + 1 := by simp [hn]
  have hget : ∀ g (hg : g < n'), (hs.dropLast ++ [(pc, (hs.getLast hne).2 ++ [h])])[g]'(by omega) =
      hs[g]'(by omega) := fun g hg => by
    rw [List.getElem_append_left (by simp [hn]; omega), List.getElem_dropLast]
  have hgetL : (hs.dropLast ++ [(pc, (hs.getLast hne).2 ++ [h])])[n']'(by omega) =
      (pc, (hs.getLast hne).2 ++ [h]) := by
    rw [List.getElem_append_right (by simp [hn])]
    simp [hn]
  have hlast : hs[n']'(by omega) = hs.getLast hne := by rw [List.getLast_eq_getElem]; simp [hn]
  have sV : SameB d d' (vv (eAt P n')) 16 := by
    have := same_off sAll (o := 32 * n' + 8) (w := 16) (by omega)
    rwa [show vv (eAt P n') = P + BitVec.ofNat 64 (32 * n' + 8) by unfold vv eAt; rw [← add_ofNat_add]]
  have hcv : capOf d' (vv (eAt P n')) = capOf d (vv (eAt P n')) := same_cap sV (by omega)
  have hpv : ptrOf d' (vv (eAt P n')) = ptrOf d (vv (eAt P n')) := same_ptr sV (by omega)
  have hrA : ∀ j, rAt d' (eAt P n') j = rAt d (eAt P n') j := fun j => by unfold rAt; rw [hpv]
  have hlenL : lenOf d' (vv (eAt P n')) = L + 1 := hlen
  refine ⟨VecAt.keep hh.vec w6384 (by rw [hpd, hP]) hld hlv hkp, by rw [hld, hh.len, hlen', hn],
    fun g hg => ?_, ?_, fun b hb => ?_, fun h0 => absurd (hcd ▸ h0) hcap0, fun g hg => ?_, fun g hg => ?_, ?_⟩
  · rw [hpd]
    rw [hlen'] at hg
    have hs4 := same_off sAll (o := 32 * g) (w := 4) (by omega)
    rw [wordN_congr hs4]
    have := hh.pc g (by omega)
    rw [hP] at this
    rw [this]
    rcases Nat.lt_or_ge g n' with hg' | hg'
    · rw [hget g hg']
    · have : g = n' := by omega
      subst this
      rw [hgetL, hlast, hpc]
  · rw [hpd, hlen']
    intro i hi
    rcases Nat.lt_or_ge i n' with hi' | hi'
    · exact hg' i hi'
    · have : i = n' := by omega
      subst this
      refine ⟨fun h0 => absurd (hcv ▸ h0) hc, fun _ => ?_, fun j hj => ?_⟩
      · rw [hlenL, hpv]
        unfold szOf
        rw [hlv]
        exact hsz
      · rw [hlenL] at hj
        rw [hrA]
        rcases Nat.lt_or_ge j L with hj' | hj'
        · have h16 := (hg i (by omega)).2.2 j (by rw [hL]; exact hj')
          unfold tg at h16 ⊢
          rw [wordN_congr fun t ht => sR j hj' t (by omega)]
          exact h16
        · have : j = L := by omega
          subst this
          exact htg
  · rw [hpd, hlen'] at hb
    have hb' : b ∈ hbl m d' ++ [] := by
      rw [List.append_nil, hbl_d']
      exact List.mem_append_left _ (List.mem_append_left _ hb)
    exact (hown' b hb').2.2.2.2.2.1
  · rw [hpd]
    rw [hlen'] at hg
    rcases Nat.lt_or_ge g n' with hg' | hg'
    · have hs24 : SameB d d' (Drop4.vv (Drop4.eAt P g)) 24 := by
        have := same_off sAll (o := 32 * g + 8) (w := 24) (by omega)
        rwa [show Drop4.vv (Drop4.eAt P g) = P + BitVec.ofNat 64 (32 * g + 8) by
          unfold Drop4.vv Drop4.eAt; rw [← add_ofNat_add]]
      obtain ⟨iA, iL⟩ := hh.inner g (by omega)
      rw [hP] at iA iL
      have w0 := same_word hs24 (o := 0) (by omega)
      have w8 := same_word hs24 (o := 8) (by omega)
      have w16 := same_word hs24 (o := 16) (by omega)
      rw [BitVec.add_zero] at w0
      refine ⟨VecAt.keep iA w0 w8 (by unfold lenAt; rw [w16]) hlv hkp, ?_⟩
      unfold lenAt; rw [w16]
      show lenAt d _ = _
      rw [iL, hget g hg']
    · have : g = n' := by omega
      subst this
      have hcA' : capAt d' (vv (eAt P g)) = capAt d (vv (eAt P g)) := by
        unfold capAt; exact congrArg _ hcv
      have hpA' : ptrAt d' (vv (eAt P g)) = ptrAt d (vv (eAt P g)) := hpv
      refine ⟨⟨?_, by rw [hcA']; exact hivA.capOk, fun h0 => ?_⟩, ?_⟩
      · show lenOf d' _ ≤ _
        rw [hlenL, hcA']; omega
      · rw [hcA'] at h0 ⊢
        rw [hpA']
        obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hivA.own h0
        exact ⟨o1, by rw [hlv]; exact o2, fun i hi => hkp _ (o3 i hi), o4, o5, o6⟩
      · show lenOf d' _ = _
        rw [hlenL, hgetL, List.length_append, List.length_singleton, ← hlast, ← hivL]
        rw [← hL]
        rfl
  · rw [hlen'] at hg
    rcases Nat.lt_or_ge g n' with hg' | hg'
    · rw [hget g hg']; exact hh.pcLt g (by omega)
    · have : g = n' := by omega
      subst this
      rw [hgetL, ← hpc, ← hlast]
      exact hh.pcLt g (by omega)
  · -- every `RHint` decodes: the earlier ones kept, the new one `hdn`
    rw [hpd]
    have hdec := hh.dec
    rw [hP] at hdec
    have hgL : (hs.getLast hne).2.length = L := by
      rw [← hlast, ← hivL, ← hL]
      rfl
    have hQ : (ptrOf d (vv (eAt P n')), szOf d (ptrOf d (vv (eAt P n')))) ∈ blks d P (n' + 1) :=
      Drop4.mem_blks (Nat.lt_succ_self n') (List.mem_append_right _ (mem_buf hc))
    have hX := (List.pairwise_append.mp hdist).2.2
    have hF : ∀ b ∈ F, SameB d d' b.1 b.2 := fun b hb =>
      sAny b (hown b (List.mem_append_right _ hb))
        (distR_symm (hX _ (List.mem_append_left _ (List.mem_append_left _ hQ)) b hb))
        (distR_symm (hX _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))) b hb))
    refine hdec_last hn (fun g hgl j hj => ?_) (by rw [hrA, hgL]; exact hdn hF)
    rcases Nat.lt_or_ge g n' with hg' | hg'
    · refine hdec_pre (n := n') (by omega) hdec (fun i hi => hg i (by omega)) (fun g hg => ?_) (fun g hg => ?_)
        (fun b hb => ⟨sB b (List.mem_append_left _ hb), hlv _⟩) g hg' j hj
      · have := (hh.inner g hg).2
        rw [hP] at this
        exact this
      · have hs24 : SameB d d' (Drop4.vv (Drop4.eAt P g)) 24 := by
          have := same_off sAll (o := 32 * g + 8) (w := 24) (by omega)
          rwa [show Drop4.vv (Drop4.eAt P g) = P + BitVec.ofNat 64 (32 * g + 8) by
            unfold Drop4.vv Drop4.eAt; rw [← add_ofNat_add]]
        exact same_ptr hs24 (by omega)
    · have e : g = n' := by omega
      subst e
      have hj' : j < L := by
        rw [← hL]
        show j < lenAt d _
        rw [hivL]
        exact hj
      rw [hrA]
      have hjr : j ∈ List.range (lenOf d (vv (eAt P g))) := List.mem_range.mpr (by rw [hL]; exact hj')
      exact rdec_shift (hdec _ hgl j hj) (fun i hi => sR j hj' i hi) fun b hb =>
        ⟨sB b (List.mem_append_right _ (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨j, hjr, rfl⟩, hb⟩)), hlv _⟩

end

end

end X86.Pilot.FvPH
