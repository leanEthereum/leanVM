module

public import X86.Pilot.FvPHN1

/-!
# `leanvm_fv_prove`'s guest: a new group's element stored, `HS` and `HintsAt`

`push_new`: with no last group of the pc, `pushHint` appends a group. `el_new`: the new element's vector (capacity and
length 1, the block `R`). `hs_new`: after the element is stored and the count raised, `HS` with nothing pending and the
hints' vector holding the new group.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.DropCoord (bufB szOf capOf ptrOf lenOf SameB same_off mem_buf)
open X86.Pilot.Drop5 (same_word same_ptr bufB_congr)
open X86.Pilot.Drop4 (eAt vv rAt blks eblk ins rblk)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPCuts

@[expose] public section

theorem push_new {hs : List (Nat × List HintV)} {pc : Nat} (hnw : ∀ hne : hs ≠ [], (hs.getLast hne).1 ≠ pc)
    (h : HintV) : pushHint hs pc h = hs ++ [(pc, [h])] := by
  unfold pushHint
  cases hl : hs.getLast? with
  | none => rfl
  | some x =>
    obtain ⟨p, l⟩ := x
    have hne : hs ≠ [] := fun e => by rw [e] at hl; cases hl
    have hx : hs.getLast hne = (p, l) := by
      rw [List.getLast?_eq_some_getLast hne] at hl
      exact Option.some.inj hl
    have hp : p ≠ pc := by have := hnw hne; rw [hx] at this; exact this
    simp only [hp, ↓reduceIte]

/-- The new element's vector: capacity 1, pointer `R`, length 1. -/
theorem el_new {d' : DataMem} {e R : BitVec 64} (hc1 : word d' (e + BitVec.ofNat 64 8) = 1#64)
    (hp : word d' (e + BitVec.ofNat 64 16) = R) (hl1 : word d' (e + BitVec.ofNat 64 24) = 1#64) :
    capOf d' (vv e) = 1#64 ∧ ptrOf d' (vv e) = R ∧ lenOf d' (vv e) = 1 := by
  have hvv : ∀ o, vv e + BitVec.ofNat 64 o = e + BitVec.ofNat 64 (8 + o) := fun o => by
    unfold vv; rw [← add_ofNat_add]
  refine ⟨?_, by unfold ptrOf; rw [hvv]; exact hp, by unfold lenOf; rw [hvv, hl1]; rfl⟩
  unfold capOf
  have := hvv 0
  rw [BitVec.add_zero] at this
  rw [this]
  exact hc1

section
variable [AllocModel] {m : MachineData}

/-- **`HS` and `HintsAt` after a new group's element is stored.** -/
theorem hs_new {d d' : DataMem} {hs : List (Nat × List HintV)} {cap ptr R : BitVec 64}
    (hS : HS m d (vb d cap ptr ++ [(R, 40)])) (hh : HintsAt d (fa m 6384) hs)
    (hroom : hs.length < capAt d (fa m 6384)) (htg : Drop4.tg d R < 16) (hrb : rblk d R = vb d cap ptr)
    (hW : ∀ q, m.dmem.get? q = none → ¬InRange (eAt (ptrAt d (fa m 6384)) hs.length) 32 q →
      d'.get? q = d.get? q)
    {pc : Nat} (hpc : wordN d' (eAt (ptrAt d (fa m 6384)) hs.length) 4 = BitVec.ofNat 64 pc)
    (hc1 : word d' (eAt (ptrAt d (fa m 6384)) hs.length + BitVec.ofNat 64 8) = 1#64)
    (hp : word d' (eAt (ptrAt d (fa m 6384)) hs.length + BitVec.ofNat 64 16) = R)
    (hl1 : word d' (eAt (ptrAt d (fa m 6384)) hs.length + BitVec.ofNat 64 24) = 1#64)
    (w6384 : word d' (fa m 6384) = word d (fa m 6384)) (w6392 : word d' (fa m 6392) = word d (fa m 6392))
    (w6400 : word d' (fa m 6400) = BitVec.ofNat 64 (hs.length + 1))
    (w480 : word d' (fa m 480) = word d (fa m 480)) (w488 : word d' (fa m 488) = word d (fa m 488))
    (hlv : ∀ q, live d' q = live d q) (hkp : Kept d d') (hpc32 : pc < 2 ^ 32) (h : HintV) (hdn : RDec d R h) :
    HS m d' [] ∧ HintsAt d' (fa m 6384) (hs ++ [(pc, [h])]) := by
  have hcapOk := hh.vec.capOk
  have hcap0 : capAt d (fa m 6384) ≠ 0 := by omega
  obtain ⟨hHb, hE⟩ := hints_own hS hh hcap0
  generalize hP : ptrAt d (fa m 6384) = P at hW hpc hc1 hp hl1 hHb hE
  have hown := hS.own
  have hdist := hS.dist
  have hbl_d : hbl m d = blks d P hs.length ++ bufB d (fa m 6384) ++ bufB d (fa m 480) := by
    unfold hbl; rw [← hh.len, len_fa, ← hP, ptr_fa]
  have b84 : bufB d' (fa m 6384) = bufB d (fa m 6384) :=
    bufB_congr w6384 (by unfold ptrOf; rw [FvPNode.fa_add]; exact w6392) fun _ => hlv _
  have b80 : bufB d' (fa m 480) = bufB d (fa m 480) :=
    bufB_congr w480 (by unfold ptrOf; rw [FvPNode.fa_add]; exact w488) fun _ => hlv _
  have hn1 : (BitVec.ofNat 64 (hs.length + 1)).toNat = hs.length + 1 := by
    rw [BitVec.toNat_ofNat]; omega
  have hbl_d' : hbl m d' = blks d' P (hs.length + 1) ++ bufB d (fa m 6384) ++ bufB d (fa m 480) := by
    unfold hbl
    rw [w6392, w6400, hn1, ← ptr_fa, hP, b84, b80]
  rw [hbl_d, hHb] at hown hdist
  have hB : ∀ b ∈ blks d P hs.length, OwnF m d b := fun b hb =>
    hown b (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb)))
  have hR : OwnF m d (R, 40) :=
    hown _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have hdA := (List.pairwise_append.mp hdist)
  have hdB := (List.pairwise_append.mp hdA.1).1
  have hED : ∀ b ∈ blks d P hs.length, FvPPg.DistR b (P, capAt d (fa m 6384) * 32) := fun b hb =>
    (List.pairwise_append.mp hdB).2.2 b hb _ (List.mem_singleton_self _)
  have hRE : FvPPg.DistR (R, 40) (P, capAt d (fa m 6384) * 32) :=
    distR_symm (hdA.2.2 _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))) _
      (List.mem_append_right _ (List.mem_singleton_self _)))
  have hg : Drop4.Good d P hs.length := by have := hh.good; rw [hP] at this; exact this
  obtain ⟨heq, sEl, hg', sR, sB, sAny⟩ := blks_new hg hB hE rfl (by dsimp only; omega) hED hR hRE hW hc1 hp hl1 hlv
  rw [hrb] at heq
  have hperm : (hbl m d' ++ []).Perm (blks d P hs.length ++ [(P, capAt d (fa m 6384) * 32)] ++ bufB d (fa m 480) ++
      (vb d cap ptr ++ [(R, 40)])) := by
    rw [List.append_nil, hbl_d', heq, hHb]
    rw [List.perm_iff_count]
    intro a
    simp only [List.count_append]
    omega
  have hown' : ∀ b ∈ hbl m d' ++ [], OwnF m d' b := fun b hb => by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hown b (hperm.subset hb)
    exact ⟨h1, by rw [hlv]; exact h2, fun i hi => hkp _ (h3 i hi), h4, h5, h6, h7⟩
  have hdist' : (hbl m d' ++ []).Pairwise FvPPg.DistR := (List.Perm.pairwise_iff distR_symm hperm).mpr hdist
  refine ⟨⟨hown', hdist'⟩, ?_⟩
  obtain ⟨ec, ep, el⟩ := el_new hc1 hp hl1
  have hpd : ptrAt d' (fa m 6384) = P := by rw [ptr_fa, w6392, ← ptr_fa, hP]
  have hcd : capAt d' (fa m 6384) = capAt d (fa m 6384) := by unfold capAt; rw [w6384]
  have hld : lenAt d' (fa m 6384) = hs.length + 1 := by rw [len_fa, w6400, hn1]
  have hlen' : (hs ++ [(pc, [h])]).length = hs.length + 1 := by simp
  have hget : ∀ g (hg : g < hs.length), (hs ++ [(pc, [h])])[g]'(by simp; omega) = hs[g] := fun g hg =>
    List.getElem_append_left hg
  have hgetL : (hs ++ [(pc, [h])])[hs.length]'(by simp) = (pc, [h]) := by simp
  have hszR : szOf d' R = 40 := by unfold szOf; rw [hlv, hR.2.1]; rfl
  have htg' : Drop4.tg d' R < 16 := by
    unfold Drop4.tg at htg ⊢; rw [wordN_congr fun i hi => sR i (by omega)]; exact htg
  have hr0 : rAt d' (eAt P hs.length) 0 = R := by
    unfold rAt; rw [ep, show BitVec.ofNat 64 (40 * 0) = 0#64 from rfl, BitVec.add_zero]
  refine ⟨⟨by rw [hld, hcd]; omega, by rw [hcd]; exact hcapOk, fun h0 => ?_⟩, by rw [hld, hlen'],
    fun g hg => ?_, ?_, fun b hb => ?_, fun h0 => absurd (hcd ▸ h0) hcap0, fun g hg => ?_, fun g hg => ?_, ?_⟩
  · rw [hcd] at h0 ⊢
    rw [hpd]
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hh.vec.own h0
    rw [hP] at o1 o2 o3 o4 o5 o6
    exact ⟨o1, by rw [hlv]; exact o2, fun i hi => hkp _ (o3 i hi), o4, o5, o6⟩
  · rw [hpd]
    rw [hlen'] at hg
    rcases Nat.lt_or_ge g hs.length with hg' | hg'
    · rw [wordN_congr (same_off sEl (o := 32 * g) (w := 4) (by omega)), hget g hg']
      have := hh.pc g hg'
      rw [hP] at this
      exact this
    · have e : g = hs.length := by omega
      subst e
      rw [hgetL]
      exact hpc
  · rw [hpd, hlen']
    intro i hi
    rcases Nat.lt_or_ge i hs.length with hi' | hi'
    · exact hg' i hi'
    · have e : i = hs.length := by omega
      subst e
      refine ⟨fun h0 => absurd (ec ▸ h0) (by decide), fun _ => ?_, fun j hj => ?_⟩
      · rw [el, ep, hszR]; decide
      · rw [el] at hj
        have e : j = 0 := by omega
        subst e
        rw [hr0]
        exact htg'
  · rw [hpd, hlen'] at hb
    have hb' : b ∈ hbl m d' ++ [] := by
      rw [List.append_nil, hbl_d']
      exact List.mem_append_left _ (List.mem_append_left _ hb)
    exact (hown' b hb').2.2.2.2.2.1
  · rw [hpd]
    rw [hlen'] at hg
    rcases Nat.lt_or_ge g hs.length with hg' | hg'
    · have hs24 : SameB d d' (vv (eAt P g)) 24 := by
        have := same_off sEl (o := 32 * g + 8) (w := 24) (by omega)
        rwa [show vv (eAt P g) = P + BitVec.ofNat 64 (32 * g + 8) by unfold vv eAt; rw [← add_ofNat_add]]
      obtain ⟨iA, iL⟩ := hh.inner g hg'
      rw [hP] at iA iL
      have w0 := same_word hs24 (o := 0) (by omega)
      have w8 := same_word hs24 (o := 8) (by omega)
      have w16 := same_word hs24 (o := 16) (by omega)
      rw [BitVec.add_zero] at w0
      refine ⟨VecAt.keep iA w0 w8 (by unfold lenAt; rw [w16]) hlv hkp, ?_⟩
      unfold lenAt; rw [w16]
      show lenAt d _ = _
      rw [iL, hget g hg']
    · have e : g = hs.length := by omega
      subst e
      have hcA : capAt d' (vv (eAt P hs.length)) = 1 := by unfold capAt; rw [show word d' _ = _ from ec]; rfl
      have hpA : ptrAt d' (vv (eAt P hs.length)) = R := ep
      have hlA : lenAt d' (vv (eAt P hs.length)) = 1 := el
      refine ⟨⟨by rw [hlA, hcA]; exact Nat.le_refl 1, by rw [hcA]; decide, fun _ => ?_⟩,
        by rw [hlA, hgetL]; rfl⟩
      rw [hcA, hpA]
      obtain ⟨h1, h2, h3, h4, h5, -, -⟩ := hR
      refine ⟨h1, by rw [hlv]; exact h2, fun i hi => hkp _ (h3 i hi), h4, h5, ?_⟩
      have := Apart.shift hRE.2 h4 hE.2.2.2.1 (o := 0) (m := 40) (o' := 32 * hs.length + 8) (m' := 24)
        (by show 0 + 40 ≤ 40; decide) (by dsimp only; omega) (by decide) (by decide)
      rw [BitVec.add_zero] at this
      rw [show vv (eAt P hs.length) = P + BitVec.ofNat 64 (32 * hs.length + 8) by
        unfold vv eAt; rw [← add_ofNat_add]]
      exact this
  · rw [hlen'] at hg
    rcases Nat.lt_or_ge g hs.length with hg' | hg'
    · rw [hget g hg']; exact hh.pcLt g hg'
    · have e : g = hs.length := by omega
      subst e
      rw [hgetL]
      exact hpc32
  · -- every `RHint` decodes: the earlier ones kept, the new one at `R`
    rw [hpd]
    have hdec := hh.dec
    rw [hP] at hdec
    refine hdec_new (fun g hgl j hj => ?_) ?_
    · refine hdec_same hdec hg (fun g hg => ?_) (fun g hg => ?_) (fun b hb => ⟨sB b hb, hlv _⟩) g hgl j hj
      · have := (hh.inner g hg).2
        rw [hP] at this
        exact this
      · have hs24 : SameB d d' (vv (eAt P g)) 24 := by
          have := same_off sEl (o := 32 * g + 8) (w := 24) (by omega)
          rwa [show vv (eAt P g) = P + BitVec.ofNat 64 (32 * g + 8) by unfold vv eAt; rw [← add_ofNat_add]]
        exact same_ptr hs24 (by omega)
    · rw [hr0]
      refine rdec_shift hdn (fun i hi => sR i hi) fun b hb => ⟨?_, hlv _⟩
      rw [hrb] at hb
      exact sAny b (hown b (List.mem_append_right _ (List.mem_append_left _ hb)))
        (distR_symm (hdA.2.2 _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))) b
          (List.mem_append_left _ hb)))

end

end

end X86.Pilot.FvPH
