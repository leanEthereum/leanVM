module

public import X86.Pilot.NodeAggStepLists2

/-!
# `Node::__aggregate_with`: what `claim_lists` keeps

Back from `claim_lists` (146): what every cut keeps, the frame words below 704, the flag, the root, the lists' block
and the earlier lists (`keep146`).
-/

namespace X86.Pilot.NodeAggStepLists

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa

@[expose] public section

variable [XHost] [AllocModel] {F : Fns} {K Kc D : Nat} {m : MachineData}

/-- **What `claim_lists` keeps**, back at 146. -/
theorem keep146 (hc : Calls F Kc D) (hpre : Pre K Kc F m) {i : Nat} {B : BitVec 64} {st : MachineState}
    {d d' : MachineData} (h : AtCall K m i B st d) (hq : ClaimLists.Post d d') (hsp : rspOf d' = rspOf d + 8#64)
    (pc : Int64) :
    Body K m ⟨d', pc⟩ ∧ WordsAt d'.dmem (G m) (ws141 m B) ∧ (d'.dmem.get? (fa m 6)).getD 0 = 1 ∧
      daFr m d'.dmem = daRoot m ∧ Blk m d'.dmem B (48 * nCh m) ∧ ListsAt m d'.dmem B (nCh m) i := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hB := h.bd
  have hi := h.lt
  have sv := hq.2.2.2.2.2.2.2.2.2
  have hf : SameOutside st.data.dmem d'.dmem (CY m d d') := h.f1.trans hq.2.2.2.2.2.2.2.2.1
  have hk : Kept st.data.dmem d'.dmem := h.k1.trans sv.2.1
  have hdf : d'.df = st.data.df := sv.2.2.trans h.df
  have hsp' : rspOf d' = G m := by rw [hsp, h.sp, BitVec.add_assoc, ← BitVec.ofNat_add, r0_g]
  have hb := h.blk
  have hsB : (d.dmem.get? B).isSome := by
    have := h.k1 _ (hb.map 0 (by omega_only [hi]))
    rwa [BitVec.add_zero] at this
  refine ⟨body_frame hpre hB hf (fun q hy => ?_) hk hdf hsp' fun q hq' => call_live hpre h hq
      ((hB.ko.trans h.k1) q hq'), ?_, ?_, ?_, ⟨hb.nz, (call_live hpre h hq hsB).trans hb.live, hb.map.of_kept hk,
      hb.nw, hb.ag, hb.fr⟩, ?_⟩
  · rcases call_cls hc hpre h hq hy with ⟨a, e⟩ | e | e
    · exact .inl ⟨a, by omega_only [e, hg, hs, h1, h2]⟩
    · exact .inr (.inl e)
    · exact .inr (.inr e)
  · have hws1 : ∀ p ∈ ws141 m B, p.1 + 8 ≤ 704 := by
      intro p hp
      simp only [ws141, ws66, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    refine h.ws.keep hf fun p hp j hj hx => ?_
    have hp1 := hws1 p hp
    have e : (G m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (G m).toNat + p.1 + j := by
      have e1 : (G m + BitVec.ofNat 64 p.1).toNat = (G m).toNat + p.1 :=
        toNat_add_ofNat _ _ (by omega_only [hp1, hg, h1, h2, h3])
      rw [toNat_add_ofNat _ _ (by rw [e1]; omega_only [hp1, hj, hg, h1, h2, h3]), e1]
    exact call_fr hc hpre h hq (by omega_only [e]) (by omega_only [e, hp1, hj]) hx
  · rw [hf _ (call_fr hc hpre h hq (by rw [fa_nat hpre (o := 6) (by decide)]; omega_only [])
      (by rw [fa_nat hpre (o := 6) (by decide)]; omega_only []))]
    exact h.ne
  · rw [daFr_keep hf fun o ho => call_fr hc hpre h hq (by rw [fa_nat hpre (by omega_only [ho])]; omega_only [])
      (by rw [fa_nat hpre (by omega_only [ho])]; omega_only [ho])]
    exact h.da
  · refine lists_keep h.ls (Nat.le_of_lt hi) hb.nw hf hk (fun q hy => ⟨fun hin => ?_, fun ⟨r, hr, hin⟩ => ?_⟩)
      fun r hr h0 => call_live hpre h hq (h.k1 _ (by
        have := (lists_blk h.ls r hr h0).1 0 (by omega_only [h0])
        rwa [BitVec.add_zero] at this))
    · exact call_blk hc hpre h hq hb.fr hb.map hb.nw hb.ag (hin.mono (by omega_only [hi])) hy
    · have h0 : r.2 ≠ 0 := fun e => by unfold InRange at hin; rw [e] at hin; omega
      obtain ⟨rM, rN, rG, -⟩ := lists_blk h.ls r hr h0
      exact call_blk hc hpre h hq (h.ls.new r hr) rM rN rG hin hy

end

end X86.Pilot.NodeAggStepLists
