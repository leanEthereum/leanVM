module

public import X86.Pilot.StackOpenBasis415Defs
public import X86.Pilot.StackOpenBasis400Terms

/-!
# `stack_open::open`'s basis: the patterns' block moved by `grow_one`, in memory

`pats_grow`: `grow_one` on the patterns' header (in the frame; its capacity and pointer written, the old block freed,
a new one holding its bytes) and writes elsewhere to the entry's data memory or the registry: the same terms, owned,
the patterns' blocks still fresh, each pattern's claims' block the same. `NewP.grow`: the new claims' block likewise.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.GrowKit
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenSpec
  X86.Pilot.StackOpenHead X86.Pilot.StackOpenPs

@[expose] public section

/-- The old block of a vector with `e`-byte elements is its block. -/
theorem inOld_blk {d : DataMem} {v q : BitVec 64} {e : Nat} (hq : InRange (ptrAt d v) (blkAt d v e) q) :
    InBlk d v e q := by
  unfold blkAt at hq
  split at hq
  · unfold InRange at hq; omega
  · exact hq

theorem inS_self {x : BitVec 64} {n : Nat} (hn : 0 < n) : InRange x n x := by
  unfold InRange; rw [BitVec.sub_self]; exact hn

section
variable [AllocModel]

/-- **The patterns' block moved.** -/
theorem pats_grow {m : MachineData} {d0 d d' : DataMem} {a : BitVec 64} {t : Terms} {Z : BitVec 64 → Prop}
    (ht : TermsAt d a t) (ho : TermsOwn m d a) (hpf : PatsFresh d0 d a) (hold : ClOld d0 d a) (hr0 : t.rings = [])
    (hk0 : ∀ q, (d0.get? q).isSome → (d.get? q).isSome)
    (hmE : ∀ q, d.get? q = none → (mE m).dmem.get? q = none)
    (hH : ∀ q, InRange (at' a 24) 16 q → ((mE m).dmem.get? q).isSome)
    (hZ : ∀ q, Z q → ((mE m).dmem.get? q).isSome ∨ InRange base size q)
    (hC : ∀ q, InRange a 24 q → d'.get? q = d.get? q) (hR : ∀ q, InRange (at' a 48) 32 q → d'.get? q = d.get? q)
    (hfull : lenAt d (at' a 24) = capAt d (at' a 24))
    (hV : VecAt d' (at' a 24) 1048) (hlen : lenAt d' (at' a 24) = lenAt d (at' a 24))
    (hpos : capAt d (at' a 24) < capAt d' (at' a 24))
    (hM : Moved d d' (ptrAt d (at' a 24)) (blkAt d (at' a 24) 1048) (ptrAt d' (at' a 24))
      (capAt d' (at' a 24) * 1048) 8)
    (hF : SameOutside d d' fun q => InRange (at' a 24) 16 q ∨
      InRange (ptrAt d (at' a 24)) (blkAt d (at' a 24) 1048) q ∨
      InRange (ptrAt d' (at' a 24)) (capAt d' (at' a 24) * 1048) q ∨ Z q)
    (hkO : ∀ q, ¬InRange (ptrAt d (at' a 24)) (blkAt d (at' a 24) 1048) q → (d.get? q).isSome →
      (d'.get? q).isSome) :
    TermsAt d' a t ∧ TermsOwn m d' a ∧ PatsFresh d0 d' a ∧
      ∀ p < lenAt d (at' a 24), InBlk d' (patV d' a p) 8 = InBlk d (patV d a p) 8 := by
  have hnP : lenAt d (at' a 24) = t.patterns.length := ht.np
  have hcV := hV.capOk
  -- bytes of data memory outside the old block and the entry's data memory: kept
  have kQ : ∀ q, (d.get? q).isSome → (mE m).dmem.get? q = none → ¬InRange base size q →
      ¬InBlk d (at' a 24) 1048 q → d'.get? q = d.get? q := fun q h1 h2 h3 h4 => hF q fun hx => by
    rcases hx with hx | hx | hx | hx
    · have := hH q hx; rw [h2] at this; exact absurd this (by decide)
    · exact h4 (inOld_blk hx)
    · exact hM.not_new h1 (fun h => h4 (inOld_blk h)) hx
    · rcases hZ q hx with hz | hz
      · rw [h2] at hz; exact absurd hz (by decide)
      · exact h3 hz
  -- the registry at data memory outside the old block
  have lv : ∀ q, (d.get? q).isSome → ¬InBlk d (at' a 24) 1048 q → live d' q = live d q := fun q hs hn =>
    hM.2.2.2.2.2.2.2.2.2.2 q (fun h0 he => hn (inOld_blk (by rw [he]; exact inS_self (Nat.pos_of_ne_zero h0))))
      fun he => hM.not_new hs (fun h => hn (inOld_blk h)) (by rw [he]; exact inS_self (by omega))
  -- the patterns' words moved
  have hcap0 : ∀ p < lenAt d (at' a 24), blkAt d (at' a 24) 1048 = capAt d (at' a 24) * 1048 := fun p hp => by
    have h0 : capAt d (at' a 24) ≠ 0 := by omega
    unfold blkAt; simp only [h0, ↓reduceIte]
  have mvW : ∀ p < lenAt d (at' a 24), ∀ o, o + 8 ≤ 1048 →
      word d' (at' (patV d' a p) o) = word d (at' (patV d a p) o) := fun p hp o ho' => by
    unfold patV
    rw [at2, at2]
    refine word_shift fun k hk => ?_
    rw [atAdd, atAdd]
    refine hM.2.2.2.2.2.1 _ ?_
    rw [hcap0 p hp]
    have := Nat.mul_le_mul_left 1048 (show p + 1 ≤ capAt d (at' a 24) by omega)
    have := Nat.mul_le_mul_left 1048 (show capAt d (at' a 24) ≤ capAt d' (at' a 24) by omega)
    omega
  have z0 : ∀ x : BitVec 64, at' x 0 = x := fun x => BitVec.add_zero _
  have hcp : ∀ p < lenAt d (at' a 24), capAt d' (patV d' a p) = capAt d (patV d a p) ∧
      ptrAt d' (patV d' a p) = ptrAt d (patV d a p) ∧ lenAt d' (patV d' a p) = lenAt d (patV d a p) := fun p hp => by
    have w0 := mvW p hp 0 (by decide)
    rw [z0, z0] at w0
    refine ⟨by unfold capAt; rw [w0], mvW p hp 8 (by decide),
      by unfold lenAt; exact congrArg _ (mvW p hp 16 (by decide))⟩
  have hbl : ∀ p < lenAt d (at' a 24), InBlk d' (patV d' a p) 8 = InBlk d (patV d a p) 8 := fun p hp => by
    unfold InBlk; rw [(hcp p hp).1, (hcp p hp).2.1]
  -- a pattern's claims' block: kept
  have kC : ∀ p < lenAt d (at' a 24), ∀ q, InBlk d (patV d a p) 8 q → d'.get? q = d.get? q := fun p hp q hq => by
    obtain ⟨b1, b2, b3⟩ := (ho.patCl p hp).blk hq
    exact kQ q b1 b2 b3 (hpf.clP p hp q hq)
  have nNewC : ∀ p < lenAt d (at' a 24), ∀ q, InBlk d (patV d a p) 8 q →
      ¬InRange (ptrAt d' (at' a 24)) (capAt d' (at' a 24) * 1048) q := fun p hp q hq =>
    hM.not_new ((ho.patCl p hp).blk hq).1 fun h => hpf.clP p hp q hq (inOld_blk h)
  -- the new block
  have newN : ∀ q, InRange (ptrAt d' (at' a 24)) (capAt d' (at' a 24) * 1048) q →
      d0.get? q = none ∧ (mE m).dmem.get? q = none := fun q hq => by
    by_cases ho' : InRange (ptrAt d (at' a 24)) (blkAt d (at' a 24) 1048) q
    · have hc0 : capAt d (at' a 24) ≠ 0 := fun h0 => by
        simp only [blkAt, h0, ↓reduceIte] at ho'
        unfold InRange at ho'; omega
      exact ⟨hpf.pats q (inOld_blk ho'), ho.pats.fr hc0 q (inOld_blk ho')⟩
    · have e : ptrAt d' (at' a 24) + BitVec.ofNat 64 (q - ptrAt d' (at' a 24)).toNat = q := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      have hn := hM.2.2.2.2.2.2.1 _ hq (by rw [e]; exact ho')
      rw [e] at hn
      refine ⟨?_, hmE q hn⟩
      cases h0 : d0.get? q with
      | none => rfl
      | some v => have := hk0 q (by rw [h0]; rfl); rw [hn] at this; exact absurd this (by decide)
  have hpl' : lenAt d' (at' a 24) = lenAt d (at' a 24) := hlen
  have np : lenAt d' (at' a 24) = t.patterns.length := by rw [hlen, hnP]
  have pat : ∀ p < t.patterns.length,
      (vecW d' (patV d' a p)).map BitVec.toNat = (t.patterns.getD p ⟨[], []⟩).claims ∧
        esAt d' (at' (patV d' a p) 24) 64 = (t.patterns.getD p ⟨[], []⟩).pi := fun p hp => by
    have hp' : p < lenAt d (at' a 24) := by omega
    obtain ⟨q1, q2⟩ := ht.pat p hp
    have oP : OwnV m d (patV d a p) 8 := ho.patCl p hp'
    refine ⟨?_, ?_⟩
    · change (wsAt d' (ptrAt d' (patV d' a p)) (lenAt d' (patV d' a p))).map BitVec.toNat = _
      rw [(hcp p hp').2.1, (hcp p hp').2.2,
        wsAt_congr fun q hq => kC p hp' q (inR_mono hq (by have := oP.vec.le; omega))]
      exact q1
    · rw [← q2]
      refine esAt_move fun o ho' => ?_
      rw [atAdd, atAdd]
      exact mvW p hp' (24 + o) (by omega)
  have patCl : ∀ p < lenAt d' (at' a 24), OwnV m d' (patV d' a p) 8 := fun p hp => by
    rw [hpl'] at hp
    have oP : OwnV m d (patV d a p) 8 := ho.patCl p hp
    obtain ⟨hc, hpt, hln⟩ := hcp p hp
    refine ⟨⟨by rw [hc, hln]; exact oP.vec.le, by rw [hc]; exact oP.vec.capOk, fun h0 => ?_⟩, fun h0 q hq => ?_⟩
    · rw [hc] at h0 ⊢; rw [hpt]
      obtain ⟨o1, o2, o3, o4, o5, -⟩ := oP.vec.own h0
      have hs : InBlk d (patV d a p) 8 (ptrAt d (patV d a p)) := oP.self (by decide) h0
      refine ⟨o1, by rw [lv _ (oP.blk hs).1 (hpf.clP p hp _ hs)]; exact o2,
        fun i hi => hkO _ (fun h => hpf.clP p hp _ (inR hi) (inOld_blk h)) (o3 i hi), o4, o5, ?_⟩
      refine apart_nb (Nat.mul_pos (Nat.pos_of_ne_zero h0) (by decide)) (by decide) fun q h1 h2 => ?_
      refine nNewC p hp q h1 ?_
      unfold patV at h2
      exact inR_shift (o := 1048 * p) h2 (by
        have := Nat.mul_le_mul_left 1048 (show p + 1 ≤ capAt d' (at' a 24) by omega); omega)
    · rw [hc] at h0; rw [hc, hpt] at hq; exact oP.fr h0 q hq
  have pats : OwnV m d' (at' a 24) 1048 := ⟨hV, fun _ q hq => (newN q hq).2⟩
  have dOld : ∀ q, (d0.get? q).isSome → ¬InBlk d (at' a 24) 1048 q := fun q hs h => by
    rw [hpf.pats q h] at hs; exact absurd hs (by decide)
  obtain ⟨hT, hO⟩ := terms_mk (t' := t) ht ho hold hr0 rfl rfl hr0 hC hR
    (fun q hq => kQ q (hk0 q (hold.cl q hq)) (ho.claims.blk hq).2.1 (ho.claims.blk hq).2.2 (dOld q (hold.cl q hq)))
    (fun c hc q hq => kQ q (hk0 q (hold.gam c hc q hq)) ((ho.gamma c hc).blk hq).2.1 ((ho.gamma c hc).blk hq).2.2
      (dOld q (hold.gam c hc q hq)))
    (fun q hs => lv q (hk0 q hs) (dOld q hs)) (fun q hs hd => hkO q (fun h => dOld q hs (inOld_blk h)) hd)
    np pats pat patCl
  refine ⟨hT, hO, ⟨fun q hq => (newN q hq).1, fun p hp q hq => ?_, fun p hp q hq hq' => ?_,
    fun p hp p' hp' hne q hq hq' => ?_⟩, hbl⟩
  · rw [hpl'] at hp; rw [hbl p hp] at hq; exact hpf.cl p hp q hq
  · rw [hpl'] at hp; rw [hbl p hp] at hq; exact nNewC p hp q hq hq'
  · rw [hpl'] at hp hp'; rw [hbl p hp] at hq; rw [hbl p' hp'] at hq'; exact hpf.clQ p hp p' hp' hne q hq hq'

/-- **The new claims' block through the move.** -/
theorem NewP.grow {m : MachineData} {d0 d d' : DataMem} {a P : BitVec 64} (h : NewP m d0 d a P)
    (hM : Moved d d' (ptrAt d (at' a 24)) (blkAt d (at' a 24) 1048) (ptrAt d' (at' a 24))
      (capAt d' (at' a 24) * 1048) 8)
    (hkO : ∀ q, ¬InRange (ptrAt d (at' a 24)) (blkAt d (at' a 24) 1048) q → (d.get? q).isSome →
      (d'.get? q).isSome)
    (hlen : lenAt d' (at' a 24) = lenAt d (at' a 24)) (hpos : 0 < capAt d' (at' a 24))
    (hbl : ∀ p < lenAt d (at' a 24), InBlk d' (patV d' a p) 8 = InBlk d (patV d a p) 8) : NewP m d0 d' a P := by
  have hP : ∀ q, InRange P 8 q → (d.get? q).isSome := fun q hq => mp_in h.mp hq
  have nO : ∀ q, InRange P 8 q → ¬InRange (ptrAt d (at' a 24)) (blkAt d (at' a 24) 1048) q := fun q hq hx =>
    h.pP q hq (inOld_blk hx)
  have hs : InRange P 8 P := inS_self (by decide)
  refine ⟨h.nz, ?_, fun i hi => hkO _ (nO _ (inR hi)) (h.mp i hi), h.nw, h.ag, h.eN, h.sN,
    fun q hq hx => hM.not_new (hP q hq) (nO q hq) hx, fun p hp q hq hx => ?_⟩
  · rw [hM.2.2.2.2.2.2.2.2.2.2 P (fun h0 he => nO P hs (by rw [he]; exact inS_self (Nat.pos_of_ne_zero h0)))
      fun he => hM.not_new (hP P hs) (nO P hs) (by rw [he]; exact inS_self (Nat.mul_pos hpos (by decide)))]
    exact h.lv
  · rw [hlen] at hp; rw [hbl p hp] at hx; exact h.pC p hp q hq hx

end

end

end X86.Pilot.StackOpenBasis
