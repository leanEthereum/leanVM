module

public import X86.Pilot.NodeAggStepLists3

/-!
# `Node::__aggregate_with`: `claim_lists`' two vectors

Back from `claim_lists` (146), its result in the frame at 704 and 728 (`new146`): each a vector, capacity its length
(`newVec`), holding the child's claims (`newVal`: the copy's bytes, read-only at the call), its block fresh, so apart
from the lists' block and the earlier lists (`newSep`).
-/

namespace X86.Pilot.NodeAggStepLists

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit

@[expose] public section

section
variable [AllocModel]

/-- A vector a callee returns, its block fresh. -/
theorem newVec {d d' : MachineData} {v p P : BitVec 64} {N : Nat} (hc : capAt d'.dmem v = N)
    (hp : ptrAt d'.dmem v = p) (hl : lenAt d'.dmem v = N) (hb : N * 64 < 2 ^ 63) (hph : ClaimLists.Ph d d'.dmem p P N)
    (hlv : N ≠ 0 → live d'.dmem p = some (64 * N)) (hv : Mapped d.dmem v 24) :
    VecAt d'.dmem v 64 ∧ capAt d'.dmem v = lenAt d'.dmem v := by
  refine ⟨⟨Nat.le_of_eq (hl.trans hc.symm), by rw [hc]; exact hb, fun h0 => ?_⟩, hc.trans hl.symm⟩
  rw [hc] at h0 ⊢
  rw [hp]
  obtain ⟨hnz, ⟨a, b, c, e⟩, -⟩ := hph.2 h0
  refine ⟨hnz, by rw [Nat.mul_comm]; exact hlv h0, by rw [Nat.mul_comm]; exact c, by rw [Nat.mul_comm]; exact a,
    by rw [Nat.mul_comm]; exact e, ?_⟩
  rw [Nat.mul_comm]
  exact apart_fresh b hv a (by omega) (by omega)

/-- Its claims: the copy's. -/
theorem newVal {d d' : MachineData} {v p P : BitVec 64} {N : Nat} (hp : ptrAt d'.dmem v = p)
    (hl : lenAt d'.dmem v = N) (hph : ClaimLists.Ph d d'.dmem p P N) (hP : N ≠ 0 → Mapped d.dmem P (64 * N)) :
    claimsV d'.dmem v = claimsB d.dmem P N := by
  unfold claimsV
  rw [hp, hl]
  by_cases h0 : N = 0
  · subst h0; rfl
  · obtain ⟨-, ⟨-, -, c, -⟩, cp⟩ := hph.2 h0
    exact claimsB_copied cp c (hP h0)

omit [AllocModel] in
theorem blkR_of {d : DataMem} {v p : BitVec 64} {N : Nat} (hc : capAt d v = N) (hp : ptrAt d v = p) :
    blkR d v 64 = (p, if N = 0 then 0 else N * 64) := by
  unfold blkR blkAt; rw [hc, hp]

omit [AllocModel] in
/-- Two fresh blocks added to a separated list of data memory. -/
theorem newSep {d : DataMem} {a : BitVec 64 × Nat} {l : List (BitVec 64 × Nat)} {x y : BitVec 64 × Nat}
    (hs : Sep (a :: l)) (hmap : ∀ r ∈ a :: l, r.2 ≠ 0 → Mapped d r.1 r.2)
    (hx : x.2 ≠ 0 → NoWrap x.1 x.2 ∧ ∀ t < x.2, d.get? (x.1 + BitVec.ofNat 64 t) = none)
    (hy : y.2 ≠ 0 → NoWrap y.1 y.2 ∧ ∀ t < y.2, d.get? (y.1 + BitVec.ofNat 64 t) = none)
    (hxy : x.2 ≠ 0 → y.2 ≠ 0 → Apart x.1 x.2 y.1 y.2) : Sep (a :: (l ++ [x, y])) := by
  have ap : ∀ r ∈ a :: l, ∀ z : BitVec 64 × Nat,
      (z.2 ≠ 0 → NoWrap z.1 z.2 ∧ ∀ t < z.2, d.get? (z.1 + BitVec.ofNat 64 t) = none) →
      r.2 ≠ 0 → z.2 ≠ 0 → Apart r.1 r.2 z.1 z.2 := fun r hr z hz h0 h0' =>
    (apart_fresh (hz h0').2 (hmap r hr h0) (hz h0').1 (by omega) (by omega)).symm
  unfold ADCallees.Sep at hs ⊢
  rw [List.pairwise_cons] at hs ⊢
  refine ⟨fun b hb => ?_, List.pairwise_append.mpr ⟨hs.2, .cons (fun b hb => ?_) (List.pairwise_singleton _ _),
    fun r hr b hb => ?_⟩⟩
  · rcases List.mem_append.mp hb with hb | hb
    · exact hs.1 b hb
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact ap a (by simp) _ hx
      · exact ap a (by simp) _ hy
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    exact hxy
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact ap r (List.mem_cons_of_mem _ hr) _ hx
    · exact ap r (List.mem_cons_of_mem _ hr) _ hy

end

variable [XHost] [AllocModel] {F : Fns} {K Kc D : Nat} {m : MachineData}

omit [XHost] [AllocModel] in
theorem fa_add (m : MachineData) (a b : Nat) : fa m a + BitVec.ofNat 64 b = fa m (a + b) := by
  unfold fa; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **`claim_lists`' two vectors**, back at 146. -/
theorem new146 (hc : Calls F Kc D) (hpre : Pre K Kc F m) {i : Nat} {B : BitVec 64} {st : MachineState}
    {d d' : MachineData} (h : AtCall K m i B st d) (hq : ClaimLists.Post d d') : NewAt m d'.dmem B (nCh m) i := by
  have hB := h.bd
  have hi := h.lt
  have hb := h.blk
  have hk01 : Kept m.dmem d.dmem := hB.ko.trans h.k1
  have hf : SameOutside st.data.dmem d'.dmem (CY m d d') := h.f1.trans hq.2.2.2.2.2.2.2.2.1
  obtain ⟨el1, en1, es1, el2, en2, es2⟩ := call_args hpre h
  have hq0 := hq
  obtain ⟨q0, q16, q24, q40, ph1, ph2, ap12, lo, -, -⟩ := hq
  have hout : ClaimLists.outOf d = fa m 704 := h.rdi
  rw [en1, es1] at ph1
  rw [en2, es2] at ph2
  rw [en1, en2] at ap12
  rw [hout] at q0 q16 q24 q40
  rw [el1] at q0 q16
  rw [el2] at q24 q40
  obtain ⟨lo1, lo2, -⟩ := lo
  rw [en1] at lo1
  rw [en2] at lo2
  obtain ⟨hvX, hvS, -⟩ := hpre.vecs.2.2 i hi
  -- The headers.
  have e24 : fa m 704 + BitVec.ofNat 64 24 = fa m 728 := fa_add m 704 24
  have e32 : fa m 704 + BitVec.ofNat 64 32 = fa m 728 + BitVec.ofNat 64 8 :=
    (fa_add m 704 32).trans (fa_add m 728 8).symm
  have e40 : fa m 704 + BitVec.ofNat 64 40 = fa m 728 + BitVec.ofNat 64 16 :=
    (fa_add m 704 40).trans (fa_add m 728 16).symm
  have c1 : capAt d'.dmem (fa m 704) = lenAt m.dmem (chA m i) := congrArg BitVec.toNat q0
  have p1 : ptrAt d'.dmem (fa m 704) = ClaimLists.blk1 d d' := by
    show word d'.dmem (fa m 704 + BitVec.ofNat 64 8) = word d'.dmem (ClaimLists.outOf d + BitVec.ofNat 64 8)
    rw [hout]
  have l1 : lenAt d'.dmem (fa m 704) = lenAt m.dmem (chA m i) := congrArg BitVec.toNat q16
  have c2 : capAt d'.dmem (fa m 728) = lenAt m.dmem (chA m i + 24#64) := by
    unfold capAt; rw [← e24]; exact congrArg BitVec.toNat q24
  have p2 : ptrAt d'.dmem (fa m 728) = ClaimLists.blk2 d d' := by
    show word d'.dmem (fa m 728 + BitVec.ofNat 64 8) = word d'.dmem (ClaimLists.outOf d + BitVec.ofNat 64 32)
    rw [hout, e32]
  have l2 : lenAt d'.dmem (fa m 728) = lenAt m.dmem (chA m i + 24#64) := by
    unfold lenAt; rw [← e40]; exact congrArg BitVec.toNat q40
  -- The frame's headers at the call.
  have hR := (r0_map hpre hk01).1
  have hM704 : Mapped d.dmem (fa m 704) 24 := by rw [← r0_fa]; exact hR.shift (by decide)
  have hM728 : Mapped d.dmem (fa m 728) 24 := by rw [← r0_fa]; exact hR.shift (by decide)
  -- The sources at the call.
  have src : ∀ {v : BitVec 64}, VecAt m.dmem v 64 → blkR m.dmem v 64 ∈ roL m →
      (lenAt m.dmem v ≠ 0 → Mapped d.dmem (ptrAt m.dmem v) (64 * lenAt m.dmem v)) ∧
      claimsB d.dmem (ptrAt m.dmem v) (lenAt m.dmem v) = claimsV m.dmem v := by
    intro v hv hr
    have hle := hv.le
    refine ⟨fun h0 => ?_, claimsB_congr fun t ht => ?_⟩
    · have hc0 : capAt m.dmem v ≠ 0 := by omega
      exact ((hv.own hc0).2.2.1.of_kept hk01).mono (by omega)
    · have hc0 : capAt m.dmem v ≠ 0 := by omega
      have := ro_lim hpre hB h.f1 (by decide) hr (i := t) (by
        show t < blkAt m.dmem v 64
        unfold blkAt; rw [ite_eq_right hc0]; omega)
      exact this
  obtain ⟨sX1, sX2⟩ := src hvX (roL_x hi)
  obtain ⟨sS1, sS2⟩ := src hvS (roL_s hi)
  -- The two vectors.
  have bX := hvX.capOk
  have bS := hvS.capOk
  have lX := hvX.le
  have lS := hvS.le
  have v1 := newVec c1 p1 l1 (by omega_only [bX, lX]) ph1 lo1 hM704
  have v2 := newVec c2 p2 l2 (by omega_only [bS, lS]) ph2 lo2 hM728
  have hlB : lBlks d'.dmem B i = lBlks st.data.dmem B i := lBlks_keep (Nat.le_of_lt hi) hb.nw hf fun q hy hin =>
    call_blk hc hpre h hq0 hb.fr hb.map hb.nw hb.ag (hin.mono (by omega)) hy
  have fr : ∀ {p s : BitVec 64} {N : Nat}, ClaimLists.Ph d d'.dmem p s N →
      (if N = 0 then 0 else N * 64) ≠ 0 → NoWrap p (if N = 0 then 0 else N * 64) ∧
        ∀ t < (if N = 0 then 0 else N * 64), d.dmem.get? (p + BitVec.ofNat 64 t) = none := by
    intro p s N hph h0
    have hN : N ≠ 0 := fun e => h0 (by simp [e])
    rw [ite_eq_right hN]
    obtain ⟨-, ⟨a, b, -, -⟩, -⟩ := hph.2 hN
    rw [Nat.mul_comm] at a b
    exact ⟨a, b⟩
  have bx := blkR_of c1 p1
  have by' := blkR_of c2 p2
  refine ⟨fun v hv => ?_, ⟨?_, ?_⟩, ?_, fun r hr t ht => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact v1
    · exact v2
  · rw [newVal p1 l1 ph1 sX1, sX2]; rfl
  · rw [newVal p2 l2 ph2 sS1, sS2]; rfl
  · rw [hlB, bx, by']
    refine newSep (d := d.dmem) h.ls.sep (fun r hr h0 => ?_) (fr ph1) (fr ph2) fun h0 h0' => ?_
    · simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact hb.map.of_kept h.k1
      · exact (lists_blk h.ls r hr h0).1.of_kept h.k1
    · dsimp only at h0 h0' ⊢
      have hN1 : lenAt m.dmem (chA m i) ≠ 0 := fun e => h0 (by simp [e])
      have hN2 : lenAt m.dmem (chA m i + 24#64) ≠ 0 := fun e => h0' (by simp [e])
      rw [ite_eq_right hN1, ite_eq_right hN2, Nat.mul_comm, Nat.mul_comm (lenAt m.dmem (chA m i + 24#64))]
      exact ap12 hN1 hN2
  · have hn : ∀ {p s : BitVec 64} {N : Nat}, ClaimLists.Ph d d'.dmem p s N → t < (if N = 0 then 0 else N * 64) →
        m.dmem.get? (p + BitVec.ofNat 64 t) = none := by
      intro p s N hph ht
      have h0 : (if N = 0 then 0 else N * 64) ≠ 0 := by omega
      have hd := (fr hph h0).2 t ht
      rcases e : m.dmem.get? (p + BitVec.ofNat 64 t) with _ | b
      · rfl
      · have := hk01 _ (by rw [e]; rfl)
        rw [hd] at this
        exact absurd this (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [bx] at ht ⊢; exact hn ph1 ht
    · rw [by'] at ht ⊢; exact hn ph2 ht

end

end X86.Pilot.NodeAggStepLists
