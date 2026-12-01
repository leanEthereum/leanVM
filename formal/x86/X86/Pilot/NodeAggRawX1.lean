module

public import X86.Pilot.NodeAggSortEnd3
public import X86.Pilot.NodeAggWalksSort
public import X86.Code.F.Node_aggregate_with_457a6d33
public import X86.Sym

/-!
# `Node::__aggregate_with`: what a raw claim's copy keeps

A copy turn (287, 362) writes the frame's staging bytes (`CpF`: 384 to 416, 704 to 768) and 64 bytes of the claims'
block, fresh at the entry (`CpX`). `cp_byte`/`cp_word`: a frame byte or word outside the staging bytes misses it;
`cp_reg`: so does the registry; `m273_keep`: `M273` through it.
-/

namespace X86.Pilot.NodeAggRaw

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd

@[expose] public section

/-- A byte in a range apart from another is not in that other. -/
theorem ap_out {a b q : BitVec 64} {n n' : Nat} (hA : Apart a n b n') (ha : NoWrap a n) (hb : NoWrap b n')
    (h : InRange a n q) : ¬InRange b n' q := fun h' => by
  unfold Apart at hA
  unfold NoWrap at ha hb
  rw [inRange_iff ha] at h
  rw [inRange_iff hb] at h'
  omega

/-- The head of a separated list is apart from the rest. -/
theorem sep_head {a : BitVec 64 × Nat} {l : List (BitVec 64 × Nat)} (h : Sep (a :: l)) {b : BitVec 64 × Nat}
    (hb : b ∈ l) (h0 : a.2 ≠ 0) (h0' : b.2 ≠ 0) : Apart a.1 a.2 b.1 b.2 :=
  (List.pairwise_cons.mp h).1 b hb h0 h0'

variable [XHostV] [AllocModel] {F : Fns} {K Kc : Nat} {m : MachineData}

/-- The frame bytes the copy loops write: 384 to 416 and 704 to 768. -/
def CpF (m : MachineData) (q : BitVec 64) : Prop :=
  ((G m).toNat + 384 ≤ q.toNat ∧ q.toNat < (G m).toNat + 416) ∨
    ((G m).toNat + 704 ≤ q.toNat ∧ q.toNat < (G m).toNat + 768)

/-- **A copy turn's bytes**: the staging bytes, or the claims' block's (`N` bytes at `P`). -/
def CpX (m : MachineData) (P : BitVec 64) (N : Nat) (q : BitVec 64) : Prop :=
  CpF m q ∨ (N ≠ 0 ∧ InRange P N q)

/-- A staging byte is data memory at the entry. -/
theorem cpF_some (hpre : Pre K Kc F m) {q : BitVec 64} (h : CpF m q) : (m.dmem.get? q).isSome := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  unfold CpF at h
  exact win_some hpre (by omega) (by omega)

/-- A frame byte outside the staging bytes misses a copy turn. -/
theorem cp_byte (hpre : Pre K Kc F m) {P : BitVec 64} {N : Nat}
    (hfr : N ≠ 0 → ∀ i < N, m.dmem.get? (P + BitVec.ofNat 64 i) = none) {o : Nat} (ho : o < 1376)
    (hok : o < 384 ∨ (416 ≤ o ∧ o < 704) ∨ 768 ≤ o) : ¬CpX m P N (fa m o) := by
  rintro (h | ⟨h0, h⟩)
  · unfold CpF at h
    rw [fa_nat hpre (by omega)] at h
    omega
  · exact notIn_new (hfr h0) (fr_some hpre (Kept.refl m.dmem) ho) h

theorem cp_word (hpre : Pre K Kc F m) {P : BitVec 64} {N : Nat}
    (hfr : N ≠ 0 → ∀ i < N, m.dmem.get? (P + BitVec.ofNat 64 i) = none) {d d' : DataMem}
    (hf : SameOutside d d' (CpX m P N)) {o : Nat} (ho : o + 8 ≤ 1376)
    (hok : o + 8 ≤ 384 ∨ (416 ≤ o ∧ o + 8 ≤ 704) ∨ 768 ≤ o) : word d' (fa m o) = word d (fa m o) :=
  hf.word fun i hi => by rw [fa_add]; exact cp_byte hpre hfr (by omega) (by omega)

/-- A copy turn misses the registry. -/
theorem cp_reg (hpre : Pre K Kc F m) {P : BitVec 64} {N : Nat} (hP : N ≠ 0 → Apart P N base size ∧ NoWrap P N) :
    ∀ i < size, ¬CpX m P N (base + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  intro i hi
  rintro (h | ⟨h0, h⟩)
  · unfold CpF at h
    exact win_reg hpre (q := base + BitVec.ofNat 64 i) (by omega) (by omega) i hi rfl
  · obtain ⟨a, b⟩ := hP h0
    exact ap_out a b AllocModel.base_nw h (base_in hi)

/-- **`M273` through a copy turn** into the raw leanXMSS claims' block. -/
theorem m273_keep (hpre : Pre K Kc F m) {d d' : DataMem} (hM : M273 m d)
    (hf : SameOutside d d' (CpX m (ptrAt d (fa m 928)) (64 * nRx m))) (hk : Kept d d') : M273 m d' := by
  have hnz : 64 * nRx m ≠ 0 → nRx m ≠ 0 := fun h e => h (by rw [e])
  have hfr : 64 * nRx m ≠ 0 → ∀ i < 64 * nRx m, m.dmem.get? (ptrAt d (fa m 928) + BitVec.ofNat 64 i) = none :=
    fun h0 => (hM.vblk (hnz h0)).fr
  have hlv : ∀ q, live d' q = live d q :=
    live_eq hf (cp_reg hpre fun h0 => ⟨(hM.vblk (hnz h0)).ag, (hM.vblk (hnz h0)).nw⟩)
  have hL : word d' (fa m 312) = word d (fa m 312) := cp_word hpre hfr hf (by omega) (by omega)
  have hP : ptrAt d' (fa m 928) = ptrAt d (fa m 928) := by
    unfold ptrAt; rw [fa_add]; exact cp_word hpre hfr hf (by omega) (by omega)
  have nL : ∀ q, CpX m (ptrAt d (fa m 928)) (64 * nRx m) q → ¬InRange (word d (fa m 312)) (48 * nCh m) q := by
    intro q hx hin
    by_cases h0 : nCh m = 0
    · rw [h0, Nat.mul_zero] at hin; unfold InRange at hin; omega
    rcases hx with h | ⟨h1, h⟩
    · exact notIn_new (hM.blk h0).fr (cpF_some hpre h) hin
    · exact ap_out (sep_head (hM.vsep (hnz h1)) (List.mem_cons_self ..) h1 (by dsimp only; omega))
        (hM.vblk (hnz h1)).nw (hM.blk h0).nw h hin
  have nB : ∀ q, CpX m (ptrAt d (fa m 928)) (64 * nRx m) q →
      ¬InAny (lBlks d (word d (fa m 312)) (nCh m)) q := by
    rintro q hx ⟨r, hr, hin⟩
    have h0 : r.2 ≠ 0 := fun e => by unfold InRange at hin; rw [e] at hin; omega
    rcases hx with h | ⟨h1, h⟩
    · exact notIn_new (hM.ls.new r hr) (cpF_some hpre h) hin
    · exact ap_out (sep_head (hM.vsep (hnz h1)) (List.mem_cons_of_mem _ hr) h1 h0) (hM.vblk (hnz h1)).nw
        (lists_blk hM.ls r hr h0).2.1 h hin
  have hlb : lBlks d' (word d (fa m 312)) (nCh m) = lBlks d (word d (fa m 312)) (nCh m) :=
    lBlks_keep (Nat.le_refl _) (l_nw hM.blk) hf nL
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hL]
    intro p hp
    have ho : p.1 + 8 ≤ 384 ∨ (416 ≤ p.1 ∧ p.1 + 8 ≤ 704) := by
      simp only [ws66, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only; omega)
    exact (cp_word hpre hfr hf (by omega) (by omega)).trans (hM.ws p hp)
  · unfold capAt; rw [cp_word hpre hfr hf (by omega) (by omega)]; exact hM.cap
  · have := hM.len
    unfold lenAt at this ⊢
    rw [fa_add] at this ⊢
    rw [cp_word hpre hfr hf (by omega) (by omega)]
    exact this
  · rw [hP]; exact fun h0 => blk_keep (hM.vblk h0) hk (hlv _)
  · rw [hP, hL, hlb]; exact hM.vsep
  · rw [hf _ (cp_byte hpre hfr (by omega) (by omega))]; exact hM.ne
  · rw [daFr_keep hf fun o ho => cp_byte hpre hfr (by omega) (by omega)]; exact hM.da
  · rw [hL]
    exact lists_keep hM.ls (Nat.le_refl _) (l_nw hM.blk) hf hk (fun q hx => ⟨nL q hx, nB q hx⟩)
      fun r _ _ => hlv _
  · rw [hL]; exact fun h0 => blk_keep (hM.blk h0) hk (hlv _)

end

end X86.Pilot.NodeAggRaw
