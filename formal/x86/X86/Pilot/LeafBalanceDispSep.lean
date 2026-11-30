module

public import X86.Pilot.LeafBalanceDisp1095

/-!
# `prove_balance`: where the pass's tasks' inputs and outputs lie

Every input of the pass's tasks (`roP`) lies in the frame, in an owned block (the rows, `ones`, `eq`'s tables) or in
`Acc8::reduce`'s table (`roIn`); every output (`outP`) in the partials' block or a spare buffer's (`outIn`). The owned
blocks the inputs and outputs lie in are apart (`sepRO`); the frame and the stack miss every owned block (`own_stack`),
so does a read-only byte (`own_rd`).
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.NC13Model (env0 rowsP rowsN onesP onesN eqS eqW outB Grp grA sOf eOf)
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

/-- The offset of a byte of a range from its base's base. -/
theorem off_shift {a q : BitVec 64} {o n : Nat} (h : InRange (a + BitVec.ofNat 64 o) n q) (hle : o + n ≤ 2 ^ 64) :
    (q - a).toNat = (q - (a + BitVec.ofNat 64 o)).toNat + o := by
  unfold InRange at h
  have e : q - a = (q - (a + BitVec.ofNat 64 o)) + BitVec.ofNat 64 o := by
    rw [← BitVec.sub_sub, BitVec.sub_add_cancel]
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega)]
  exact Nat.mod_eq_of_lt (by omega)

theorem at_off' {p q : BitVec 64} : at' p (q - p).toNat = q := by
  show p + BitVec.ofNat 64 (q - p).toNat = q
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

/-- Two blocks `Own.sep` sets apart share no byte. -/
theorem sep_no {a b : BitVec 64 × Nat} (h : SepR a b) (ha : NoWrap a.1 a.2) (hb : NoWrap b.1 b.2) {q : BitVec 64}
    (h1 : InRange a.1 a.2 q) (h2 : InRange b.1 b.2 q) : False := by
  have a0 : a.2 ≠ 0 := by unfold InRange at h1; omega
  have b0 : b.2 ≠ 0 := by unfold InRange at h2; omega
  exact LeafBalanceStepKit.apart_notIn (h a0 b0) ha hb h1 h2

section
variable [AllocModel] {K : Nat} {m : MachineData} {d : DataMem}

/-- A byte of a vector's first `n ≤ len` elements lies in its block, which is nonempty. -/
theorem inBlk {d : DataMem} {v : BitVec 64} (h : VecAt d v 16) {n : Nat} (hn : n ≤ lenAt d v) {q : BitVec 64}
    (hq : InRange (ptrAt d v) (16 * n) q) : InRange (blkR d v 16).1 (blkR d v 16).2 q ∧ (blkR d v 16).2 ≠ 0 := by
  have hl := h.le
  unfold InRange at hq
  simp only [blkR, blkAt]
  split
  · omega
  · unfold InRange
    constructor <;> omega


/-- An owned block's byte, its block nonempty and not wrapping. -/
theorem own_nw {rs : List (BitVec 64 × Nat)} (h : Own K m d rs) {r : BitVec 64 × Nat} (hr : r ∈ rs)
    {q : BitVec 64} (hq : InRange r.1 r.2 q) : NoWrap r.1 r.2 :=
  (h.live r hr (by unfold InRange at hq; omega)).2.2

/-- **The owned blocks the inputs and the outputs lie in, apart.** -/
theorem sepRO {e : Option SEq} {L : LSt} {p : BitVec 64}
    (h : Own K m d (rcBlks d m ++ (spBlks d m ++ eqBlks d m e ++ parB L p))) {a b : BitVec 64 × Nat}
    (ha : a ∈ rcBlks d m ∨ a ∈ eqBlks d m e) (hb : b ∈ spBlks d m ∨ b ∈ parB L p) : SepR a b := by
  have hp := (List.pairwise_append.mp h.sep).1
  rw [List.pairwise_append] at hp
  obtain ⟨-, hq, hx⟩ := hp
  rw [List.pairwise_append, List.pairwise_append] at hq
  obtain ⟨⟨-, -, hse⟩, -, hsp⟩ := hq
  rcases ha with ha | ha
  · exact hx a ha b (by rcases hb with hb | hb <;> simp [hb])
  · rcases hb with hb | hb
    · exact sepR_symm (hse b hb a ha)
    · exact hsp a (List.mem_append_right _ ha) b hb

/-- The spare buffers' blocks apart from each other and from the partials'. -/
theorem sepOut {e : Option SEq} {L : LSt} {p : BitVec 64}
    (h : Own K m d (rcBlks d m ++ (spBlks d m ++ eqBlks d m e ++ parB L p))) :
    (∀ t < 3, ∀ t' < 3, t ≠ t' → SepR (blkR d (fa m (544 + 24 * t)) 16) (blkR d (fa m (544 + 24 * t')) 16)) ∧
      ∀ t < 3, ∀ b ∈ parB L p, SepR (blkR d (fa m (544 + 24 * t)) 16) b := by
  have hp := (List.pairwise_append.mp h.sep).1
  rw [List.pairwise_append] at hp
  obtain ⟨-, hq, -⟩ := hp
  rw [List.pairwise_append, List.pairwise_append] at hq
  obtain ⟨⟨hss, -, -⟩, -, hsp⟩ := hq
  have mem : ∀ t < 3, blkR d (fa m (544 + 24 * t)) 16 ∈ spBlks d m := fun t ht =>
    List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩
  refine ⟨fun t ht t' ht' hne => ?_, fun t ht b hb => hsp _ (List.mem_append_left _ (mem t ht)) b hb⟩
  have hw : [blkR d (fa m (544 + 24 * 0)) 16, blkR d (fa m (544 + 24 * 1)) 16,
      blkR d (fa m (544 + 24 * 2)) 16].Pairwise SepR := hss
  have h01 := List.rel_of_pairwise_cons hw (a' := blkR d (fa m (544 + 24 * 1)) 16) (by simp)
  have h02 := List.rel_of_pairwise_cons hw (a' := blkR d (fa m (544 + 24 * 2)) 16) (by simp)
  have h12 := List.rel_of_pairwise_cons hw.of_cons (a' := blkR d (fa m (544 + 24 * 2)) 16) (by simp)
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl <;>
    rcases (by omega : t' = 0 ∨ t' = 1 ∨ t' = 2) with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact h01
  · exact h02
  · exact sepR_symm h01
  · exact absurd rfl hne
  · exact h12
  · exact sepR_symm h02
  · exact sepR_symm h12
  · exact absurd rfl hne

end

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData} {d : DataMem}

/-- An owned block misses the stack. -/
theorem own_stack (hpre : Pre C I K m) {rs : List (BitVec 64 × Nat)} (h : Own K m d rs) {r : BitVec 64 × Nat}
    (hr : r ∈ rs) {q : BitVec 64} (h1 : InRange r.1 r.2 q) (h2 : InRange (Stack K m).1 (Stack K m).2 q) : False := by
  have r0 : r.2 ≠ 0 := by unfold InRange at h1; omega
  have s0 : (Stack K m).2 ≠ 0 := by unfold InRange at h2; omega
  exact LeafBalanceStepKit.apart_notIn (Own.apart h hr r0 (b := Stack K m) (by simp) s0) (own_nw h hr h1)
    (LeafBalanceStepKit.stack_ok hpre).1 h1 h2

omit [XHost] in
/-- An owned block misses a byte the call only reads. -/
theorem own_rd {rs : List (BitVec 64 × Nat)} (h : Own K m d rs) {r : BitVec 64 × Nat} (hr : r ∈ rs) {q : BitVec 64}
    (h1 : InRange r.1 r.2 q) (hq : Rd K m q) : False := by
  have e : at' r.1 (q - r.1).toNat = q := at_off'
  rcases h.new r hr (q - r.1).toNat h1 with h0 | h0
  · rw [e] at h0
    have := hq.1
    rw [h0] at this
    exact absurd this (by decide)
  · rw [e] at h0
    exact hq.2.2.2.2.2.2 h0

/-- The frame's bytes lie in the stack. -/
theorem fr_stack (hpre : Pre C I K m) {q : BitVec 64} (h1 : (B m).toNat ≤ q.toNat)
    (h2 : q.toNat < (B m).toNat + 2400) : InRange (Stack K m).1 (Stack K m).2 q := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  rw [inStack_iff hpre]
  omega

/-- `Acc8::reduce`'s table's bytes, read only. -/
theorem t_rd (hpre : Pre C I K m) {q : BitVec 64} (hq : InRange AccReduce.T 16 q) : Rd K m q := by
  have e : at' AccReduce.T (q - AccReduce.T).toNat = q := at_off'
  rw [← e]
  exact hpre.ar.1.2 _ hq

end

/-! ## The inputs and the outputs -/

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat} {m : MachineData}
  {al : List V} {be : V} {point : List V} {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V}
  {L : LSt} {chi : List V} {p : BitVec 64} {st0 : MachineState} {d1 : MachineData}

/-- **Where an input lies**: in the frame, in a tree's rows' or `ones`' block or `eq`'s, or in the table. -/
theorem roIn (hpre : Pre C I K m) (h : P1095 C I k K m al be point ls lam j r L chi p st0)
    (hv : DV m point j L p st0.data d1) {q : BitVec 64} (hq : roP d1 q) :
    ((B m).toNat ≤ q.toNat ∧ q.toNat < (B m).toNat + 2400) ∨
      (∃ x, (x ∈ rcBlks st0.data.dmem m ∨ x ∈ eqBlks st0.data.dmem m (eqOf point j)) ∧ InRange x.1 x.2 q) ∨
      InRange AccReduce.T 16 q := by
  have fr : ∀ {o n : Nat}, o + n ≤ 2400 → InRange (fa m o) n q →
      (B m).toNat ≤ q.toNat ∧ q.toNat < (B m).toNat + 2400 := fun ho hq => by
    rw [inF_iff hpre ho] at hq; omega
  rcases hq with ⟨x, hx, hq⟩ | ⟨t, ht, hq⟩ | hq | ⟨hne, hq⟩
  · left
    simp only [env0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hv.cl] at hq; exact fr (by simp) hq
    · rw [hv.np] at hq; exact fr (by simp) hq
    · rw [hv.bp] at hq; exact fr (by simp) hq
    · rw [hv.fp] at hq; exact fr (by simp) hq
    · rw [hv.gp] at hq; exact fr (by simp) hq
    · rw [hv.vp] at hq; exact fr (by simp) hq
    · rw [hv.tp] at hq; exact fr (by simp) hq
    · rw [hv.chp] at hq; exact fr (by simp) hq
    · rw [hv.spp] at hq; exact fr (by simp) hq
    · rw [hv.rp] at hq; exact fr (by simp) hq
    · rw [hv.epp] at hq; exact fr (by simp) hq
  · right; left
    obtain ⟨e1, e2, e3, e4⟩ := hv.tw t ht
    obtain ⟨hV, -, hO⟩ := h.rn.rows t ht
    have mem : ∀ x ∈ lvBlks st0.data.dmem (fa m (400 + 48 * t)), x ∈ rcBlks st0.data.dmem m := fun x hx =>
      List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨t, List.mem_range.mpr ht, List.mem_append_left _ hx⟩)))
    rcases hq with hq | hq
    · rw [e1, e2] at hq
      have hl : (word st0.data.dmem (fa m (416 + 48 * t))).toNat = lenAt st0.data.dmem (fa m (400 + 48 * t)) := by
        unfold lenAt; rw [fa_add, show 400 + 48 * t + 16 = 416 + 48 * t by omega]
      rw [hl] at hq
      exact ⟨_, .inl (mem _ (List.mem_cons_self ..)), (inBlk hV (Nat.le_refl _) hq).1⟩
    · rw [e3, e4] at hq
      have ha : at' (fa m (400 + 48 * t)) 24 = fa m (424 + 48 * t) := by
        rw [at_fa, show 400 + 48 * t + 24 = 424 + 48 * t by omega]
      have hO' : VecAt st0.data.dmem (fa m (424 + 48 * t)) 16 := by rw [← ha]; exact hO.1
      refine ⟨_, .inl (mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), ?_⟩
      rw [ha]
      exact (inBlk hO' (Nat.le_refl _) hq).1
  · right; right; exact hq
  · have hj : j < point.length := by
      rw [hv.es] at hne; unfold eqRef at hne
      by_cases hj : j < point.length
      · exact hj
      · simp [hj] at hne
    have hs : eqS (dv d1) = fa m 1816 := by rw [hv.es]; unfold eqRef; simp [hj]
    have he : eqOf point j = some (splitEq (point.drop (j + 1))) := by simp [eqOf, hj]
    have heq := h.eq
    rw [he] at heq
    obtain ⟨l1, -, h1, -, -⟩ := heq
    have w : ∀ o, o + 8 ≤ 56 → eqW (dv d1) o = word st0.data.dmem (fa m (1816 + o)) := hv.eqw hne
    rcases hq with hq | hq | hq
    · left; rw [hs] at hq; exact fr (by simp) hq
    · right; left
      rw [w 8 (by decide), w 16 (by decide)] at hq
      have hp : word st0.data.dmem (fa m (1816 + 8)) = ptrAt st0.data.dmem (fa m 1816) := by
        unfold ptrAt; rw [fa_add]
      have hl : (word st0.data.dmem (fa m (1816 + 16))).toNat = lenAt st0.data.dmem (fa m 1816) := by
        unfold lenAt; rw [fa_add]
      rw [hp, hl] at hq
      exact ⟨_, .inr (by rw [he]; simp [eqBlks]), (inBlk l1 (Nat.le_refl _) hq).1⟩
    · right; left
      rw [w 32 (by decide), w 40 (by decide)] at hq
      have hp : word st0.data.dmem (fa m (1816 + 32)) = ptrAt st0.data.dmem (fa m 1840) := by
        unfold ptrAt; rw [fa_add]
      have hl : (word st0.data.dmem (fa m (1816 + 40))).toNat = lenAt st0.data.dmem (fa m 1840) := by
        unfold lenAt; rw [fa_add]
      rw [hp, hl] at hq
      exact ⟨_, .inr (by rw [he]; simp [eqBlks]), (inBlk h1 (Nat.le_refl _) hq).1⟩

/-- The spare buffers' lengths below `2^58 + 128`. -/
theorem spLen_lt95 (h : P1095 C I k K m al be point ls lam j r L chi p st0) {t : Nat} (ht : t < 3) :
    spLen L t < 2 ^ 58 + 128 := by
  obtain ⟨hV, he, -⟩ := h.rn.rows t ht
  have h1 := hV.le
  have h2 := hV.capOk
  have he' : vecE st0.data.dmem (fa m (400 + 48 * t)) = L.rows.getD t [] := he
  have hl : (L.rows.getD t []).length = lenAt st0.data.dmem (fa m (400 + 48 * t)) := by
    rw [← he']; simp [vecE, esAt]
  have := spLen_le L t
  omega

/-- **A group of a task**: in its tree's spare buffer's block, at its offset. -/
theorem grpIn (h : P1095 C I k K m al be point ls lam j r L chi p st0) (hv : DV m point j L p st0.data d1)
    {b task t j' : Nat} (hg : Grp (dv d1) b task t j') {q : BitVec 64} (hq : InRange (grA (dv d1) t task j') 1024 q) :
    t < 3 ∧ b < blkN L ∧ task < cntN L t ∧ 64 * (j' + 1) ≤ widN L ∧
      InRange (blkR st0.data.dmem (fa m (544 + 24 * t)) 16).1 (blkR st0.data.dmem (fa m (544 + 24 * t)) 16).2 q ∧
      (q - ptrAt st0.data.dmem (fa m (544 + 24 * t))).toNat =
        (q - grA (dv d1) t task j').toNat + (16 * (widN L * task) + 1024 * j') := by
  obtain ⟨ht, hb, hc, hw, hj, ha⟩ := grpOf hv (fun t ht => spLen_lt95 h ht) hg
  have hs := h.sp t ht
  have hsl := spLen_lt95 h ht
  rw [ha] at hq
  have hin := StackOpenPs.inR_shift hq (n := 16 * spLen L t) (by omega)
  rw [← hs.2] at hin
  refine ⟨ht, hb, hc, hj, (inBlk hs.1 (Nat.le_refl _) hin).1, ?_⟩
  rw [ha]
  exact off_shift hq (by omega)

omit [XHost] [AllocModel] in
/-- **A partial of a range**: in the partials' block (owned with a task), at its offset. -/
theorem parIn (hv : DV m point j L p st0.data d1)
    {s e : Nat} (hs : s < e) (he : e ≤ blkN L) {q : BitVec 64}
    (hq : InRange (outB (dv d1) + BitVec.ofNat 64 (192 * s)) (192 * (e - s)) q) :
    (p, 192 * blkN L) ∈ parB L p ∧ InRange p (192 * blkN L) q ∧ 192 * s ≤ (q - p).toNat ∧ (q - p).toNat < 192 * e := by
  have hm : mxN L ≠ 0 := by intro h0; unfold blkN at he; omega
  have hbl : blkN L ≤ 128 := by unfold blkN; omega
  rw [hv.ob] at hq
  have ho := off_shift hq (by omega)
  have hq' := hq
  unfold InRange at hq'
  refine ⟨by simp [parB, hm], ?_, by omega, by omega⟩
  unfold InRange
  omega

end

end

end X86.Pilot.LeafBalanceRound
