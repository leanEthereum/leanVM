module

public import X86.Pilot.ConstraintsProveFoldKit
public import X86.Pilot.ConstraintsProveFreeKit
public import X86.Pilot.ConstraintsProveCall

/-!
# `constraints::prove`: the fold at eight rows left, its kit

At `m = 3` table `t`'s state is unpacked into a new block and the old one freed: from the rounds' facts at
`dispatch`'s return (`d0`), the rounds' facts once the header is copied (`inRounds_swap`), given what the steps kept
(table `t`'s first 24 bytes, below the saves off the protected words, the registry, bytes not data memory at `d0`
and the old state's block written; the registry kept off the old block's base), table `t`'s new `TabAt` and the owned
blocks. The states' blocks split around table `t` (`blks_split`).
-/

namespace X86.Pilot.ConstraintsProveFold3Kit

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveKit X86.Pilot.ConstraintsProveFoldDefs
open X86.Pilot.StackOpenDefs (PsBytes at')

@[expose] public section

/-! ## The states' blocks around table `t` -/

theorem stBlksIn_app (d : DataMem) (tp : BitVec 64) {lo t n : Nat} (h1 : lo ≤ t) (h2 : t ≤ n) :
    stBlksIn d tp lo n = stBlksIn d tp lo t ++ stBlksIn d tp t n := by
  unfold stBlksIn
  rw [← List.filterMap_append, show n - lo = (t - lo) + (n - t) by omega, ← List.range'_append_1,
    show lo + (t - lo) = t by omega]

theorem mem_stBlksIn {d : DataMem} {tp : BitVec 64} {lo hi i : Nat} (h1 : lo ≤ i) (h2 : i < hi)
    (hne : word d (tabA tp i) ≠ BitVec.allOnes 64) : blkR d (tabA tp i) 128 ∈ stBlksIn d tp lo hi := by
  unfold stBlksIn
  refine List.mem_filterMap.mpr ⟨i, List.mem_range'_1.mpr ⟨h1, by omega⟩, ?_⟩
  simp only [hne, ↓reduceIte]

/-- The states' blocks of tables `lo ≤ i < hi`, their words 0 and 8 kept. -/
theorem stBlksIn_congr {d d' : DataMem} {tp : BitVec 64} {lo hi : Nat}
    (hw : ∀ i, lo ≤ i → i < hi → word d' (tabA tp i) = word d (tabA tp i) ∧
      word d' (tabA tp i + BitVec.ofNat 64 8) = word d (tabA tp i + BitVec.ofNat 64 8)) :
    stBlksIn d' tp lo hi = stBlksIn d tp lo hi := by
  unfold stBlksIn
  refine filterMap_congr' fun i hi' => ?_
  obtain ⟨a, b⟩ := List.mem_range'_1.mp hi'
  obtain ⟨w0, w8⟩ := hw i a (by omega)
  have hb : blkR d' (tabA tp i) 128 = blkR d (tabA tp i) 128 := by
    unfold blkR blkAt capAt ptrAt
    rw [w0, w8]
  rw [w0, hb]

/-- **The owned blocks around table `t`'s state.** -/
theorem blks_split {m : MachineData} {d : DataMem} {tp : BitVec 64} {t : Nat} (ht : t < nA m)
    (hne : word d (tabA tp t) ≠ BitVec.allOnes 64) :
    blks m d tp = [(tp, 72 * nA m), blkR d (fa m 472) 16, blkR d (fa m 584) 16] ++
      (stBlksIn d tp 0 t ++ blkR d (tabA tp t) 128 :: stBlksIn d tp (t + 1) (nA m)) := by
  unfold blks stBlks
  rw [stBlksIn_app d tp (Nat.zero_le t) (Nat.le_of_lt ht), ConstraintsProveKit.stBlksIn_split ht]
  simp only [hne, ↓reduceIte, List.singleton_append]

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- A byte below the saves is data memory at a cut. -/
theorem lo_data (hpre : Pre K Kc D m) {d : DataMem} (hko : KeptOut m.dmem d (PsBlocks m)) {q : BitVec 64}
    (hq : Lo K m q) : (d.get? q).isSome := by
  obtain ⟨g1, g2, g3, gw, gs, -⟩ := geo hpre
  have hS := hpre.wMap (Stack K m) (by simp)
  have hn := hS.2
  simp only [Stack] at hS hn
  unfold NoWrap at hn
  have hin : InRange (W K m) (stack + K + 8) q := by
    rw [inRange_iff hn]; unfold Lo at hq; omega
  exact hko q (fun hp => (hpre.psBlk q hp).1 (Stack K m) (by simp [wrL]) hin) (mapped_in hS.1 hin)

theorem lo_notReg (hpre : Pre K Kc D m) {q : BitVec 64} (hq : Lo K m q) : ¬InRange base size q := fun h => by
  have e : base + BitVec.ofNat 64 (q - base).toNat = q := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  exact lo_reg hpre hq _ h e

theorem inP_lo (hpre : Pre K Kc D m) {q : BitVec 64} (hq : InP m q) : Lo K m q := by
  obtain ⟨g1, g2, g3, gw, gs, gg, -⟩ := geo hpre
  obtain ⟨r, hr, a, b⟩ := hq
  have := protR_le r hr
  unfold Lo
  constructor <;> omega

/-- What the steps of the fold at eight rows may write, from `dispatch`'s return (`d0`): table `t`'s first 24
bytes, below the saves off the protected words, the registry, bytes not data memory, the old state's block. -/
def WrF (K : Nat) (m : MachineData) (tp : BitVec 64) (t : Nat) (d0 : DataMem) (q : BitVec 64) : Prop :=
  ((tabA tp t).toNat ≤ q.toNat ∧ q.toNat < (tabA tp t).toNat + 24) ∨ (Lo K m q ∧ ¬InP m q) ∨ InRange base size q ∨
    d0.get? q = none ∨ InRange (blkR d0 (tabA tp t) 128).1 (blkR d0 (tabA tp t) 128).2 q

/-- The protected frame words, through `WrF`. -/
theorem wrF_frame (hpre : Pre K Kc D m) {d0 d : DataMem} {tp : BitVec 64} {ts : List Tab} {kj rows : Nat → Nat}
    {eqr chi : List V} (hR : InRounds K m tp d0 ts kj rows eqr chi) (hko : KeptOut m.dmem d0 (PsBlocks m)) {t : Nat}
    (ht : t < nA m) (hne : word d0 (tabA tp t) ≠ BitVec.allOnes 64) (hf : SameOutside d0 d (WrF K m tp t d0)) :
    FrameKept m d0 d := by
  have mBo : blkR d0 (tabA tp t) 128 ∈ blks m d0 tp := by
    rw [blks_split ht hne]; exact List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
  have hT0 : (tp, 72 * nA m) ∈ blks m d0 tp := by simp [blks]
  have htn := (hR.hp.map _ hT0).2
  unfold NoWrap at htn
  have eT : (tabA tp t).toNat = tp.toNat + 72 * t := toNat_add_ofNat _ _ (by simp only at htn; omega)
  have keepP : ∀ q, InP m q → d.get? q = d0.get? q := fun q hq => by
    have hl := inP_lo hpre hq
    refine hf q fun hx => ?_
    rcases hx with hx | hx | hx | hx | hx
    · refine blk_lo hpre hR.hp hT0 ?_ hl
      rw [inRange_iff htn]
      rw [eT] at hx
      have : 72 * t + 72 ≤ 72 * nA m := by omega
      exact ⟨by simp only; omega, by simp only; omega⟩
    · exact hx.2 hq
    · exact lo_notReg hpre hl hx
    · have := lo_data hpre hko hl; rw [hx] at this; exact absurd this (by simp)
    · exact blk_lo hpre hR.hp mBo hx hl
  exact fun o ho => word_congr fun i hi => keepP _ (prot_in hpre ho hi)

/-- The tables' words but table `t`'s first 24 bytes, through `WrF`. -/
theorem wrF_tab (hpre : Pre K Kc D m) {d0 d : DataMem} {tp : BitVec 64} {ts : List Tab} {kj rows : Nat → Nat}
    {eqr chi : List V} (hR : InRounds K m tp d0 ts kj rows eqr chi) {t : Nat} (ht : t < nA m)
    (hne : word d0 (tabA tp t) ≠ BitVec.allOnes 64) (hBo0 : (blkR d0 (tabA tp t) 128).2 ≠ 0)
    (hf : SameOutside d0 d (WrF K m tp t d0)) : ∀ i < nA m, ∀ o, o + 8 ≤ 72 → (i ≠ t ∨ 24 ≤ o) →
      word d (at' (tabA tp i) o) = word d0 (at' (tabA tp i) o) := by
  have hsplit := blks_split (m := m) ht hne
  have hH0 := hR.hp
  rw [hsplit] at hH0
  have mBo : blkR d0 (tabA tp t) 128 ∈ blks m d0 tp := by
    rw [hsplit]; exact List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
  have hT0 : (tp, 72 * nA m) ∈ blks m d0 tp := by simp [blks]
  have htn := (hR.hp.map _ hT0).2
  unfold NoWrap at htn
  have htn' : tp.toNat + 72 * nA m ≤ 2 ^ 64 := htn
  have eT : ∀ i, i < nA m → (tabA tp i).toNat = tp.toNat + 72 * i := fun i hi =>
    toNat_add_ofNat _ _ (by omega)
  have hs : List.Pairwise (fun a b : BitVec 64 × Nat => a.2 ≠ 0 → b.2 ≠ 0 → Apart a.1 a.2 b.1 b.2)
      ((tp, 72 * nA m) :: blkR d0 (fa m 472) 16 :: blkR d0 (fa m 584) 16 :: (stBlksIn d0 tp 0 t ++
        blkR d0 (tabA tp t) 128 :: (stBlksIn d0 tp (t + 1) (nA m) ++ wrL K m))) := by
    have h := hH0.sep
    unfold ADCallees.Sep at h
    simp only [List.cons_append, List.nil_append, List.append_assoc] at h
    exact h
  obtain ⟨sT, -⟩ := List.pairwise_cons.mp hs
  have hnwB : ∀ r ∈ blks m d0 tp, NoWrap r.1 r.2 := fun r hr => (hR.hp.map r hr).2
  have hTBo : Apart tp (72 * nA m) (blkR d0 (tabA tp t) 128).1 (blkR d0 (tabA tp t) 128).2 :=
    sT _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)))
      (by omega) hBo0
  have keep : ∀ q, (d0.get? q).isSome → ¬InRange base size q → ¬Lo K m q → ¬((tabA tp t).toNat ≤ q.toNat ∧
      q.toNat < (tabA tp t).toNat + 24) → ¬InRange (blkR d0 (tabA tp t) 128).1 (blkR d0 (tabA tp t) 128).2 q →
      d.get? q = d0.get? q := fun q h1 h2 h3 h4 h5 => hf q fun hx => by
    rcases hx with hx | hx | hx | hx | hx
    · exact h4 hx
    · exact h3 hx.1
    · exact h2 hx
    · rw [hx] at h1; exact absurd h1 (by simp)
    · exact h5 hx
  have hwd : ∀ i < nA m, ∀ o, o + 8 ≤ 72 → (i ≠ t ∨ 24 ≤ o) →
      word d (at' (tabA tp i) o) = word d0 (at' (tabA tp i) o) := fun i hi o ho hio =>
    word_congr fun c hc => by
      have h72 : 72 * i + 72 ≤ 72 * nA m := by omega
      have e : (at' (tabA tp i) o + BitVec.ofNat 64 c).toNat = tp.toNat + 72 * i + o + c := by
        have e1 : (at' (tabA tp i) o).toNat = tp.toNat + 72 * i + o := by
          rw [at', toNat_add_ofNat _ _ (by rw [eT i hi]; omega), eT i hi]
        rw [toNat_add_ofNat _ _ (by rw [e1]; omega), e1]
      have hq : InRange (tp, 72 * nA m).1 (tp, 72 * nA m).2 (at' (tabA tp i) o + BitVec.ofNat 64 c) := by
        rw [inRange_iff htn, e]; simp only; constructor <;> omega
      refine keep _ (mapped_in (hR.hp.map _ hT0).1 hq) (blk_reg hR.hp hT0 hq) (blk_lo hpre hR.hp hT0 hq)
        (fun hx => ?_) (fun hx => notIn_of_apart hTBo htn (hnwB _ mBo) hq hx)
      rw [e, eT t ht] at hx
      rcases hio with h1 | h1
      · rcases Nat.lt_or_gt_of_ne h1 with h2 | h2
        · have : 72 * i + 72 ≤ 72 * t := by omega
          omega
        · have : 72 * t + 72 ≤ 72 * i := by omega
          omega
      · omega
  exact hwd

/-- **What the rounds keep through the fold at eight rows**: table `t` replaced by its new table. -/
theorem inRounds_swap (hpre : Pre K Kc D m) {d0 d : DataMem} {tp : BitVec 64} {ts : List Tab}
    {kj rows rows' : Nat → Nat} {eqr chi : List V} (hR : InRounds K m tp d0 ts kj rows eqr chi)
    (hko : KeptOut m.dmem d0 (PsBlocks m)) (h8 : ∀ i, 8 < rows i → 8 ∣ rows i) {t : Nat} (ht : t < nA m)
    (hne : word d0 (tabA tp t) ≠ BitVec.allOnes 64) (hBo0 : (blkR d0 (tabA tp t) 128).2 ≠ 0)
    (hf : SameOutside d0 d (WrF K m tp t d0))
    (hlv : ∀ q, (d0.get? q).isSome → q ≠ (blkR d0 (tabA tp t) 128).1 → live d q = live d0 q) {tb : Tab}
    (hT : TabAt m.dmem d (tabA tp t) (airA m t) tb (rows' t)) (hj : tb.state.isSome ↔ kj t < tb.air.tau)
    (hrw : ∀ i, i ≠ t → rows' i = rows i) (hH : Heap K m d (blks m d tp)) :
    InRounds K m tp d (ts.set t tb) kj rows' eqr chi := by
  have hsplit := blks_split (m := m) ht hne
  have hH0 := hR.hp
  rw [hsplit] at hH0
  have hT0 : (tp, 72 * nA m) ∈ blks m d0 tp := by simp [blks]
  have htn := (hR.hp.map _ hT0).2
  unfold NoWrap at htn
  have eT : ∀ i, i < nA m → (tabA tp i).toNat = tp.toNat + 72 * i := fun i hi =>
    toNat_add_ofNat _ _ (by simp only at htn; omega)
  have keep : ∀ q, (d0.get? q).isSome → ¬InRange base size q → ¬Lo K m q → ¬((tabA tp t).toNat ≤ q.toNat ∧
      q.toNat < (tabA tp t).toNat + 24) → ¬InRange (blkR d0 (tabA tp t) 128).1 (blkR d0 (tabA tp t) 128).2 q →
      d.get? q = d0.get? q := fun q h1 h2 h3 h4 h5 => hf q fun hx => by
    rcases hx with hx | hx | hx | hx | hx
    · exact h4 hx
    · exact h3 hx.1
    · exact h2 hx
    · rw [hx] at h1; exact absurd h1 (by simp)
    · exact h5 hx
  -- The pairwise separation of the blocks, table `t`'s state's in the middle.
  have hs : List.Pairwise (fun a b : BitVec 64 × Nat => a.2 ≠ 0 → b.2 ≠ 0 → Apart a.1 a.2 b.1 b.2)
      ((tp, 72 * nA m) :: blkR d0 (fa m 472) 16 :: blkR d0 (fa m 584) 16 :: (stBlksIn d0 tp 0 t ++
        blkR d0 (tabA tp t) 128 :: (stBlksIn d0 tp (t + 1) (nA m) ++ wrL K m))) := by
    have h := hH0.sep
    unfold ADCallees.Sep at h
    simp only [List.cons_append, List.nil_append, List.append_assoc] at h
    exact h
  obtain ⟨sT, hs1⟩ := List.pairwise_cons.mp hs
  obtain ⟨sE, hs2⟩ := List.pairwise_cons.mp hs1
  obtain ⟨sC, hs3⟩ := List.pairwise_cons.mp hs2
  obtain ⟨-, hs4, s1B⟩ := List.pairwise_append.mp hs3
  obtain ⟨sBo, -⟩ := List.pairwise_cons.mp hs4
  have mBo : blkR d0 (tabA tp t) 128 ∈ blks m d0 tp := by
    rw [hsplit]; exact List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
  have mL1 : ∀ a ∈ stBlksIn d0 tp 0 t, a ∈ blks m d0 tp := fun a ha => by
    rw [hsplit]; exact List.mem_append_right _ (List.mem_append_left _ ha)
  have mL2 : ∀ a ∈ stBlksIn d0 tp (t + 1) (nA m), a ∈ blks m d0 tp := fun a ha => by
    rw [hsplit]; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ ha))
  have mE : blkR d0 (fa m 472) 16 ∈ blks m d0 tp := by simp [blks]
  have mC : blkR d0 (fa m 584) 16 ∈ blks m d0 tp := by simp [blks]
  have hnwB : ∀ r ∈ blks m d0 tp, NoWrap r.1 r.2 := fun r hr => (hR.hp.map r hr).2
  -- A byte of the tables' block off table `t`'s first 24 bytes, or of a block apart from the tables' and `Bo`.
  have inT : ∀ q, ((tabA tp t).toNat ≤ q.toNat ∧ q.toNat < (tabA tp t).toNat + 24) →
      InRange (tp, 72 * nA m).1 (tp, 72 * nA m).2 q := fun q hx => by
    rw [inRange_iff htn]
    rw [eT t ht] at hx
    have : 72 * t + 72 ≤ 72 * nA m := by omega
    exact ⟨by simp only; omega, by simp only; omega⟩
  have kb : ∀ r ∈ blks m d0 tp, (r.2 ≠ 0 → 72 * nA m ≠ 0 → Apart r.1 r.2 tp (72 * nA m)) →
      (r.2 ≠ 0 → (blkR d0 (tabA tp t) 128).2 ≠ 0 →
        Apart r.1 r.2 (blkR d0 (tabA tp t) 128).1 (blkR d0 (tabA tp t) 128).2) → KeepB d0 d r :=
    fun r hr hA1 hA2 q hq => by
      have hr0 : r.2 ≠ 0 := by intro h0; unfold InRange at hq; omega
      refine keep q (mapped_in (hR.hp.map r hr).1 hq) (blk_reg hR.hp hr hq) (blk_lo hpre hR.hp hr hq)
        (fun hx => ?_) (fun hx => ?_)
      · have hqT := inT q hx
        have hT0' : 72 * nA m ≠ 0 := by intro h0; unfold InRange at hqT; simp only at hqT; omega
        exact notIn_of_apart (hA1 hr0 hT0') (hnwB r hr) htn hq hqT
      · have hb0 : (blkR d0 (tabA tp t) 128).2 ≠ 0 := by intro h0; unfold InRange at hx; omega
        exact notIn_of_apart (hA2 hr0 hb0) (hnwB r hr) (hnwB _ mBo) hq hx
  have sym : ∀ a b : BitVec 64 × Nat, (a.2 ≠ 0 → b.2 ≠ 0 → Apart a.1 a.2 b.1 b.2) →
      (b.2 ≠ 0 → a.2 ≠ 0 → Apart b.1 b.2 a.1 a.2) := fun a b h h1 h2 => (h h2 h1).symm
  have kE : KeepB d0 d (blkR d0 (fa m 472) 16) :=
    kb _ mE (sym _ _ (sT _ List.mem_cons_self)) (sE _ (List.mem_cons_of_mem _
      (List.mem_append_right _ List.mem_cons_self)))
  have kC : KeepB d0 d (blkR d0 (fa m 584) 16) :=
    kb _ mC (sym _ _ (sT _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      (sC _ (List.mem_append_right _ List.mem_cons_self))
  have kL1 : ∀ a ∈ stBlksIn d0 tp 0 t, KeepB d0 d a := fun a ha =>
    kb _ (mL1 a ha) (sym _ _ (sT _ (by simp [ha]))) (s1B a ha _ List.mem_cons_self)
  have kL2 : ∀ a ∈ stBlksIn d0 tp (t + 1) (nA m), KeepB d0 d a := fun a ha =>
    kb _ (mL2 a ha) (sym _ _ (sT _ (by simp [ha]))) (sym _ _ (sBo _ (List.mem_append_left _ ha)))
  -- The protected frame words.
  have keepP : ∀ q, InP m q → d.get? q = d0.get? q := fun q hq => by
    have hl := inP_lo hpre hq
    refine hf q fun hx => ?_
    rcases hx with hx | hx | hx | hx | hx
    · exact blk_lo hpre hR.hp (by simp [blks]) (inT q hx) hl
    · exact hx.2 hq
    · exact lo_notReg hpre hl hx
    · have := lo_data hpre hko hl; rw [hx] at this; exact absurd this (by simp)
    · exact blk_lo hpre hR.hp mBo hx hl
  have hfw : FrameKept m d0 d := fun o ho => word_congr fun i hi => keepP _ (prot_in hpre ho hi)
  -- The tables' words but table `t`'s first 24 bytes.
  have htn' : tp.toNat + 72 * nA m ≤ 2 ^ 64 := htn
  have hTBo : Apart tp (72 * nA m) (blkR d0 (tabA tp t) 128).1 (blkR d0 (tabA tp t) 128).2 :=
    sT _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)))
      (by omega) hBo0
  have hwd : ∀ i < nA m, ∀ o, o + 8 ≤ 72 → (i ≠ t ∨ 24 ≤ o) →
      word d (at' (tabA tp i) o) = word d0 (at' (tabA tp i) o) := fun i hi o ho hio =>
    word_congr fun c hc => by
      have h72 : 72 * i + 72 ≤ 72 * nA m := by omega
      have e : (at' (tabA tp i) o + BitVec.ofNat 64 c).toNat = tp.toNat + 72 * i + o + c := by
        have e1 : (at' (tabA tp i) o).toNat = tp.toNat + 72 * i + o := by
          rw [at', toNat_add_ofNat _ _ (by rw [eT i hi]; omega), eT i hi]
        rw [toNat_add_ofNat _ _ (by rw [e1]; omega), e1]
      have hq : InRange (tp, 72 * nA m).1 (tp, 72 * nA m).2 (at' (tabA tp i) o + BitVec.ofNat 64 c) := by
        rw [inRange_iff htn, e]; simp only; constructor <;> omega
      refine keep _ (mapped_in (hR.hp.map _ hT0).1 hq) (blk_reg hR.hp hT0 hq) (blk_lo hpre hR.hp hT0 hq)
        (fun hx => ?_) (fun hx => notIn_of_apart hTBo htn (hnwB _ mBo) hq hx)
      rw [e, eT t ht] at hx
      rcases hio with h1 | h1
      · rcases Nat.lt_or_gt_of_ne h1 with h2 | h2
        · have : 72 * i + 72 ≤ 72 * t := by omega
          omega
        · have : 72 * t + 72 ≤ 72 * i := by omega
          omega
      · omega
  -- The other tables' states' words.
  have hst : ∀ i < nA m, i ≠ t → word d0 (tabA tp i) ≠ BitVec.allOnes 64 →
      lenAt d0 (tabA tp i) ≤ capAt d0 (tabA tp i) → ∀ o, o + 16 ≤ 128 * lenAt d0 (tabA tp i) →
      word128 d (at' (ptrAt d0 (tabA tp i)) o) = word128 d0 (at' (ptrAt d0 (tabA tp i)) o) := by
    intro i hi hit hne' hle o ho
    have hc0 : capAt d0 (tabA tp i) ≠ 0 := by omega
    have hb : (blkR d0 (tabA tp i) 128).2 = capAt d0 (tabA tp i) * 128 := by
      simp only [blkR, blkAt, hc0, ↓reduceIte]
    rcases Nat.lt_or_gt_of_ne hit with h2 | h2
    · have hm := mem_stBlksIn (d := d0) (tp := tp) (lo := 0) (hi := t) (Nat.zero_le i) h2 hne'
      exact keepB_word128 (hnwB _ (mL1 _ hm)) (kL1 _ hm) (by rw [hb]; omega)
    · have hm := mem_stBlksIn (d := d0) (tp := tp) (lo := t + 1) (hi := nA m) h2 hi hne'
      exact keepB_word128 (hnwB _ (mL2 _ hm)) (kL2 _ hm) (by rw [hb]; omega)
  -- `eq` and `chi`.
  have baseNe : ∀ r : BitVec 64 × Nat, (r.2 ≠ 0 → (blkR d0 (tabA tp t) 128).2 ≠ 0 →
      Apart r.1 r.2 (blkR d0 (tabA tp t) 128).1 (blkR d0 (tabA tp t) 128).2) → r.2 ≠ 0 →
      r.1 ≠ (blkR d0 (tabA tp t) 128).1 := fun r hA h0 he => by
    have := hA h0 hBo0
    unfold Apart at this
    rw [he] at this
    omega
  have vk : ∀ o, (o = 472 ∨ o = 584) → blkR d0 (fa m o) 16 ∈ blks m d0 tp →
      (blkR d0 (fa m o) 16).1 ≠ (blkR d0 (tabA tp t) 128).1 ∨ (blkR d0 (fa m o) 16).2 = 0 →
      KeepB d0 d (blkR d0 (fa m o) 16) → ∀ {xs : List V}, VecAt d0 (fa m o) 16 ∧ vecV d0 (fa m o) = xs →
      VecAt d (fa m o) 16 ∧ vecV d (fa m o) = xs := by
    intro o ho hmem hne' hkb xs hx
    have hp : ∃ r ∈ protR, r.1 ≤ o ∧ o + 24 ≤ r.2 := by rcases ho with rfl | rfl <;> decide
    obtain ⟨r, hr, a, b⟩ := hp
    refine (vec_keepB hx (hfw o ⟨r, hr, a, by omega⟩) (by rw [fa_add]; exact hfw _ ⟨r, hr, by omega, by omega⟩)
      (by rw [fa_add]; exact hfw _ ⟨r, hr, by omega, by omega⟩) hkb fun hc0 => ?_).1
    have hsz : (blkR d0 (fa m o) 16).2 = capAt d0 (fa m o) * 16 := by simp only [blkR, blkAt, hc0, ↓reduceIte]
    have hs0 : (blkR d0 (fa m o) 16).2 ≠ 0 := by rw [hsz]; have := Nat.pos_of_ne_zero hc0; omega
    refine hlv _ ?_ (hne'.resolve_right hs0)
    have := (hR.hp.map _ hmem).1 0 (by omega)
    rwa [add_ofNat_zero] at this
  have hEne : (blkR d0 (fa m 472) 16).1 ≠ (blkR d0 (tabA tp t) 128).1 ∨ (blkR d0 (fa m 472) 16).2 = 0 := by
    by_cases h0 : (blkR d0 (fa m 472) 16).2 = 0
    · exact .inr h0
    · exact .inl (baseNe _ (sE _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))) h0)
  have hCne : (blkR d0 (fa m 584) 16).1 ≠ (blkR d0 (tabA tp t) 128).1 ∨ (blkR d0 (fa m 584) 16).2 = 0 := by
    by_cases h0 : (blkR d0 (fa m 584) 16).2 = 0
    · exact .inr h0
    · exact .inl (baseNe _ (sC _ (List.mem_append_right _ List.mem_cons_self)) h0)
  have hoffs : ∀ p ∈ wsS m tp, p.1 ∈ [72, 168, 176, 184, 280, 312, 608, 616] := by
    intro p hp
    simp only [wsS, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hd : ∀ o ∈ [72, 168, 176, 184, 280, 312, 608, 616], ∃ r ∈ protR, r.1 ≤ o ∧ o + 8 ≤ r.2 := by decide
  have hlen : ts.length = nA m := hR.tabs.len
  have hget : ∀ i, (ts.set t tb).getD i tab0 = if i = t then tb else ts.getD i tab0 := by
    intro i
    by_cases hi : i = t
    · subst hi
      simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self (show i < ts.length by omega), Option.getD_some,
        ↓reduceIte]
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hi), hi, ↓reduceIte]
  refine ⟨fun p hp => (hfw p.1 (hd _ (hoffs p hp))).trans (hR.ws p hp),
    ⟨by rw [List.length_set, hlen], fun i hi => ?_, fun i hi => ?_⟩, hH,
    vk 472 (.inl rfl) mE hEne kE hR.eqV, vk 584 (.inr rfl) mC hCne kC hR.chiV, hR.chiL⟩
  · rw [hget i]
    by_cases hit : i = t
    · subst hit
      simp only [↓reduceIte]
      exact hT
    · simp only [hit, ↓reduceIte]
      rw [hrw i hit]
      exact TabAt.keep (hR.tabs.tab i hi) (h8 _) (fun o ho => hwd i hi o ho (.inl hit)) (hst i hi hit)
  · rw [hget i]
    by_cases hit : i = t
    · subst hit
      simp only [↓reduceIte]
      exact hj
    · simp only [hit, ↓reduceIte]
      exact hR.tabs.joined i hi
end

end

end X86.Pilot.ConstraintsProveFold3Kit
