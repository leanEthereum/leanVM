module

public import X86.Pilot.NodeAggKit2

/-!
# `Node::__aggregate_with`: the steps' kit, part 3

The claim lists (`ListsAt`): one child at a time (`lBlks_succ`, `mem_lBlks`), a vector's header moved or kept
(`HdrEq`, `vec_move`, `claimsV_move`), the lists through writes that miss them (`lists_keep`), a copy's claims
(`claimsB_copied`); two ranges of a separated list (`sep_mem`); what every cut keeps through writes to bytes not data
memory at the entry (`body_new`); the read-only bytes through a walk (`ro_lim`, `child_word1`).
-/

namespace X86.Pilot.NodeAggKit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts

@[expose] public section

/-- A range none of whose bytes is data memory misses every byte that is. -/
theorem notIn_new {d : DataMem} {p q : BitVec 64} {n : Nat} (hn : ∀ t < n, d.get? (p + BitVec.ofNat 64 t) = none)
    (hq : (d.get? q).isSome) : ¬InRange p n q := fun h => by
  rw [in_blk (P := fun q => d.get? q = none) hn h] at hq
  exact absurd hq (by decide)

/-- Two distinct nonempty ranges of a separated list are apart. -/
theorem sep_mem {l : List (BitVec 64 × Nat)} (h : Sep l) {a b : BitVec 64 × Nat} (ha : a ∈ l) (hb : b ∈ l)
    (hne : a ≠ b) (h0 : a.2 ≠ 0) (h0' : b.2 ≠ 0) : Apart a.1 a.2 b.1 b.2 := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rw [ADCallees.Sep, List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hne
      · exact h.1 b hb' h0 h0'
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact (h.1 a ha' h0' h0).symm
      · exact ih h.2 ha' hb'

/-! ## The claim lists -/

theorem lBlks_succ (d : DataMem) (L : BitVec 64) (i : Nat) :
    lBlks d L (i + 1) = lBlks d L i ++ [blkR d (lvA L i 0) 64, blkR d (lvA L i 24) 64] := by
  simp [lBlks, List.range_succ]

theorem mem_lBlks {d : DataMem} {L : BitVec 64} {i : Nat} {r : BitVec 64 × Nat} :
    r ∈ lBlks d L i ↔ ∃ j < i, r = blkR d (lvA L j 0) 64 ∨ r = blkR d (lvA L j 24) 64 := by
  simp [lBlks]

/-- The header at `v'` in `d'` reads as the one at `v` in `d`. -/
def HdrEq (d : DataMem) (v : BitVec 64) (d' : DataMem) (v' : BitVec 64) : Prop :=
  word d' v' = word d v ∧ ptrAt d' v' = ptrAt d v ∧ lenAt d' v' = lenAt d v

theorem capAt_move {d d' : DataMem} {v v' : BitVec 64} (h : HdrEq d v d' v') : capAt d' v' = capAt d v := by
  unfold capAt; rw [h.1]

theorem blkR_move {d d' : DataMem} {v v' : BitVec 64} {e : Nat} (h : HdrEq d v d' v') :
    blkR d' v' e = blkR d v e := by
  unfold blkR blkAt; rw [capAt_move h, h.2.1]

theorem lBlks_move {d d' : DataMem} {L : BitVec 64} {i : Nat}
    (h : ∀ j < i, HdrEq d (lvA L j 0) d' (lvA L j 0) ∧ HdrEq d (lvA L j 24) d' (lvA L j 24)) :
    lBlks d' L i = lBlks d L i := by
  induction i with
  | zero => simp [lBlks]
  | succ i ih =>
    rw [lBlks_succ, lBlks_succ, ih fun j hj => h j (by omega), blkR_move (h i (by omega)).1,
      blkR_move (h i (by omega)).2]

section
variable [AllocModel]

/-- **A vector moved**: its header read at `v'` in `d'`, its block kept in the registry and apart from `v'`. -/
theorem vec_move {d d' : DataMem} {v v' : BitVec 64} {e : Nat} (h : VecAt d v e) (hh : HdrEq d v d' v')
    (hk : Kept d d') (hlv : capAt d v ≠ 0 → live d' (ptrAt d v) = live d (ptrAt d v))
    (hap : capAt d v ≠ 0 → Apart (ptrAt d v) (capAt d v * e) v' 24) : VecAt d' v' e := by
  have hc := capAt_move hh
  refine ⟨by rw [hh.2.2, hc]; exact h.le, by rw [hc]; exact h.capOk, fun h0 => ?_⟩
  rw [hc] at h0 ⊢
  rw [hh.2.1]
  obtain ⟨a, b, c, e', f, -⟩ := h.own h0
  exact ⟨a, (hlv h0).trans b, c.of_kept hk, e', f, hap h0⟩

/-- **A vector's claims moved**: its header read at `v'` in `d'`, its block's bytes kept. -/
theorem claimsV_move {d d' : DataMem} {v v' : BitVec 64} (h : VecAt d v 64) (hh : HdrEq d v d' v')
    (hb : ∀ q, InRange (ptrAt d v) (blkAt d v 64) q → d'.get? q = d.get? q) : claimsV d' v' = claimsV d v := by
  unfold claimsV claimsB
  rw [hh.2.1, hh.2.2]
  refine List.map_congr_left fun t ht => ?_
  rw [List.mem_range] at ht
  unfold bytesAt
  refine List.map_congr_left fun b hb' => ?_
  rw [List.mem_range] at hb'
  have hle := h.le
  have hcap := h.capOk
  have h0 : capAt d v ≠ 0 := by omega
  rw [hb (ptrAt d v + BitVec.ofNat 64 (64 * t) + BitVec.ofNat 64 b) ?_]
  unfold InRange blkAt
  rw [ite_eq_right h0, BitVec.add_assoc, BitVec.add_comm (ptrAt d v), BitVec.add_sub_cancel, ← BitVec.ofNat_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [Nat.reducePow] at hcap ⊢; omega)]
  omega

end

/-- **A copy's claims**: `n` claims copied word by word read as the source's. -/
theorem claimsB_copied {m1 : MachineData} {d : DataMem} {p s : BitVec 64} {n : Nat}
    (h : ClaimLists.Copied m1 d p s n) (hm : Mapped d p (64 * n)) (hm' : Mapped m1.dmem s (64 * n)) :
    claimsB d p n = claimsB m1.dmem s n := by
  unfold claimsB
  refine List.map_congr_left fun t ht => ?_
  rw [List.mem_range] at ht
  unfold bytesAt
  refine List.map_congr_left fun b hb => ?_
  rw [List.mem_range] at hb
  have e : 64 * t + b = 64 * t + 8 * (b / 8) + b % 8 := by omega
  rw [← add_ofNat_add p (64 * t) b, ← add_ofNat_add s (64 * t) b, e, add_ofNat_add p (64 * t + 8 * (b / 8)) (b % 8),
    add_ofNat_add s (64 * t + 8 * (b / 8)) (b % 8),
    get?_of_word (hm.shift (o := 64 * t + 8 * (b / 8)) (n' := 8) (by omega)) (by omega),
    get?_of_word (hm'.shift (o := 64 * t + 8 * (b / 8)) (n' := 8) (by omega)) (by omega), h t ht (b / 8) (by omega)]

section
variable [AllocModel]

omit [AllocModel] in
/-- The lists' headers through writes that miss `L`'s block below child `i`. -/
theorem hdr_keep {d d' : DataMem} {L : BitVec 64} {n i : Nat} (hin : i ≤ n) (hnw : NoWrap L (48 * n))
    {Y : BitVec 64 → Prop} (hf : SameOutside d d' Y) (hY : ∀ q, Y q → ¬InRange L (48 * i) q) :
    ∀ j < i, ∀ s, s = 0 ∨ s = 24 → HdrEq d (lvA L j s) d' (lvA L j s) := by
  unfold NoWrap at hnw
  have hw : ∀ j < i, ∀ s, s ≤ 24 → ∀ o, o ≤ 16 → word d' (lvA L j s + BitVec.ofNat 64 o) =
      word d (lvA L j s + BitVec.ofNat 64 o) := fun j hj s hs o ho => hf.word fun b hb hx => hY _ hx (by
    rw [lvA, ← add_ofNat_add, ← add_ofNat_add, inRange_iff (show L.toNat + 48 * i ≤ 2 ^ 64 by omega),
      toNat_add_ofNat _ _ (by omega)]
    omega)
  intro j hj s hs
  have h0 := hw j hj s (by omega) 0 (by omega)
  rw [BitVec.add_zero] at h0
  exact ⟨h0, hw j hj s (by omega) 8 (by omega), congrArg BitVec.toNat (hw j hj s (by omega) 16 (by omega))⟩

omit [AllocModel] in
theorem lBlks_keep {d d' : DataMem} {L : BitVec 64} {n i : Nat} (hin : i ≤ n) (hnw : NoWrap L (48 * n))
    {Y : BitVec 64 → Prop} (hf : SameOutside d d' Y) (hY : ∀ q, Y q → ¬InRange L (48 * i) q) :
    lBlks d' L i = lBlks d L i :=
  lBlks_move fun j hj => ⟨hdr_keep hin hnw hf hY j hj 0 (.inl rfl), hdr_keep hin hnw hf hY j hj 24 (.inr rfl)⟩

omit [AllocModel] in
/-- `n` claims through writes that keep their bytes. -/
theorem claimsB_congr {d d' : DataMem} {p : BitVec 64} {n : Nat}
    (h : ∀ t < 64 * n, d'.get? (p + BitVec.ofNat 64 t) = d.get? (p + BitVec.ofNat 64 t)) :
    claimsB d' p n = claimsB d p n := by
  unfold claimsB
  refine List.map_congr_left fun t ht => ?_
  rw [List.mem_range] at ht
  unfold bytesAt
  refine List.map_congr_left fun b hb => ?_
  rw [List.mem_range] at hb
  rw [← add_ofNat_add p (64 * t) b, h _ (by omega)]

/-- A list's block: data memory, not wrapping, apart from the registry, live. -/
theorem lists_blk {m : MachineData} {d : DataMem} {L : BitVec 64} {n i : Nat} (h : ListsAt m d L n i) :
    ∀ r ∈ lBlks d L i, r.2 ≠ 0 → Mapped d r.1 r.2 ∧ NoWrap r.1 r.2 ∧ Apart r.1 r.2 base size ∧
      live d r.1 = some r.2 := by
  intro r hr h0
  obtain ⟨j, hj, hr'⟩ := mem_lBlks.mp hr
  have one : ∀ s ∈ [0, 24], (blkR d (lvA L j s) 64).2 ≠ 0 → Mapped d (blkR d (lvA L j s) 64).1
      (blkR d (lvA L j s) 64).2 ∧ NoWrap (blkR d (lvA L j s) 64).1 (blkR d (lvA L j s) 64).2 ∧
      Apart (blkR d (lvA L j s) 64).1 (blkR d (lvA L j s) 64).2 base size ∧
      live d (blkR d (lvA L j s) 64).1 = some (blkR d (lvA L j s) 64).2 := fun s hs h0 => by
    obtain ⟨hv, -⟩ := h.vec j hj s hs
    have hc : capAt d (lvA L j s) ≠ 0 := fun e => h0 (by
      show blkAt d _ 64 = 0
      unfold blkAt; rw [ite_eq_left e])
    obtain ⟨-, a, b, c, e, -⟩ := hv.own hc
    show Mapped d (ptrAt d _) (blkAt d _ 64) ∧ NoWrap (ptrAt d _) (blkAt d _ 64) ∧
      Apart (ptrAt d _) (blkAt d _ 64) base size ∧ live d (ptrAt d _) = some (blkAt d _ 64)
    unfold blkAt
    rw [ite_eq_right hc]
    exact ⟨b, c, e, a⟩
  rcases hr' with rfl | rfl
  · exact one 0 (by simp) h0
  · exact one 24 (by simp) h0

/-- **The lists through writes that miss them**: their headers in `L`'s block and their blocks, the registry's
entries of their blocks kept. -/
theorem lists_keep {m : MachineData} {d d' : DataMem} {L : BitVec 64} {n i : Nat} (h : ListsAt m d L n i)
    (hin : i ≤ n) (hnw : NoWrap L (48 * n)) {Y : BitVec 64 → Prop} (hf : SameOutside d d' Y) (hk : Kept d d')
    (hY : ∀ q, Y q → ¬InRange L (48 * i) q ∧ ¬InAny (lBlks d L i) q)
    (hlv : ∀ r ∈ lBlks d L i, r.2 ≠ 0 → live d' r.1 = live d r.1) : ListsAt m d' L n i := by
  have hh := hdr_keep hin hnw hf fun q hq => (hY q hq).1
  have hl : lBlks d' L i = lBlks d L i := lBlks_keep hin hnw hf fun q hq => (hY q hq).1
  have hmem : ∀ j < i, ∀ s, s = 0 ∨ s = 24 → blkR d (lvA L j s) 64 ∈ lBlks d L i := fun j hj s hs =>
    mem_lBlks.mpr ⟨j, hj, hs.imp (fun e => by rw [e]) (fun e => by rw [e])⟩
  refine ⟨fun j hj s hs => ?_, fun j hj => ?_, by rw [hl]; exact h.sep, by rw [hl]; exact h.new⟩
  · have hs' : s = 0 ∨ s = 24 := by simpa using hs
    obtain ⟨hv, hc⟩ := h.vec j hj s hs
    have hhj := hh j hj s hs'
    refine ⟨vec_move hv hhj hk (fun h0 => hlv _ (hmem j hj s hs') ?_) (fun h0 => (hv.own h0).2.2.2.2.2), ?_⟩
    · show blkAt d (lvA L j s) 64 ≠ 0
      unfold blkAt; rw [ite_eq_right h0]; omega
    · rw [capAt_move hhj, hhj.2.2]; exact hc
  · have hb : ∀ s, s = 0 ∨ s = 24 → ∀ q, InRange (ptrAt d (lvA L j s)) (blkAt d (lvA L j s) 64) q →
        d'.get? q = d.get? q := fun s hs q hq => hf q fun hx => (hY q hx).2 ⟨_, hmem j hj s hs, hq⟩
    rw [claimsV_move (h.vec j hj 0 (by simp)).1 (hh j hj 0 (.inl rfl)) (hb 0 (.inl rfl)),
      claimsV_move (h.vec j hj 24 (by simp)).1 (hh j hj 24 (.inr rfl)) (hb 24 (.inr rfl))]
    exact h.val j hj

end

section
variable [XHostV] [AllocModel] {K Kc : Nat} {F : Fns} {m : MachineData}

/-- **What every cut keeps, through writes below the saves, in the registry or to bytes not data memory at the
entry**, RSP back at `G`, the entry's blocks kept in the registry. -/
theorem body_newE (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) {d' : MachineData} {pc : Int64}
    {Y : BitVec 64 → Prop} (hf : SameOutside st.data.dmem d'.dmem Y)
    (hY : ∀ q, Y q → ((W K m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat) ∨ InRange base size q ∨
      m.dmem.get? q = none)
    (hk : Kept m.dmem d'.dmem) (hdf : d'.df = st.data.df) (hsp : rspOf d' = G m)
    (hlv : ∀ q, (m.dmem.get? q).isSome → live d'.dmem q = live st.data.dmem q) : Body K m ⟨d', pc⟩ := by
  obtain ⟨h1, h2, h3, hw, -, hs, -, h8⟩ := geo hpre
  have wG := hpre.stk.wG
  have bnw := AllocModel.base_nw
  have hwn := hpre.stk.wNw
  have hz : ∀ q, InRange base size q → size ≠ 0 := fun q h e => by unfold InRange at h; rw [e] at h; omega
  have aG : ∀ q, InRange base size q → Apart (rspOf m + 8#64) 16 base size := fun q h =>
    sep_ap hpre.wSep (i := 2) (j := 5) (by decide) (by simp [wrL, rawBlks]) (by simp [wrL]) (hz q h)
  unfold Apart at wG aG
  unfold NoWrap at bnw hwn
  have hlo : ∀ q, Y q → (W K m).toNat ≤ q.toNat → q.toNat < (rspOf m).toNat + 24 → q.toNat < (SA m).toNat :=
    fun q hy a b => by
      rcases hY q hy with h | h | h
      · exact h.2
      · have := aG q h
        rw [inRange_iff bnw] at h; omega
      · have : (m.dmem.get? q).isSome := by
          by_cases hq : q.toNat < (rspOf m).toNat + 8
          · have e : q = W K m + BitVec.ofNat 64 (q.toNat - (W K m).toNat) := by
              apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega
            rw [e]; exact hpre.stk.wMap _ (by omega)
          · have e : q = rspOf m + 8#64 + BitVec.ofNat 64 (q.toNat - (rspOf m).toNat - 8) := by
              apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega), h8]; omega
            rw [e]; exact hpre.aMap.1 _ (by omega)
        rw [h] at this; exact absurd this (by decide)
  refine ⟨hsp, hB.saves.keep hf fun p hp i hi hx => ?_, ?_, hdf.trans hB.df, ?_, hk, fun q hq => ?_,
    fun q hq => (hlv q hq).trans (hB.lv q hq)⟩
  · have hp1 : p.1 ≤ 48 := by
      simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have e : (SA m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (rspOf m).toNat - 48 + p.1 + i := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega), hs]
    have := hlo _ hx (by rw [e]; omega) (by rw [e]; omega)
    rw [e, hs] at this
    omega
  · rw [hf.word fun i hi hx => by
      have e : (rspOf m + 8#64 + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + 8 + i := by
        rw [toNat_add_ofNat _ _ (by omega), h8]
      have := hlo _ hx (by rw [e]; omega) (by rw [e]; omega)
      rw [e, hs] at this
      omega]
    exact hB.arg
  · refine (hB.fr.trans hf).mono fun q h => h.elim id fun hx => ?_
    rcases hY q hx with h | h | h
    · refine .inl ⟨(W K m, stack + K + 8), by simp [wrL], ?_⟩
      show InRange (W K m) (stack + K + 8) q
      rw [inRange_iff (by omega)]
      omega
    · exact .inl ⟨(base, size), by simp [wrL], h⟩
    · exact .inr h
  · refine (hf q fun hx => ?_).trans (hB.raw q hq)
    rcases hY q hx with h | h | h
    · exact stk_not_raw hpre h.1 (by omega) hq
    · obtain ⟨r, hr, hin⟩ := hq
      have h0 : r.2 ≠ 0 := fun e => by unfold InRange at hin; rw [e] at hin; omega
      have hA : Apart r.1 r.2 base size := by
        simp only [rawBlks, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact sep_ap hpre.wSep (i := 3) (j := 5) (by decide) (by simp [wrL, rawBlks]) h0 (hz q h)
        · exact sep_ap hpre.wSep (i := 4) (j := 5) (by decide) (by simp [wrL, rawBlks]) h0 (hz q h)
      have hn := raw_nw hpre r hr
      unfold Apart at hA
      unfold NoWrap at hn
      rw [inRange_iff hn] at hin
      rw [inRange_iff bnw] at h
      omega
    · have := raw_some hpre hB hq; rw [hB.raw q hq, h] at this; exact absurd this (by decide)

/-- `body_newE` with the data memory kept from `st`. -/
theorem body_new (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) {d' : MachineData} {pc : Int64}
    {Y : BitVec 64 → Prop} (hf : SameOutside st.data.dmem d'.dmem Y)
    (hY : ∀ q, Y q → ((W K m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat) ∨ InRange base size q ∨
      m.dmem.get? q = none)
    (hk : Kept st.data.dmem d'.dmem) (hdf : d'.df = st.data.df) (hsp : rspOf d' = G m)
    (hlv : ∀ q, (m.dmem.get? q).isSome → live d'.dmem q = live st.data.dmem q) : Body K m ⟨d', pc⟩ :=
  body_newE hpre hB hf hY (hB.ko.trans hk) hdf hsp hlv

/-- **A read-only byte through a walk** in region 0 below the saves is the entry's. -/
theorem ro_lim (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) {d' : DataMem}
    {lim : List (Nat × Nat × Nat)} (hf : SameOutside st.data.dmem d' (InLim m lim))
    (hl : lim.all (fun p => decide (0 ≤ p.2.1) && decide (p.2.2 ≤ 1408)) = true) {r : BitVec 64 × Nat}
    (hr : r ∈ roL m) {i : Nat} (hi : i < r.2) :
    d'.get? (r.1 + BitVec.ofNat 64 i) = m.dmem.get? (r.1 + BitVec.ofNat 64 i) :=
  (hf _ fun hx => not_wr hpre (hpre.roMap r hr).2 (fun w hw h0 => hpre.roSep r hr w hw (by omega) h0) hi
    (r0_win hpre (by have := inLim_le hl hx; omega) (inLim_le hl hx).2)).trans (ro_same hpre hB hr hi)

/-- A word of child `i` through a walk in region 0 below the saves is the entry's. -/
theorem child_word1 (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) {d' : DataMem}
    {lim : List (Nat × Nat × Nat)} (hf : SameOutside st.data.dmem d' (InLim m lim))
    (hl : lim.all (fun p => decide (0 ≤ p.2.1) && decide (p.2.2 ≤ 1408)) = true) {i : Nat} (hi : i < nCh m)
    {o : Nat} (ho : o + 8 ≤ 160) :
    word d' (chA m i + BitVec.ofNat 64 o) = word m.dmem (chA m i + BitVec.ofNat 64 o) :=
  word_congr fun j hj => by
    have h := ro_lim hpre hB hf hl (r := (chP m, 160 * nCh m)) (by simp [roL]) (i := 160 * i + o + j)
      (by dsimp only; omega)
    dsimp only at h
    rwa [chA, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← Nat.add_assoc]

end

end

end X86.Pilot.NodeAggKit
