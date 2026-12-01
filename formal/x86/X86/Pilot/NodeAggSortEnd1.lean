module

public import X86.Pilot.NodeAggSort1
public import X86.Pilot.NodeAggWalksSort
public import X86.Code.F.Node_aggregate_with_457a6d33
public import X86.Sym
public import X86.Pilot.NodeAggStepLists4

/-!
# `Node::__aggregate_with`: past the sort check, what the steps to 273 keep

`M174`: the memory facts at 174 past the last child. `Safe`: a change's bytes miss them (data memory at the entry in
the frame's free words, the registry's, or not data memory before); `m174_keep` carries `M174` through one.
`ovf_false`: the overflow test of `64 nX` fails.
-/

namespace X86.Pilot.NodeAggSortEnd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists

@[expose] public section

/-! ## The overflow test -/

/-- `64 nX` overflows `isize` (`nX >> 58 != 0 || (nX << 6) < 0`), the count loaded from region 1 at 16. -/
def ovf : SBool :=
  (SBool.cmp .eq .W8
    (.bin .or .W8
      (.bin .merge .W8 (.reg .rdx)
        (.ite (.msb .W64 (.bin .and .W64 (.bin .shl .W64 (.load 1 16 8) (.lit 6))
          (.bin .shl .W64 (.load 1 16 8) (.lit 6)))) (.lit 1) (.lit 0)))
      (.bin .merge .W8 (.bin .shr .W64 (.load 1 16 8) (.lit 58))
        (.ite (SBool.cmp .eq .W64 (.bin .shr .W64 (.load 1 16 8) (.lit 58)) (.lit 0)).not (.lit 1) (.lit 0))))
    (.lit 0)).not

theorem sc6 : shiftCount .W64 (BitVec.ofNat 64 6) = 6 := by decide
theorem sc58 : shiftCount .W64 (BitVec.ofNat 64 58) = 58 := by decide

theorem ovf_false [Labels] {E : Env} (h : (E.load 1 16 8).toNat < 2 ^ 57) : ovf.eval E = false := by
  generalize hx : E.load 1 16 8 = x at h
  have hs : BinOp.apply .shr .W64 x (BitVec.ofNat 64 58) = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, sc58]
    rw [show x.ushiftRight 58 = x >>> 58 from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    show _ = 0
    omega
  have hm : (low .W64 (BinOp.apply .and .W64 (BinOp.apply .shl .W64 x (BitVec.ofNat 64 6))
      (BinOp.apply .shl .W64 x (BitVec.ofNat 64 6)))).msb = false := by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, sc6, BitVec.msb_eq_decide, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, decide_eq_false_iff_not, Width.bits]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [ovf, SBool.eval, Sym.eval, hx, hs, hm]
  generalize E.regs .rdx = r
  simp only [CmpOp.apply, BinOp.apply, Gf2.low8_replaceLow]
  decide

section
variable [XHostV] [AllocModel] {F : Fns} {K Kc : Nat} {m : MachineData}

/-! ## The memory at 174 past the last child -/

/-- The words the steps from 174 to 273 keep: the lists' vector, the entry's. -/
def ws174 (m : MachineData) (L : BitVec 64) : List (Nat × BitVec 64) :=
  (8, L) :: (16, reg m .rcx) :: (304, reg m .rcx) :: (320, reg m .rcx) :: ws66 m

/-- **The memory past the sort check**: the words, the flag, the root, the lists and their block. -/
structure M174 (m : MachineData) (d : DataMem) : Prop where
  ws : WordsAt d (G m) (ws174 m (word d (fa m 312)))
  ne : (d.get? (fa m 6)).getD 0 = if nCh m = 0 then 0 else 1
  da : daFr m d = daRoot m
  ls : ListsAt m d (word d (fa m 312)) (nCh m) (nCh m)
  blk : nCh m ≠ 0 → Blk m d (word d (fa m 312)) (48 * nCh m)

/-- The frame bytes a step to 273 may write: below `G`, 32 to 40, 48 to 56, 80 to 88, from 928. -/
def OkW (m : MachineData) (q : BitVec 64) : Prop :=
  q.toNat < (G m).toNat ∨ ((G m).toNat + 32 ≤ q.toNat ∧ q.toNat < (G m).toNat + 40) ∨
    ((G m).toNat + 48 ≤ q.toNat ∧ q.toNat < (G m).toNat + 56) ∨
    ((G m).toNat + 80 ≤ q.toNat ∧ q.toNat < (G m).toNat + 88) ∨ (G m).toNat + 928 ≤ q.toNat

/-- **A change's bytes**: data memory at the entry and `OkW`, the registry's, or not data memory in `d`. -/
def Safe (m : MachineData) (d : DataMem) (X : BitVec 64 → Prop) : Prop :=
  ∀ q, X q → ((m.dmem.get? q).isSome ∧ OkW m q) ∨ InRange base size q ∨ d.get? q = none

/-- A change below `G` in data memory at the entry. -/
def SafeLo (m : MachineData) (X : BitVec 64 → Prop) : Prop :=
  ∀ q, X q → (m.dmem.get? q).isSome ∧ q.toNat < (G m).toNat

omit [XHostV] in
theorem safe_lo {d : DataMem} {X : BitVec 64 → Prop} (h : SafeLo m X) : Safe m d X :=
  fun q hx => .inl ⟨(h q hx).1, .inl (h q hx).2⟩

theorem nrx_lt (hpre : Pre K Kc F m) : 64 * nRx m < 2 ^ 63 := by
  have h1 := hpre.vecs.1.le
  have h2 := hpre.vecs.1.capOk
  unfold nRx
  omega

/-- A frame byte at a cut is data memory. -/
theorem fr_some (hpre : Pre K Kc F m) {d : DataMem} (hk : Kept m.dmem d) {o : Nat} (ho : o < 1376) :
    (d.get? (fa m o)).isSome := by
  have := (r0_map hpre hk).1 (o + 32) (by omega)
  rwa [r0_fa] at this

omit [XHostV] in
theorem base_q {q : BitVec 64} (h : InRange base size q) : ∃ i < size, base + BitVec.ofNat 64 i = q :=
  ⟨_, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

/-- A frame byte the sort's results hold misses a safe change. -/
theorem fbyte (hpre : Pre K Kc F m) {d : DataMem} (hk : Kept m.dmem d) {X : BitVec 64 → Prop} (hS : Safe m d X)
    {o : Nat} (ho : o < 1376) (hok : o < 32 ∨ (40 ≤ o ∧ o < 48) ∨ (56 ≤ o ∧ o < 80) ∨ (88 ≤ o ∧ o < 928)) :
    ¬X (fa m o) := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hq := fa_nat hpre (o := o) (by omega)
  intro hx
  rcases hS (fa m o) hx with ⟨-, h⟩ | h | h
  · unfold OkW at h; rw [hq] at h; omega
  · obtain ⟨i, hi, e⟩ := base_q h
    exact win_reg hpre (q := fa m o) (by rw [hq]; omega) (by rw [hq]; omega) i hi e
  · have := fr_some hpre hk ho; rw [h] at this; exact absurd this (by decide)

theorem fword (hpre : Pre K Kc F m) {d d' : DataMem} (hk : Kept m.dmem d) {X : BitVec 64 → Prop} (hS : Safe m d X)
    (hf : SameOutside d d' X) {o : Nat} (ho : o + 8 ≤ 1376)
    (hok : o + 8 ≤ 32 ∨ (40 ≤ o ∧ o + 8 ≤ 48) ∨ (56 ≤ o ∧ o + 8 ≤ 80) ∨ (88 ≤ o ∧ o + 8 ≤ 928)) :
    word d' (fa m o) = word d (fa m o) :=
  hf.word fun i hi => by rw [fa_add]; exact fbyte hpre hk hS (by omega) (by omega)

theorem fbyteLo (hpre : Pre K Kc F m) {X : BitVec 64 → Prop} (hS : SafeLo m X) {o : Nat} (ho : o < 1376) :
    ¬X (fa m o) := fun hx => by
  have := (hS _ hx).2
  rw [fa_nat hpre (by omega)] at this
  omega

theorem fwordLo (hpre : Pre K Kc F m) {d d' : DataMem} {X : BitVec 64 → Prop} (hS : SafeLo m X)
    (hf : SameOutside d d' X) {o : Nat} (ho : o + 8 ≤ 1376) : word d' (fa m o) = word d (fa m o) :=
  hf.word fun i hi => by rw [fa_add]; exact fbyteLo hpre hS (by omega)

/-! ## The blocks through a safe change -/

omit [XHostV] in
theorem blk_out {d : DataMem} {X : BitVec 64 → Prop} (hS : Safe m d X) {p : BitVec 64} {n : Nat}
    (hb : Blk m d p n) {q : BitVec 64} (hx : X q) : ¬InRange p n q := fun hin => by
  rcases hS q hx with ⟨h, -⟩ | h | h
  · rw [in_blk (P := fun q => m.dmem.get? q = none) hb.fr hin] at h; exact absurd h (by decide)
  · have a := hb.ag
    have b := hb.nw
    have c := (base_nw : NoWrap base size)
    unfold Apart at a
    unfold NoWrap at b c
    rw [inRange_iff b] at hin
    rw [inRange_iff c] at h
    omega
  · have := in_blk (P := fun q => (d.get? q).isSome) hb.map hin; rw [h] at this; exact absurd this (by decide)

omit [XHostV] in
theorem ls_out {d : DataMem} {X : BitVec 64 → Prop} (hS : Safe m d X) {L : BitVec 64} {n i : Nat}
    (hl : ListsAt m d L n i) {q : BitVec 64} (hx : X q) : ¬InAny (lBlks d L i) q := fun ⟨r, hr, hin⟩ => by
  have h0 : r.2 ≠ 0 := fun e => by unfold InRange at hin; rw [e] at hin; omega
  obtain ⟨hM, hN, hA, -⟩ := lists_blk hl r hr h0
  rcases hS q hx with ⟨h, -⟩ | h | h
  · rw [in_blk (P := fun q => m.dmem.get? q = none) (hl.new r hr) hin] at h; exact absurd h (by decide)
  · have c := (base_nw : NoWrap base size)
    unfold Apart at hA
    unfold NoWrap at hN c
    rw [inRange_iff hN] at hin
    rw [inRange_iff c] at h
    omega
  · have := in_blk (P := fun q => (d.get? q).isSome) hM hin; rw [h] at this; exact absurd this (by decide)

omit [XHostV] in
theorem blk_keep {d d' : DataMem} {p : BitVec 64} {n : Nat} (h : Blk m d p n) (hk : Kept d d')
    (hl : live d' p = live d p) : Blk m d' p n :=
  ⟨h.nz, hl.trans h.live, h.map.of_kept hk, h.nw, h.ag, h.fr⟩

omit [XHostV] in
theorem blk_some {d : DataMem} {p : BitVec 64} {n : Nat} (h : Blk m d p n) (h0 : n ≠ 0) : (d.get? p).isSome := by
  have := h.map 0 (by omega)
  rwa [BitVec.add_zero] at this

omit [XHostV] in
theorem ls_keep {d d' : DataMem} {X : BitVec 64 → Prop} (hS : Safe m d X) (hf : SameOutside d d' X)
    (hk : Kept d d') (hlv : ∀ q, (d.get? q).isSome → live d' q = live d q) {L : BitVec 64}
    (hl : ListsAt m d L (nCh m) (nCh m)) (hb : nCh m ≠ 0 → Blk m d L (48 * nCh m)) :
    ListsAt m d' L (nCh m) (nCh m) := by
  have hnw : NoWrap L (48 * nCh m) := by
    by_cases h0 : nCh m = 0
    · rw [h0, Nat.mul_zero]; unfold NoWrap; have := L.isLt; omega
    · exact (hb h0).nw
  refine lists_keep hl (Nat.le_refl _) hnw hf hk (fun q hx => ⟨fun hin => ?_, ls_out hS hl hx⟩)
    fun r hr h0 => hlv _ ?_
  · by_cases h0 : nCh m = 0
    · rw [h0, Nat.mul_zero] at hin; unfold InRange at hin; omega
    · exact blk_out hS (hb h0) hx hin
  · have := (lists_blk hl r hr h0).1 0 (by omega)
    rwa [BitVec.add_zero] at this

/-- **`M174` through a safe change.** -/
theorem m174_keep (hpre : Pre K Kc F m) {d d' : DataMem} (hM : M174 m d) (hk0 : Kept m.dmem d)
    {X : BitVec 64 → Prop} (hS : Safe m d X) (hf : SameOutside d d' X) (hk : Kept d d')
    (hlv : ∀ q, (d.get? q).isSome → live d' q = live d q) : M174 m d' := by
  have hL : word d' (fa m 312) = word d (fa m 312) := fword hpre hk0 hS hf (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hL]
    intro p hp
    have ho : p.1 + 8 ≤ 1376 ∧ (p.1 + 8 ≤ 32 ∨ (40 ≤ p.1 ∧ p.1 + 8 ≤ 48) ∨ (56 ≤ p.1 ∧ p.1 + 8 ≤ 80) ∨
        (88 ≤ p.1 ∧ p.1 + 8 ≤ 928)) := by
      simp only [ws174, ws66, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)
    exact (fword hpre hk0 hS hf ho.1 ho.2).trans (hM.ws p hp)
  · rw [hf _ (fbyte hpre hk0 hS (by omega) (by omega))]; exact hM.ne
  · rw [daFr_keep hf fun o ho => fbyte hpre hk0 hS (by omega) (by omega)]; exact hM.da
  · rw [hL]; exact ls_keep hS hf hk hlv hM.ls hM.blk
  · rw [hL]; exact fun h0 => blk_keep (hM.blk h0) hk (hlv _ (blk_some (hM.blk h0) (by omega)))

end

end

end X86.Pilot.NodeAggSortEnd
