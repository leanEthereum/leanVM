module

public import X86.Pilot.NodeAggRawX1
public import X86.Pilot.NodeAggWalks
public import X86.Sym.Copy
public import X86.Code.F.Node_aggregate_with_457a6d33
public import X86.Sym

/-!
# `Node::__aggregate_with`: from 311 to 349, what the steps keep

`M311`: the memory at 311 (the frame words, the raw leanXMSS claims' block `P` and its claims, the root, the lists).
`SafeX`: a change's bytes miss it (data memory at the entry in the frame's free bytes below `G`, 120 to 128 or from
928, the registry's, or not data memory); `m311_keep` carries `M311` through one. `ovfS_true`: the layout test of the
leanSPHINCS claims' `64 nS` passes.
-/

namespace X86.Pilot.NodeAggRaw

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd

@[expose] public section

/-! ## The layout test -/

/-- `64 nS` fits the layout (`nS > 2^58 - 1 || (nS << 6) < 0` is false), the count loaded from region 1 at 16. -/
def ovfS : SBool :=
  SBool.cmp .eq .W8
    (.bin .or .W8
      (.bin .merge .W8 (.reg .rcx)
        (.ite (.msb .W64 (.bin .and .W64 (.bin .shl .W64 (.load 1 16 8) (.lit 6))
          (.bin .shl .W64 (.load 1 16 8) (.lit 6)))) (.lit 1) (.lit 0)))
      (.bin .merge .W8 (.reg .rax)
        (.ite ((SBool.cmp .ult .W64 (.load 1 16 8) (.reg .r13)).not.and
          (SBool.cmp .eq .W64 (.load 1 16 8) (.reg .r13)).not) (.lit 1) (.lit 0))))
    (.lit 0)

theorem ovfS_true [Labels] {E : Env} (h : (E.load 1 16 8).toNat < 2 ^ 57)
    (h13 : E.regs .r13 = BitVec.ofNat 64 288230376151711743) : ovfS.eval E = true := by
  generalize hx : E.load 1 16 8 = x at h
  have hm : (low .W64 (BinOp.apply .and .W64 (BinOp.apply .shl .W64 x (BitVec.ofNat 64 6))
      (BinOp.apply .shl .W64 x (BitVec.ofNat 64 6)))).msb = false := by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, sc6, BitVec.msb_eq_decide, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, decide_eq_false_iff_not, Width.bits]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hu : CmpOp.apply .ult .W64 x (BitVec.ofNat 64 288230376151711743) = true := by
    rw [ultN, BitVec.toNat_ofNat]
    exact decide_eq_true (by omega)
  simp only [ovfS, SBool.eval, Sym.eval, hx, hm, h13, hu]
  generalize E.regs .rcx = r
  generalize E.regs .rax = a
  simp only [CmpOp.apply, BinOp.apply, Gf2.low8_replaceLow, Bool.not_true, Bool.false_and]
  decide

section
variable [XHostV] [AllocModel] {F : Fns} {K Kc : Nat} {m : MachineData}

/-! ## The leanSPHINCS raw header -/

theorem nrs_lt (hpre : Pre K Kc F m) : 7804 * nRs m < 2 ^ 63 := by
  have h1 := hpre.vecs.2.1.le
  have h2 := hpre.vecs.2.1.capOk
  unfold nRs
  omega

theorem rs_word (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) {o : Nat} (ho : o + 8 ≤ 24) :
    word st.data.dmem (rsH m + BitVec.ofNat 64 o) = word m.dmem (rsH m + BitVec.ofNat 64 o) :=
  word_congr fun j hj => by
    have h := ro_same hpre hB (r := (rsH m, 24)) (by simp [roL]) (i := o + j) (by dsimp only; omega)
    dsimp only at h
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem rs_n (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) :
    word st.data.dmem (rsH m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (nRs m) := by
  rw [rs_word hpre hB (by omega)]
  unfold nRs PushKit.lenAt
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem rs_p (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) :
    word st.data.dmem (rsH m + BitVec.ofNat 64 8) = PushKit.ptrAt m.dmem (rsH m) :=
  rs_word hpre hB (by omega)

/-! ## Safe changes -/

/-- The frame bytes a step from 311 to 349 may write: below `G`, 120 to 128, from 928. -/
def OkX (m : MachineData) (q : BitVec 64) : Prop :=
  q.toNat < (G m).toNat ∨ ((G m).toNat + 120 ≤ q.toNat ∧ q.toNat < (G m).toNat + 128) ∨
    (G m).toNat + 928 ≤ q.toNat

/-- **A change's bytes**: data memory at the entry and `OkX`, the registry's, or not data memory in `d`. -/
def SafeX (m : MachineData) (d : DataMem) (X : BitVec 64 → Prop) : Prop :=
  ∀ q, X q → ((m.dmem.get? q).isSome ∧ OkX m q) ∨ InRange base size q ∨ d.get? q = none

/-- The same without the frame's bound. -/
def Safe0 (m : MachineData) (d : DataMem) (X : BitVec 64 → Prop) : Prop :=
  ∀ q, X q → (m.dmem.get? q).isSome ∨ InRange base size q ∨ d.get? q = none

omit [XHostV] in
theorem safeX0 {d : DataMem} {X : BitVec 64 → Prop} (h : SafeX m d X) : Safe0 m d X :=
  fun q hx => (h q hx).imp_left And.left

omit [XHostV] in
theorem safeLo0 {d : DataMem} {X : BitVec 64 → Prop} (h : SafeLo m X) : Safe0 m d X :=
  fun q hx => .inl (h q hx).1

theorem fbyteX (hpre : Pre K Kc F m) {d : DataMem} (hk : Kept m.dmem d) {X : BitVec 64 → Prop} (hS : SafeX m d X)
    {o : Nat} (ho : o < 1376) (hok : o < 120 ∨ (128 ≤ o ∧ o < 928)) : ¬X (fa m o) := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hq := fa_nat hpre (o := o) (by omega)
  intro hx
  rcases hS (fa m o) hx with ⟨-, h⟩ | h | h
  · unfold OkX at h; rw [hq] at h; omega
  · obtain ⟨i, hi, e⟩ := base_q h
    exact win_reg hpre (q := fa m o) (by rw [hq]; omega) (by rw [hq]; omega) i hi e
  · have := fr_some hpre hk ho; rw [h] at this; exact absurd this (by decide)

theorem fwordX (hpre : Pre K Kc F m) {d d' : DataMem} (hk : Kept m.dmem d) {X : BitVec 64 → Prop} (hS : SafeX m d X)
    (hf : SameOutside d d' X) {o : Nat} (ho : o + 8 ≤ 1376) (hok : o + 8 ≤ 120 ∨ (128 ≤ o ∧ o + 8 ≤ 928)) :
    word d' (fa m o) = word d (fa m o) :=
  hf.word fun i hi => by rw [fa_add]; exact fbyteX hpre hk hS (by omega) (by omega)

omit [XHostV] in
theorem blk_out0 {d : DataMem} {X : BitVec 64 → Prop} (hS : Safe0 m d X) {p : BitVec 64} {n : Nat}
    (hb : Blk m d p n) {q : BitVec 64} (hx : X q) : ¬InRange p n q := fun hin => by
  rcases hS q hx with h | h | h
  · rw [in_blk (P := fun q => m.dmem.get? q = none) hb.fr hin] at h; exact absurd h (by decide)
  · exact ap_out hb.ag hb.nw AllocModel.base_nw hin h
  · have := in_blk (P := fun q => (d.get? q).isSome) hb.map hin; rw [h] at this; exact absurd this (by decide)

omit [XHostV] in
theorem ls_out0 {d : DataMem} {X : BitVec 64 → Prop} (hS : Safe0 m d X) {L : BitVec 64} {n i : Nat}
    (hl : ListsAt m d L n i) {q : BitVec 64} (hx : X q) : ¬InAny (lBlks d L i) q := fun ⟨r, hr, hin⟩ => by
  have h0 : r.2 ≠ 0 := fun e => by unfold InRange at hin; rw [e] at hin; omega
  obtain ⟨hM, hN, hA, -⟩ := lists_blk hl r hr h0
  rcases hS q hx with h | h | h
  · rw [in_blk (P := fun q => m.dmem.get? q = none) (hl.new r hr) hin] at h; exact absurd h (by decide)
  · exact ap_out hA hN AllocModel.base_nw hin h
  · have := in_blk (P := fun q => (d.get? q).isSome) hM hin; rw [h] at this; exact absurd this (by decide)

omit [XHostV] in
theorem l_out0 {d : DataMem} {X : BitVec 64 → Prop} (hS : Safe0 m d X) {L : BitVec 64}
    (hb : nCh m ≠ 0 → Blk m d L (48 * nCh m)) {q : BitVec 64} (hx : X q) : ¬InRange L (48 * nCh m) q :=
    fun hin => by
  by_cases h0 : nCh m = 0
  · rw [h0, Nat.mul_zero] at hin; unfold InRange at hin; omega
  · exact blk_out0 hS (hb h0) hx hin

omit [XHostV] in
theorem ls_keep0 {d d' : DataMem} {X : BitVec 64 → Prop} (hS : Safe0 m d X) (hf : SameOutside d d' X)
    (hk : Kept d d') (hlv : ∀ q, (d.get? q).isSome → live d' q = live d q) {L : BitVec 64}
    (hl : ListsAt m d L (nCh m) (nCh m)) (hb : nCh m ≠ 0 → Blk m d L (48 * nCh m)) :
    ListsAt m d' L (nCh m) (nCh m) :=
  lists_keep hl (Nat.le_refl _) (l_nw hb) hf hk (fun q hx => ⟨l_out0 hS hb hx, ls_out0 hS hl hx⟩)
    fun r hr h0 => hlv _ (by have := (lists_blk hl r hr h0).1 0 (by omega); rwa [BitVec.add_zero] at this)

omit [XHostV] in
/-- Raw claims through a change that misses their block. -/
theorem raw_keep0 {d d' : DataMem} {X : BitVec 64 → Prop} (hS : Safe0 m d X) (hf : SameOutside d d' X)
    {P src : BitVec 64} {e n : Nat} (hb : n ≠ 0 → Blk m d P (64 * n)) (h : RawAt m d P src e n) :
    RawAt m d' P src e n := fun t ht i hi => by
  have hb' := hb (by omega)
  have hnw := hb'.nw
  unfold NoWrap at hnw
  rw [hf _ fun hx => blk_out0 hS hb' hx (by
    rw [inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
    omega)]
  exact h t ht i hi

/-! ## The memory at 311 -/

/-- The frame words from 311 on. -/
def ws311 (m : MachineData) (L : BitVec 64) : List (Nat × BitVec 64) :=
  (8, L) :: (16, reg m .rcx) :: (32, rxH m) :: (48, rsH m) :: (80, outOf m) :: (304, reg m .rcx) ::
    (320, reg m .rcx) :: ws66 m

/-- **The memory from 311 to 349**: the frame words; the raw leanXMSS claims' block `P`, its claims, apart from the
lists' blocks; the root, the lists. -/
structure M311 (m : MachineData) (d : DataMem) (P : BitVec 64) : Prop where
  ws : WordsAt d (G m) (ws311 m (word d (fa m 312)))
  xblk : nRx m ≠ 0 → Blk m d P (64 * nRx m)
  xraw : RawAt m d P (PushKit.ptrAt m.dmem (rxH m)) 2468 (nRx m)
  xsep : Sep ((P, if nRx m = 0 then 0 else 64 * nRx m) :: (word d (fa m 312), 48 * nCh m) ::
    lBlks d (word d (fa m 312)) (nCh m))
  ne : (d.get? (fa m 6)).getD 0 = if nCh m = 0 then 0 else 1
  da : daFr m d = daRoot m
  ls : ListsAt m d (word d (fa m 312)) (nCh m) (nCh m)
  blk : nCh m ≠ 0 → Blk m d (word d (fa m 312)) (48 * nCh m)

omit [XHostV] in
theorem m311_of {d : MachineData} (h : L311 m d) : M311 m d.dmem (d.regs.get64 .rbp) := by
  have hM := h.mem
  have hv := hM.vblk
  have hs := hM.vsep
  rw [← h.rbp] at hv hs
  refine ⟨hM.ws, hv, by rw [h.rbp]; exact h.raw, ?_, hM.ne, hM.da, hM.ls, hM.blk⟩
  by_cases h0 : nRx m = 0
  · rw [ite_eq_left h0]
    exact List.Pairwise.cons (fun _ _ e => absurd rfl e) hM.ls.sep
  · rw [ite_eq_right h0]; exact hs h0

/-- **`M311` through a safe change.** -/
theorem m311_keep (hpre : Pre K Kc F m) {d d' : DataMem} {P : BitVec 64} (hM : M311 m d P) (hk0 : Kept m.dmem d)
    {X : BitVec 64 → Prop} (hS : SafeX m d X) (hf : SameOutside d d' X) (hk : Kept d d')
    (hlv : ∀ q, (d.get? q).isSome → live d' q = live d q) : M311 m d' P := by
  have h0 := safeX0 hS
  have hL : word d' (fa m 312) = word d (fa m 312) := fwordX hpre hk0 hS hf (by omega) (by omega)
  have hlb : lBlks d' (word d (fa m 312)) (nCh m) = lBlks d (word d (fa m 312)) (nCh m) :=
    lBlks_keep (Nat.le_refl _) (l_nw hM.blk) hf fun q hx => l_out0 h0 hM.blk hx
  refine ⟨?_, fun h => blk_keep (hM.xblk h) hk (hlv _ (blk_some (hM.xblk h) (by omega))),
    raw_keep0 h0 hf hM.xblk hM.xraw, by rw [hL, hlb]; exact hM.xsep, ?_, ?_, ?_, ?_⟩
  · rw [hL]
    intro p hp
    have ho : p.1 + 8 ≤ 120 ∨ (128 ≤ p.1 ∧ p.1 + 8 ≤ 928) := by
      simp only [ws311, ws66, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only; omega)
    exact (fwordX hpre hk0 hS hf (by omega) ho).trans (hM.ws p hp)
  · rw [hf _ (fbyteX hpre hk0 hS (by omega) (by omega))]; exact hM.ne
  · rw [daFr_keep hf fun o ho => fbyteX hpre hk0 hS (by omega) (by omega)]; exact hM.da
  · rw [hL]; exact ls_keep0 h0 hf hk hlv hM.ls hM.blk
  · rw [hL]; exact fun h => blk_keep (hM.blk h) hk (hlv _ (blk_some (hM.blk h) (by omega)))

end

end

end X86.Pilot.NodeAggRaw
