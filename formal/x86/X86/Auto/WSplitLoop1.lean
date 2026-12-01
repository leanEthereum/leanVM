module

public import X86.Auto.WSplitAlloc
public meta import X86.Auto.WSplitWalks
public meta import X86.Sym

/-!
# `split_stack`: the fill loop

The block's elements `(8, 0)` (an empty window) in order. `IL`: at the head with `k` elements done (ghost 24 is `16 k`),
`k < n`. After the loop, `IO`'s level `30` with nothing placed.
-/

namespace X86.Auto.WSplit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Auto.V
  X86.Code.F.Witness_split_stack_7bdb14c1

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- Element `i` of the block at `p`. -/
def pairAt (d : DataMem) (p : BitVec 64) (i : Nat) : BitVec 64 × BitVec 64 :=
  (word d (p + BitVec.ofNat 64 (16 * i)), word d (p + BitVec.ofNat 64 (16 * i + 8)))

/-- The first `k` elements are empty windows. -/
def Filled (d : DataMem) (p : BitVec 64) (k : Nat) : Prop := ∀ i < k, pairAt d p i = (8#64, 0#64)

abbrev kN (g : Nat → BitVec 64) : Nat := (g 24).toNat / 16

/-- The fill loop's head. -/
def IL (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Keep m g ∧ Wr m d ∧ BlkA m d (g 19) ∧ kN g < nOf m ∧ (g 24).toNat = 16 * kN g ∧ Filled d.dmem (g 19) (kN g)

omit [XHostV] [AllocModel] in
theorem evx16 [Labels] (env : Env) (j : Nat) {n : Nat} (hx : (env.vars j).toNat = n) (hn : n < 2 ^ 59) :
    ((x16 (.var j)).eval env).toNat = 16 * n := by
  rw [x16, ev_bin, ev_var, ev_lit, X86.Pilot.EqTableSerial.shlB _ (by decide), BitVec.toNat_ofNat, hx]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- The heap ranges at a cut: the placements, the block. -/
theorem heapAt (hv : PreV m) {c : Cut2H} (hc : c.heap = [pH, bH]) (hK : Keep m g) (d : MachineData) :
    c.H k g d = [(plP m, 16 * nOf m), (g 19, 16 * nOf m)] := by
  have h18 : ((g 18)).toNat = nOf m := by rw [hK.1]; rfl
  have hn := hv.n59
  simp only [Cut2H.H, hc, heapOf, List.map_cons, List.map_nil, pH, bH, ev_var, vars_envAt, hK.2.1]
  rw [evx16 _ 18 (n := nOf m) (by rw [vars_envAt]; exact h18) hn]

omit [XHostV] in
/-- The window, `out`, the registry and the block's fresh bytes absorb a step's writes. -/
theorem Wr.step {d d' : MachineData} (hw : Wr m d) (hk : Kept d.dmem d'.dmem) {X : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem X)
    (hX : ∀ a, X a → m.dmem.get? a = none ∨ InRange base size a ∨ InRange (W 112 m) (stack + 112) a ∨
      InRange (outP m) 24 a) : Wr m d' :=
  ⟨fun a ha => (hs a fun hx => by
    rcases hX a hx with h | h | h | h
    · exact ha (.inr (.inr h))
    · exact ha (.inr (.inl h))
    · exact ha (.inl ⟨_, List.mem_cons_self .., h⟩)
    · exact ha (.inl ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), h⟩)).trans (hw.same a ha),
    hw.kept.trans hk⟩

omit [XHostV] in
/-- The block through a step that misses the registry. -/
theorem BlkA.step {d d' : MachineData} {p : BitVec 64} (hB : BlkA m d p) (hk : Kept d.dmem d'.dmem)
    {X : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem X) (hX : ∀ a, X a → ¬InRange base size a) :
    BlkA m d' p := by
  obtain ⟨hne, ⟨hnw, hnone, hmap, hreg⟩, ⟨hnew, hkeep, hwas⟩, hal⟩ := hB
  have hlive : live d'.dmem = live d.dmem :=
    AllocModel.live_congr fun i hi => hs _ fun hx => hX _ hx (in_off base hi)
  exact ⟨hne, ⟨hnw, hnone, hmap.of_kept hk, hreg⟩, ⟨by rw [hlive]; exact hnew,
    fun q hq => by rw [hlive]; exact hkeep q hq, hwas⟩, hal⟩

omit [XHostV] [AllocModel] in
theorem ofNat_toNat' (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt x.isLt

omit [XHostV] [AllocModel] in
theorem Ts_top (lv : Nat → Nat) (c : Nat) : Ts lv 30 0 c = 0 := by
  induction c with
  | zero => rfl
  | succ c ih =>
    simp only [Ts, ih]
    split <;> omega

/-- Placement `i` is placed once the walk is at level `v`, index `j`. -/
def Proc (lv : Nat → Nat) (v j i : Nat) : Prop := lv i ≤ 30 ∧ (v < lv i ∨ (lv i = v ∧ i < j))

open Classical in
/-- The block's elements at level `v`, index `j`: the windows placed so far, the empty rest. -/
def Cont (m : MachineData) (d : DataMem) (p : BitVec 64) (v j : Nat) : Prop :=
  ∀ i < nOf m, pairAt d p i = if Proc (lvOf m) v j i then winOf (lvOf m) (qP m) (nOf m) i else (8#64, 0#64)

/-- The levels' head: `v` the level next (ghost 28), the running pointer and length (26, 27), the placed windows. -/
def IO (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Keep m g ∧ Wr m d ∧ BlkA m d (g 19) ∧ (g 28).toNat ≤ 30 ∧
    g 26 = qP m + BitVec.ofNat 64 (8 * Ts (lvOf m) (g 28).toNat 0 (nOf m)) ∧
    g 27 = BitVec.ofNat 64 (qL m - Ts (lvOf m) (g 28).toNat 0 (nOf m)) ∧ Cont m d.dmem (g 19) (g 28).toNat 0

omit [XHostV] in
theorem elemNone {d : MachineData} (hB : BlkA m d (g 19)) {kk : Nat} (hk : kk < nOf m) {a : BitVec 64}
    (ha : InRange (g 19 + BitVec.ofNat 64 (16 * kk)) 16 a) : m.dmem.get? a = none := by
  obtain ⟨-, ⟨hnw, hnone, -, -⟩, -, -⟩ := hB
  unfold NoWrap at hnw
  have hlt : (g 19 + BitVec.ofNat 64 (16 * kk)).toNat = (g 19).toNat + 16 * kk := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by omega)] at ha
  obtain ⟨i, hi, rfl⟩ := addr_of_range ha.1 ha.2
  have e : g 19 + BitVec.ofNat 64 (16 * kk) + BitVec.ofNat 64 i = g 19 + BitVec.ofNat 64 (16 * kk + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e]
  exact hnone _ (by omega)

omit [XHostV] [AllocModel] in
theorem mappedAt {d : DataMem} {x a : BitVec 64} {n : Nat} (hm : Mapped d x n) (hnw : NoWrap x n)
    (h : InRange x n a) : (d.get? a).isSome := by
  have h' := (inRange_iff hnw).mp h
  obtain ⟨i, hi, rfl⟩ := addr_of_range h'.1 h'.2
  exact hm i hi

omit [XHostV] in
/-- The block's bytes are not data memory at the entry. -/
theorem blkNone {d : MachineData} {p : BitVec 64} (hB : BlkA m d p) {a : BitVec 64} (h : InRange p (16 * nOf m) a) :
    m.dmem.get? a = none := by
  obtain ⟨-, ⟨hnw, hnone, -, -⟩, -, -⟩ := hB
  have h' := (inRange_iff hnw).mp h
  obtain ⟨i, hi, rfl⟩ := addr_of_range h'.1 h'.2
  exact hnone i hi

omit [XHostV] [AllocModel] in
theorem word_same {d d' : DataMem} {a : BitVec 64}
    (h : ∀ i < 8, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    word d' a = word d a := word_congr h

/-- **A fill turn's memory**: the element's two words stored, the rest of the block as it was, the window, `out` and
the registry as `Wr` and `BlkA` say. -/
theorem leaf1 (hv : PreV m) {P : (Nat → BitVec 64) → MachineData → Prop} {st st' : MachineState} {S : SState}
    (hC : At2H k m 80 (Ow m) cC P g st) (hm : Match (cC.envAt k g st.data) S st'.data)
    (hwr : wrOkR 80 [(2, 0, 16)] S = true) (hr2 : cC.rs[2]? = some (25, 16)) (hw0 : loadSym S.mem 2 0 8 = .lit 8)
    (hw8 : loadSym S.mem 2 8 8 = .lit 0) (hW : Wr m st.data) (hB : BlkA m st.data (g 19)) (hk : kN g < nOf m)
    (h24 : (g 24).toNat = 16 * kN g) (hg25 : g 25 = g 19 + g 24) (hF : Filled st.data.dmem (g 19) (kN g)) :
    Wr m st'.data ∧ BlkA m st'.data (g 19) ∧ Filled st'.data.dmem (g 19) (kN g + 1) := by
  have hcells := At2H.leafCells hC rfl hm hwr
  have hkept : Kept st.data.dmem st'.data.dmem := hm.kept hC.wf
  have e25 : cellsOf cC g [(2, 0, 16)] = [(g 25 + BitVec.ofNat 64 0, 16 - 0)] := by
    simp only [cellsOf, List.filterMap_cons, hr2, Option.map_some, List.filterMap_nil]
  rw [e25] at hcells
  have hsp := hv.sp
  have hrl := (rspOf m).isLt
  have hB0 := hB
  obtain ⟨-, ⟨hnw, hnone, hmap, hreg⟩, -, -⟩ := hB
  have hnw' := hnw
  unfold NoWrap at hnw'
  have hn := hv.cell0.2.1
  unfold NoWrap at hn
  have hWm : (W 112 m).toNat = (rspOf m).toNat - (stack + 112) := toNat_below hsp
  have hFb : (fb m 80).toNat = (rspOf m).toNat - 80 := toNat_below (by omega)
  have hg : g 25 = g 19 + BitVec.ofNat 64 (16 * kN g) := by
    rw [hg25]; congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, h24]
    omega
  have hfrW : ∀ a, InRange (fb m 80) 80 a → InRange (W 112 m) (stack + 112) a := fun a h => by
    rw [inRange_iff (by omega)] at h
    rw [inRange_iff (by omega)]
    omega
  have hel : ∀ a, InRange (g 25 + BitVec.ofNat 64 0) (16 - 0) a →
      InRange (g 19 + BitVec.ofNat 64 (16 * kN g)) 16 a := by
    intro a h
    rw [hg] at h
    simpa using h
  have hblk : ∀ a, InRange (g 19 + BitVec.ofNat 64 (16 * kN g)) 16 a → InRange (g 19) (16 * nOf m) a := fun a h => by
    have hlt : (g 19 + BitVec.ofNat 64 (16 * kN g)).toNat = (g 19).toNat + 16 * kN g := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by omega)] at h
    rw [inRange_iff (by omega)]
    omega
  refine ⟨Wr.step hW hkept hcells fun a ⟨c, hc, h⟩ => ?_, BlkA.step hB0 hkept hcells fun a ⟨c, hc, h⟩ => ?_, ?_⟩
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact .inr (.inr (.inl (hfrW a h)))
    · rw [List.mem_singleton.mp hc] at h
      exact .inl (elemNone hB0 hk (hel a h))
  · intro hr
    rcases List.mem_cons.mp hc with rfl | hc
    · exact not_in_apart hv.cell0.2.1 AllocModel.base_nw hv.cell0.2.2 (InRange.mono (hfrW a h) (by omega)) hr
    · rw [List.mem_singleton.mp hc] at h
      exact not_in_apart hnw AllocModel.base_nw hreg (hblk a (hel a h)) hr
  · have hw0' : word st'.data.dmem (g 25 + BitVec.ofNat 64 0) = BitVec.ofNat 64 8 := by
      have := At2H.leafWord hC hm hr2 (o := 0) (by omega) hw0
      rw [ev_lit] at this
      simpa using this
    have hw8' : word st'.data.dmem (g 25 + BitVec.ofNat 64 8) = 0#64 := by
      have := At2H.leafWord hC hm hr2 (o := 8) (by omega) hw8
      rw [ev_lit] at this
      simpa using this
    intro i hi
    by_cases hi' : i < kN g
    · have hs : ∀ j < 16, st'.data.dmem.get? (g 19 + BitVec.ofNat 64 (16 * i + j)) =
          st.data.dmem.get? (g 19 + BitVec.ofNat 64 (16 * i + j)) := fun j hj => by
        have hlt : (g 19 + BitVec.ofNat 64 (16 * i + j)).toNat = (g 19).toNat + (16 * i + j) :=
          toNat_add_ofNat _ _ (by omega)
        refine hcells _ fun ⟨c, hc, h⟩ => ?_
        have hin : InRange (g 19) (16 * nOf m) (g 19 + BitVec.ofNat 64 (16 * i + j)) := by
          rw [inRange_iff (by omega)]; omega
        rcases List.mem_cons.mp hc with rfl | hc
        · have := mappedAt hv.cell0.1 hv.cell0.2.1 (InRange.mono (hfrW _ h) (by omega))
          rw [blkNone hB0 hin] at this
          cases this
        · rw [List.mem_singleton.mp hc] at h
          have h2 := hel _ h
          have hlt2 : (g 19 + BitVec.ofNat 64 (16 * kN g)).toNat = (g 19).toNat + 16 * kN g :=
            toNat_add_ofNat _ _ (by omega)
          rw [inRange_iff (by omega)] at h2
          omega
      have e1 : ∀ o, o ≤ 8 → word st'.data.dmem (g 19 + BitVec.ofNat 64 (16 * i + o)) =
          word st.data.dmem (g 19 + BitVec.ofNat 64 (16 * i + o)) := fun o ho =>
        word_same fun j hj => by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          have := hs (o + j) (by omega)
          rw [show 16 * i + (o + j) = 16 * i + o + j by omega] at this
          exact this
      have := hF i hi'
      unfold pairAt at this ⊢
      have e0 := e1 0 (by omega)
      have e8 := e1 8 (by omega)
      simp only [Nat.add_zero] at e0
      rw [e0, e8]
      exact this
    · have hik : i = kN g := by omega
      subst hik
      unfold pairAt
      rw [show g 19 + BitVec.ofNat 64 (16 * kN g + 8) = g 25 + BitVec.ofNat 64 8 by
        rw [hg, BitVec.add_assoc, ← BitVec.ofNat_add]]
      rw [show g 19 + BitVec.ofNat 64 (16 * kN g) = g 25 + BitVec.ofNat 64 0 by rw [hg, BitVec.add_zero]]
      rw [hw0', hw8']

/-- **A fill turn**: the element carved, `(8, 0)` stored; the next turn or the levels. -/
theorem loop1 (hp : Placed code k) (hv : PreV m) (hL : At2H k m 80 (Ow m) cL (IL m) g st) :
    Eventually (stepX) (fun st' => (∃ g', At2H k m 80 (Ow m) cL (IL m) g' st' ∧ kN g' = kN g + 1) ∨
      ∃ g', At2H k m 80 (Ow m) cO (IO m) g' st') st := by
  obtain ⟨hK, hW, hB, hk, h24, hF⟩ := id hL.p
  have hn59 := hv.n59
  have hG : carveG cL cC 25 xC (cL.envAt k g st.data) 25 = g 19 + g 24 := by
    auto_ghosts
  have hC := At2H.carveH hL 25 16 1 xC (B := cC) (P' := IL m) caOk (by rw [heapAt hv rfl hK]; rfl)
    (by
      rw [hG]
      have hnw := hB.2.1.1
      unfold NoWrap at hnw
      unfold Within
      dsimp only
      rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      omega)
    (by unfold IL Keep BlkA kN; auto_ghosts; exact ⟨hK, hW, hB, hk, h24, hF⟩)
  obtain ⟨hK1, hW1, hB1, hk1, h241, hF1⟩ := id hC.p
  have hg25 : carveG cL cC 25 xC (cL.envAt k g st.data) 25 = carveG cL cC 25 xC (cL.envAt k g st.data) 19 +
      carveG cL cC 25 xC (cL.envAt k g st.data) 24 := by
    auto_ghosts
  refine hC.walk hp wC (by walk_ret) ?_
  have hn18 : (g 18).toNat = nOf m := by rw [hK.1]; rfl
  have hadd : (16#64 + g 24).toNat = (g 24).toNat + 16 := by
    rw [BitVec.toNat_add]
    have : (16#64).toNat = 16 := rfl
    rw [this]
    have h1 := (g 24).isLt
    omega
  have hmul : (g 18 * 16#64).toNat = 16 * nOf m := by
    rw [BitVec.toNat_mul]
    have : (16#64).toNat = 16 := rfl
    rw [this, hn18]
    omega
  have e30 : (30#64).toNat = 30 := rfl
  auto_leaves (fail "no ret") (cut_to [
    cL => (auto_toH hC cL (IL m) [IL, Keep, BlkA, kN, hadd] pre (
      have hl := leaf1 hv hC hm (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        hW1 hB1 hk1 h241 hg25 hF1
      obtain ⟨hl1, hl2, hl3⟩ := hl)),
    cO => (auto_toH hC cO (IO m) [IO, Keep, BlkA, kN, hadd] pre (
      have hl := leaf1 hv hC hm (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
        hW1 hB1 hk1 h241 hg25 hF1
      obtain ⟨hl1, hl2, hl3⟩ := hl))]) (fail "no call")
  all_goals first
    | exact hl2.2.1
    | exact hl2.2.2.1
    | (have e : ((g 24).toNat + 16) / 16 = (g 24).toNat / 16 + 1 := by omega
       rw [e]; exact hl3)
    | (rw [e30, Ts_top, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hK1.2.2.1)
    | (rw [e30, Ts_top, Nat.sub_zero, hK1.2.2.2]; unfold qL; exact (ofNat_toNat' _).symm)
    | (intro i hi
       have hn := congrArg BitVec.toNat hc
       rw [hmul, hadd] at hn
       have hlt : i < (g 24).toNat / 16 + 1 := by omega
       have hf : ¬Proc (lvOf m) 30 0 i := by unfold Proc; omega
       simp only [e30, hf, ↓reduceIte]
       exact hl3 i hlt)

end

end

end X86.Auto.WSplit
