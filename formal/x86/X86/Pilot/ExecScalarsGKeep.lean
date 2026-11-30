module

public import X86.Pilot.ExecScalarsGSpec
public import X86.Pilot.ExecScalarsMemAt
public import X86.Pilot.ExecScalarsLiveKit

/-!
# `cpu::execute::execute_scalars`: `Body` through a `GPow` callee

`keep_g`: from a `GPow` callee's effect (`GEff`, writing also within the scratch bytes), `Body` and the decoded
structures after it, the `GPow` the effect's. The other blocks (`nonG`) and the frame bytes outside the `GPow`'s header
and the scratch are kept, their registry entries too; the `GPow`'s new blocks are apart from them (each byte an old
`GPow` byte or fresh) and from the window. `gCallAt_of`: a `GPow` callee's entry facts from `Body`.
-/

namespace X86.Pilot.ExecScalarsGKeep

open X86 X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsCongr
open X86.Pilot.ExecScalarsKeep X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemKeep X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsGSpec X86.Pilot.ExecScalarsLiveKit

@[expose] public section

variable [AllocModel]

/-- The blocks the loop owns besides the `GPow`'s. -/
def nonG (d : DataMem) (F : BitVec 64) (n : Nat) : List (BitVec 64 × Nat) :=
  memBlocks d (at' F 272) ++ ([vblk d (at' F 912) 8, vblk d (at' F 880) 4, (word d F, 16 * n)] ++
    (List.range 6).map (fun t => vblk d (at' F (736 + 24 * t)) 4))

omit [AllocModel] in
theorem blocks_split {S : Sem} (GR : GRep S) (d : DataMem) (F : BitVec 64) (n : Nat) :
    blocks GR d F n = nonG d F n ++ GR.blk d (at' F 640) := by
  unfold blocks othBlocks nonG
  simp only [List.append_assoc]

section
variable (d : DataMem) (F : BitVec 64) (n : Nat)

omit [AllocModel] in
theorem ng_M {b : BitVec 64 × Nat} (h : b ∈ memBlocks d (at' F 272)) : b ∈ nonG d F n := List.mem_append_left _ h

omit [AllocModel] in
theorem ng_O {b : BitVec 64 × Nat} (h : b ∈ [vblk d (at' F 912) 8, vblk d (at' F 880) 4, (word d F, 16 * n)]) :
    b ∈ nonG d F n :=
  List.mem_append_right _ (List.mem_append_left _ h)

omit [AllocModel] in
theorem ng_row {t : Nat} (ht : t < 6) : vblk d (at' F (736 + 24 * t)) 4 ∈ nonG d F n :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩))

omit [AllocModel] in
theorem ng_arr : vblk d (at' F 272) 24 ∈ nonG d F n := ng_M d F n (List.mem_append_right _ (by simp))

omit [AllocModel] in
theorem ng_page {j : Nat} (hj : j < lenAt d (at' F 272)) : (pptr d (at' F 272) j, 1572864) ∈ nonG d F n :=
  ng_M d F n (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))

omit [AllocModel] in
theorem ng_M5 {b : BitVec 64 × Nat}
    (h : b ∈ [vblk d (at' F 272) 24, (GPowX.mP d (at' (at' F 272) 24), 24 * GPowX.mN d (at' (at' F 272) 24)),
      vblk d (at' (at' F 272) 56) 8, vblk d (at' (at' F 272) 80) 8, vblk d (at' (at' F 272) 104) 4]) :
    b ∈ nonG d F n :=
  ng_M d F n (List.mem_append_right _ h)

end

/-- The bytes a `GPow` callee may change: its header, its blocks, the scratch, fresh bytes, the registry. -/
def XG {S : Sem} (GR : GRep S) (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  InRange (at' (Fr m) 640) 88 q ∨ InG GR d (at' (Fr m) 640) q ∨ Scr m q ∨ d.get? q = none ∨ InRange base size q

section
variable {S : Sem} {GR : GRep S} {m : MachineData} {st st' : MachineState} {gw : S.G}
  (bd : Body GR m st) (he : GEff GR st.data.dmem st'.data.dmem (at' (Fr m) 640) (Scr m) gw)
include bd

/-- A byte of an old `GPow` block was not the entry's data memory. -/
theorem inG_fresh {q : BitVec 64} (h : InG GR st.data.dmem (at' (Fr m) 640) q) : m.dmem.get? q = none := by
  obtain ⟨b, hb, hin⟩ := h
  obtain ⟨hk, he⟩ := inRange_eq hin
  rw [← he]
  exact bd.rep.fresh b (mem_g GR _ _ _ hb) _ hk

theorem ghdr_win {q : BitVec 64} (h : InRange (at' (Fr m) 640) 88 q) : InRange (Wn m) nWn q := by
  have hs := bd.stk
  have hF := fr_nw hs
  have e1 := fr_nat hs
  have e2 := wn_nat hs
  have hsp := hs.sp
  have hW := (win_facts hs).1
  unfold at' at h
  rw [inRange_add_iff (by omega)] at h
  unfold NoWrap at hW
  rw [X86.Sym.inRange_iff hW]
  unfold nWn
  omega

/-- A frame byte outside the `GPow`'s header and the scratch is no byte the callee may change. -/
theorem fr_notX {o n i : Nat} (hon : o + n ≤ 1744) (hav : avoid o n = true) (hh : o + n ≤ 640 ∨ 728 ≤ o)
    (hi : i < n) : ¬XG GR m st.data.dmem (at' (Fr m) o + BitVec.ofNat 64 i) := by
  have hs := bd.stk
  have hq := fr_win hs hon hi
  rintro (h | h | h | h | h)
  · exact fr_apart hs hon (by decide) (by omega) hi h
  · have := win_some bd hq
    rw [inG_fresh bd h] at this
    exact absurd this (by decide)
  · exact fr_out hs hon hav hi h
  · have := bd.cf.kept _ (win_some bd hq)
    rw [h] at this
    exact absurd this (by decide)
  · exact win_notBase hs hq h

/-- A byte of another block is no byte the callee may change. -/
theorem non_notX {o : BitVec 64 × Nat} (ho : o ∈ nonG st.data.dmem (Fr m) (ctx m).nops) {i : Nat} (hi : i < o.2) :
    ¬XG GR m st.data.dmem (o.1 + BitVec.ofNat 64 i) := by
  have hs := bd.stk
  have hr := bd.rep
  have hoB : o ∈ blocks GR st.data.dmem (Fr m) (ctx m).nops := by
    rw [blocks_split]; exact List.mem_append_left _ ho
  have ho0 : o.2 ≠ 0 := by omega
  have hf := hr.fresh o hoB i hi
  rintro (h | h | h | h | h)
  · have := win_some bd (ghdr_win bd h)
    rw [hf] at this
    exact absurd this (by decide)
  · obtain ⟨b, hb, hin⟩ := h
    have hap := hr.apart
    rw [blocks_split] at hap
    have hb0 : b.2 ≠ 0 := fun h0 => by unfold InRange at hin; omega
    have hbB : b ∈ blocks GR st.data.dmem (Fr m) (ctx m).nops := mem_g GR _ _ _ hb
    exact not_inRange_of_apart ((List.pairwise_append.mp hap).2.2 o ho b hb ho0 hb0) (hr.own o hoB ho0).2
      (hr.own b hbB hb0).2 hi hin
  · exact blk_out hs hr hoB hi h
  · have := (hr.own o hoB ho0).1 i hi
    rw [h] at this
    exact absurd this (by decide)
  · exact not_inRange_of_apart (hr.gh o hoB ho0) (hr.own o hoB ho0).2 base_nw hi h

include he

theorem fr_agreeG {o n : Nat} (hon : o + n ≤ 1744) (hav : avoid o n = true) (hh : o + n ≤ 640 ∨ 728 ≤ o) :
    Agree st.data.dmem st'.data.dmem (at' (Fr m) o) n := fun _ hi => he.same _ (fr_notX bd hon hav hh hi)

theorem non_agree {o : BitVec 64 × Nat} (ho : o ∈ nonG st.data.dmem (Fr m) (ctx m).nops) :
    Agree st.data.dmem st'.data.dmem o.1 o.2 := fun _ hi => he.same _ (non_notX bd ho hi)

theorem non_live {o : BitVec 64 × Nat} (ho : o ∈ nonG st.data.dmem (Fr m) (ctx m).nops) (h0 : o.2 ≠ 0)
    (hl : live st.data.dmem o.1 = some o.2) : live st'.data.dmem o.1 = live st.data.dmem o.1 := by
  have hoB : o ∈ blocks GR st.data.dmem (Fr m) (ctx m).nops := by
    rw [blocks_split]; exact List.mem_append_left _ ho
  rw [he.live _ _ (Nat.pos_of_ne_zero h0) hl (bd.rep.own o hoB h0).1 fun i hi hin =>
    non_notX bd ho hi (.inr (.inl hin)), hl]

/-- A vector among the other blocks through the effect. -/
theorem vec_g {v : BitVec 64} {e : Nat} (he0 : 0 < e) (hv : VecAt st.data.dmem v e) (hA : Agree st.data.dmem
    st'.data.dmem v 24) (hb : vblk st.data.dmem v e ∈ nonG st.data.dmem (Fr m) (ctx m).nops) :
    VecAt st'.data.dmem v e := by
  have hblk : capAt st.data.dmem v ≠ 0 → (vblk st.data.dmem v e).2 = capAt st.data.dmem v * e := fun h0 => by
    show blkAt _ _ _ = _
    unfold blkAt
    simp only [h0, ↓reduceIte]
  refine vecAt_keepL hv hA (fun h0 => by have := non_agree bd he hb; rwa [hblk h0] at this) fun h0 => ?_
  have h := non_live bd he hb (by rw [hblk h0]; exact Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero h0) he0))
    (by rw [hblk h0]; exact (hv.own h0).2.1)
  exact h

theorem pages_g : PagesAt st'.data.dmem (at' (Fr m) 272) ∧
    ptrAt st'.data.dmem (at' (Fr m) 272) = ptrAt st.data.dmem (at' (Fr m) 272) ∧
    lenAt st'.data.dmem (at' (Fr m) 272) = lenAt st.data.dmem (at' (Fr m) 272) ∧
    ∀ j < lenAt st.data.dmem (at' (Fr m) 272),
      pptr st'.data.dmem (at' (Fr m) 272) j = pptr st.data.dmem (at' (Fr m) 272) j := by
  have hr := bd.rep
  have hX : Outside st.data.dmem (at' (Fr m) 272) (XG GR m st.data.dmem) :=
    ⟨fun _ hi => fr_notX bd (o := 272) (n := 24) (by decide) (by decide) (by decide) hi,
      fun _ hi => non_notX bd (ng_arr st.data.dmem (Fr m) _) hi,
      fun j hj _ hi => non_notX bd (ng_page st.data.dmem (Fr m) _ hj) hi⟩
  refine pagesAt_keepL hr.pages he.same hX (fun h0 => ?_) fun j hj => ?_
  · have hb := blk_eq h0 (d := st.data.dmem) (M := at' (Fr m) 272)
    have hpos : capAt st.data.dmem (at' (Fr m) 272) * 24 ≠ 0 :=
      Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero h0) (by decide))
    exact non_live bd he (ng_arr st.data.dmem (Fr m) _) (by show blkAt _ _ _ ≠ 0; rw [hb]; exact hpos)
      (by show _ = some (blkAt _ _ _); rw [hb]; exact (hr.pages.vec.own h0).2.1)
  · exact non_live bd he (ng_page st.data.dmem (Fr m) _ hj) (Nat.succ_ne_zero _) (hr.pages.own j hj).2.1

theorem nonG_eq : nonG st'.data.dmem (Fr m) (ctx m).nops = nonG st.data.dmem (Fr m) (ctx m).nops := by
  obtain ⟨-, -, hl, hpp⟩ := pages_g bd he
  have hA : (List.range (lenAt st'.data.dmem (at' (Fr m) 272))).map
      (fun j => (pptr st'.data.dmem (at' (Fr m) 272) j, 1572864)) =
      (List.range (lenAt st.data.dmem (at' (Fr m) 272))).map
      (fun j => (pptr st.data.dmem (at' (Fr m) 272) j, 1572864)) := by
    rw [hl]
    exact List.map_congr_left fun j hj => by rw [hpp j (List.mem_range.mp hj)]
  have hR : (List.range 6).map (fun t => vblk st'.data.dmem (at' (Fr m) (736 + 24 * t)) 4) =
      (List.range 6).map (fun t => vblk st.data.dmem (at' (Fr m) (736 + 24 * t)) 4) :=
    List.map_congr_left fun t ht => by
      have h := rows_ok t (List.mem_range.mp ht)
      exact vblk_eq (fr_agreeG bd he h.1 h.2 (.inr (by omega)))
  have hh := fr_agreeG bd he (o := 296) (n := 32) (by decide) (by decide) (by decide)
  have eP : GPowX.mP st'.data.dmem (at' (Fr m) 296) = GPowX.mP st.data.dmem (at' (Fr m) 296) :=
    hh.atR (o := 8) (by decide)
  have eN : GPowX.mN st'.data.dmem (at' (Fr m) 296) = GPowX.mN st.data.dmem (at' (Fr m) 296) := by
    unfold GPowX.mN
    rw [hh.atR (o := 16) (by decide)]
  have hw0 : word st'.data.dmem (Fr m) = word st.data.dmem (Fr m) := by
    have e := (fr_agreeG bd he (o := 0) (n := 8) (by decide) (by decide) (by decide)).wd (Nat.le_refl 8)
    rwa [at0] at e
  unfold nonG memBlocks
  rw [hA, hR, hw0, e296, eP, eN,
    vblk_eq (fr_agreeG bd he (o := 272) (n := 24) (by decide) (by decide) (by decide)),
    vblk_eq (fr_agreeG bd he (o := 912) (n := 24) (by decide) (by decide) (by decide)),
    vblk_eq (fr_agreeG bd he (o := 880) (n := 24) (by decide) (by decide) (by decide)),
    at_add _ 272 56, at_add _ 272 80, at_add _ 272 104,
    vblk_eq (fr_agreeG bd he (o := 272 + 56) (n := 24) (by decide) (by decide) (by decide)),
    vblk_eq (fr_agreeG bd he (o := 272 + 80) (n := 24) (by decide) (by decide) (by decide)),
    vblk_eq (fr_agreeG bd he (o := 272 + 104) (n := 24) (by decide) (by decide) (by decide))]

/-- A new `GPow` block's bytes were not the entry's data memory. -/
theorem gnew_fresh {b : BitVec 64 × Nat} (hb : b ∈ GR.blk st'.data.dmem (at' (Fr m) 640)) {i : Nat} (hi : i < b.2) :
    m.dmem.get? (b.1 + BitVec.ofNat 64 i) = none := by
  rcases he.new b hb i hi with h | h
  · exact inG_fresh bd h
  · cases hm : m.dmem.get? (b.1 + BitVec.ofNat 64 i) with
    | none => rfl
    | some x =>
      have := bd.cf.kept _ (by rw [hm]; rfl)
      rw [h] at this
      exact absurd this (by decide)

end

end

end X86.Pilot.ExecScalarsGKeep
