module

public import X86.Auto.RoundStep6

/-!
# `Sumcheck::round`: `point` as a vector through the stream's calls
-/

namespace X86.Auto.Rnd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit
  X86.Pilot.ProverTr X86.Auto.V X86.Code.F.Round_2cec2052
open X86.Pilot.Round (selfOf psOf oneP t0 t1 t2 ch0 ch1 nv sent gF someOf z0 z1 o0 o1 i0 i1 v0 v1 invR prodN c1lo c1hi)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- `point` at `d`: still the entry's vector, its header and items. -/
def PtV (m : MachineData) (d : DataMem) : Prop :=
  VecAt d (selfOf m) 16 ∧ capAt d (selfOf m) = capAt m.dmem (selfOf m) ∧ ptrAt d (selfOf m) = ptrAt m.dmem (selfOf m) ∧
    lenAt d (selfOf m) = lenAt m.dmem (selfOf m) ∧ RustStd.items (RustStd.Dec.words 2) d (selfOf m) = yp0 m

/-- **`point` through the stream's calls and the frame's writes**: its header and block unchanged. -/
theorem ptV (hv : PreV m) {t : T} {ds : List (List (BitVec 64))} {d : DataMem} (h : Ps m t ds d)
    (hs : SameOn m.dmem d (selfOf m, 24)) : PtV m d := by
  have hS := h.1.sepO
  have hB := blkKeep hv h
  obtain ⟨hc, hp, hl⟩ := hdr_same hs
  have hc' : capAt d (selfOf m) = capAt m.dmem (selfOf m) := hc
  refine ⟨⟨by rw [hl, hc]; exact hv.vecP.le, by rw [hc]; exact hv.vecP.capOk, fun h0 => ?_⟩, hc, hp, hl, ?_⟩
  · rw [hc] at h0 ⊢
    rw [hp]
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hv.vecP.own h0
    have hcell : (ptrAt m.dmem (selfOf m), capAt m.dmem (selfOf m) * 16) ∈ ownI m := by
      unfold ownI blkCells
      simp [h0]
    have hcell' : (ptrAt m.dmem (selfOf m), capAt m.dmem (selfOf m) * 16) ∈ ownI m ++ ro m :=
      List.mem_append_left _ hcell
    have hcellE : (ptrAt m.dmem (selfOf m), capAt m.dmem (selfOf m) * 16) ∈ own m ++ ro m := by
      refine List.mem_append_left _ ?_
      unfold own blkCells
      simp [h0]
    have hin : In (ptrAt m.dmem (selfOf m), capAt m.dmem (selfOf m) * 16) (ptrAt m.dmem (selfOf m)) := by
      have := in_off (ptrAt m.dmem (selfOf m)) (n := capAt m.dmem (selfOf m) * 16) (j := 0) (by omega_only [h0])
      rwa [BitVec.add_zero] at this
    have hnb : ¬InBlk m.dmem (vS (psOf m)) 16 (ptrAt m.dmem (selfOf m)) := hv.ps.sep.notBlk hcellE hin
    have hsome : (m.dmem.get? (ptrAt m.dmem (selfOf m))).isSome := by
      have := o3 0 (by omega_only [h0])
      rwa [BitVec.add_zero] at this
    refine ⟨o1, ?_, hS.map _ hcell', o4, o5, o6⟩
    rw [← o2]
    exact h.2.live _ hsome hnb
  · have hl0 := hv.vecP.le
    unfold yp0 RustStd.items
    rw [hp, hl]
    refine RustStd.itemsAt_keep (X := fun a => d.get? a ≠ m.dmem.get? a) (fun a ha => Classical.byContradiction ha)
      fun i hi hne => hne ?_
    have hi' : i < 16 * lenAt m.dmem (selfOf m) := hi
    have hc0 : capAt m.dmem (selfOf m) ≠ 0 := by omega_only [hl0, hi']
    exact hB (ptrAt m.dmem (selfOf m), capAt m.dmem (selfOf m) * 16) (by unfold blkCells; simp [hc0]) _
      (in_off (ptrAt m.dmem (selfOf m)) (n := capAt m.dmem (selfOf m) * 16) (j := i) (by omega_only [hl0, hi']))

/-- The leaf of the capacity test that calls `grow_one`. -/
noncomputable def growLeaf : Leaf :=
  ⟨[((SBool.cmp .eq .W64 (.load 1 16 8) (.load 1 0 8)).not, false)], w6.S1, .call X86.Code.F.Grow_one_24935e26.sym 68⟩

/-- At the call to `grow_one`: the cut's state and the leaf's. -/
def GrowAt (k : Nat) (m : MachineData) (st1 : MachineState) : Prop :=
  ∃ J, J1 (E0 m) J ∧ ∃ g st, At2H k (E0 m) 112 (OA m ++ J) c6 (I6 m) g st ∧
    Leaf.Holds (c6.envAt k g st.data) k growLeaf st1

/-- **The test's leaf**: `value` stored; at the join with `len < cap`, or at the call to `grow_one`. -/
theorem step6 (hp : Placed code k) (hv : PreV m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2H k (E0 m) 112 (OA m ++ J) c6 (I6 m) g st) (hJ : J1 (E0 m) J) :
    Eventually stepX (fun st' => AtC7 k m st' ∨ GrowAt k m st') st := by
  obtain ⟨h18, h24, h25, h26, h27, hps, hself⟩ := hA.p
  refine hA.walk hp w6 (by walk_ret) ?_
  auto_leaves
    cut (
      auto_toL hA c7 (I7 m) [I7, h24, h25, hps] with [(33, .load 1 16 8)] pre (
        have hfr := At2H.leafCells hA rfl hm (R := [(1, 24, 40)]) (by decide +kernel)
        have e5 : g 5 = selfOf m := Fixed.rdi (m0 := E0 m) hA.fixed
        have hr1 : c6.rs[1]? = some (5, 40) := by decide
        have v24 := At2H.leafWord hA hm (r := 1) hr1 (o := 24) (by decide) (t := .var 26) (by decide +kernel)
        have v32 := At2H.leafWord hA hm (r := 1) hr1 (o := 32) (by decide) (t := .var 27) (by decide +kernel)
        have hv24 : word st'.data.dmem (selfOf m + BitVec.ofNat 64 24) = (nv m).extractLsb' 0 64 := by
          have := v24
          simp only [Sym.eval, vars_envAt] at this
          rw [e5, h26] at this
          exact this
        have hv32 : word st'.data.dmem (selfOf m + BitVec.ofNat 64 32) = (nv m).extractLsb' 64 64 := by
          have := v32
          simp only [Sym.eval, vars_envAt] at this
          rw [e5, h27] at this
          exact this
        have hmS : Mapped st.data.dmem (selfOf m) 40 := hps.1.sepO.map (selfOf m, 40) (by simp [ownI])
        have hr1' : (c6.regions g)[1]? = some (g 5, 40) := by
          rw [Cut.regions_get, hr1]
          rfl
        have l16 := ev_load (k := k) (c := c6.toCut) (g := g) (d := st.data) (o := 16) hr1' (by rw [e5]; exact hmS)
          (by decide)
        have l0 := ev_load (k := k) (c := c6.toCut) (g := g) (d := st.data) (o := 0) hr1' (by rw [e5]; exact hmS)
          (by decide)
        have hnwQ : NoWrap (selfOf m) 40 := hv.toClassic.qN
        have hk16 : word st.data.dmem (selfOf m + BitVec.ofNat 64 16) = word m.dmem (selfOf m + BitVec.ofNat 64 16) :=
          hself.word hnwQ (o := 16) (by show 16 + 8 ≤ 40; omega)
        have hk0 : word st.data.dmem (selfOf m + BitVec.ofNat 64 0) = word m.dmem (selfOf m + BitVec.ofNat 64 0) :=
          hself.word hnwQ (o := 0) (by show 0 + 8 ≤ 40; omega)
        rw [e5] at l16 l0
        have hlt : lenAt m.dmem (selfOf m) < capAt m.dmem (selfOf m) := by
          have h1 : (SBool.not (SBool.cmp .eq .W64 (.load 1 16 8) (.load 1 0 8))).eval (c6.envAt k g st.data) = true :=
            hc.1
          have h2 : (!(CmpOp.apply .eq .W64 ((c6.envAt k g st.data).load 1 16 8)
              ((c6.envAt k g st.data).load 1 0 8))) = true :=
            h1
          have l16' : (c6.envAt k g st.data).load 1 16 8 = word m.dmem (selfOf m + BitVec.ofNat 64 16) :=
            l16.trans hk16
          have l0' : (c6.envAt k g st.data).load 1 0 8 = word m.dmem (selfOf m) := by
            have := l0.trans hk0
            rwa [BitVec.add_zero] at this
          rw [l16', l0'] at h2
          have hne : word m.dmem (selfOf m + BitVec.ofNat 64 16) ≠ word m.dmem (selfOf m) := by
            intro heq
            rw [heq] at h2
            simp [CmpOp.apply] at h2
          have hle := hv.vecP.le
          unfold lenAt capAt at hle ⊢
          have : (word m.dmem (selfOf m + BitVec.ofNat 64 16)).toNat ≠ (word m.dmem (selfOf m)).toNat := fun h =>
            hne (BitVec.eq_of_toNat_eq h)
          omega_only [hle, this]
        have hs' : SameOutside st.data.dmem st'.data.dmem fun a =>
            ∃ c ∈ [(R 112 m, 112), (selfOf m + BitVec.ofNat 64 24, 16)], In c a := by
          refine hfr.mono fun a ⟨c, hc', h'⟩ => ?_
          simp only [List.mem_cons] at hc'
          rcases hc' with rfl | hc'
          · exact ⟨(R 112 m, 112), by simp, h'⟩
          · have hcc : c = (g 5 + BitVec.ofNat 64 24, 16) := by simpa [cellsOf, hr1] using hc'
            subst hcc
            rw [e5] at h'
            exact ⟨(selfOf m + BitVec.ofNat 64 24, 16), by simp, h'⟩
        obtain ⟨hPs, hs24⟩ := psSelf hv hps hs' (hm.kept hA.wf)
        have hs24' : SameOn m.dmem st'.data.dmem (selfOf m, 24) := fun a ha =>
          (hs24 a ha).trans (hself a (in_wi (c' := (selfOf m, 24)) (c := (selfOf m, 40)) ⟨Nat.le_refl _,
              by dsimp only; omega_only []⟩ hnwQ ha))
        have h33 : (c6.envAt k g st.data).load 1 16 8 = word m.dmem (selfOf m + BitVec.ofNat 64 16) := l16.trans hk16
        skip)
      all_goals (first
        | exact Or.inl ⟨J, hJ, _, hB⟩ | exact hlt | exact hs24' | exact hPs
        | exact hv24 | exact hv32 | exact h33 | simp))
    call (
      intro st1 hl
      exact Eventually.done _ (Or.inr ⟨J, hJ, g, st, hA, hl⟩))

end

end

end X86.Auto.Rnd
