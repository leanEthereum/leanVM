module

public import X86.Auto.RoundTail
public import X86.Auto.ViewGrpCall
public import X86.Auto.ViewGrpB
public meta import X86.Auto.RoundCuts
public meta import X86.Sym

/-!
# `Sumcheck::round`: the `grow_one` arm over the movement model, the call leaf

The function's groups are the two vectors' blocks (`blk2`: the stream's and `point`'s), `ps` their fixed cell, the
cuts over the entry with them erased (`e0R`). At the call to `grow_one`: the views over `ownR ++ [ps] ++ blk2`
(`sepR`, a permutation of `Ps`'s), the leaf's footprint in owned cells (`footR`, one decision), the leaf's writes
(`growLeafV`, as `step6`'s cut leaf), `point` full.
-/

namespace X86.Auto.Rnd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit
  X86.Pilot.ProverTr X86.Auto.V X86.Code.F.Round_2cec2052
open X86.Pilot.Round (selfOf psOf oneP t0 t1 t2 ch0 ch1 nv sent gF)

@[expose] public section

section
variable [AllocModel]

/-- The owned cells but `ps` (the groups' fixed cell). -/
def ownR (m : MachineData) : List Rng := [(W 760 m, stack + 656), (R 104 m, 104), (rspOf m, 32), (selfOf m, 40)]

end

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

omit [XHostV] [AllocModel] in
/-- The erased entry: `ps` and the two blocks. -/
theorem e0R : E0 m = eraseM m (InC ([(psOf m, 256)] ++ blk2 m m.dmem)) := by
  unfold E0
  congr 1
  funext a
  apply propext
  unfold XB blk2
  rw [inC_append, inC_append]
  simp only [InC, InBlk, List.mem_singleton, exists_eq_left]

omit [XHostV] in
/-- The owned cells as `Ps` has them, against `ownR`, `ps` and the groups. -/
theorem permR (m : MachineData) (S P : List Rng) :
    ([(W 760 m, stack + 656), (R 104 m, 104), (rspOf m, 32), (psOf m, 256), (selfOf m, 40)] ++ P ++ S).Perm
      (ownR m ++ [(psOf m, 256)] ++ (S ++ P)) := by
  unfold ownR
  simp only [List.cons_append, List.nil_append]
  exact .cons _ (.cons _ (.cons _ ((List.Perm.swap _ _ _).trans (.cons _ (.cons _ List.perm_append_comm)))))

/-- **The views over the groups** from `Ps`, `point`'s header unchanged. -/
theorem sepR {d : DataMem} {t : T} {ds : List (List (BitVec 64))} (h : Ps m t ds d)
    (hs : SameOn m.dmem d (selfOf m, 24)) : Sep d (ownR m ++ [(psOf m, 256)] ++ blk2 m d) (ro m) := by
  have hS := h.1.sep
  unfold ownI at hS
  rw [(blkCells_same hs).symm] at hS
  exact Sep.perm (permR m _ _) hS

/-- A byte of the frame with the return address is a byte of the owned cells. -/
theorem frIn (hv : PreV m) {a : BitVec 64} (h1 : (rspOf m - BitVec.ofNat 64 112).toNat ≤ a.toNat)
    (h2 : a.toNat < (rspOf m - BitVec.ofNat 64 112).toNat + 120) : InC (ownR m) a := by
  have g := geo hv
  have h0 := g.h0
  have hw0 := g.w0
  have hW := g.hW
  have e0 : (rspOf m - BitVec.ofNat 64 112).toNat = (rspOf m).toNat - 112 := toNat_below (by omega_only [h0])
  have e2 : (R 104 m).toNat = (rspOf m).toNat - 104 := toNat_below (by omega_only [h0])
  rcases Nat.lt_or_ge a.toNat ((rspOf m).toNat - 104) with ha | ha
  · refine ⟨_, List.mem_cons_self .., ?_⟩
    show InRange (W 760 m) (stack + 656) a
    rw [inRange_iff (by omega_only [hW, h0, hw0])]
    omega_only [hW, h0, e0, h1, ha]
  rcases Nat.lt_or_ge a.toNat (rspOf m).toNat with hb | hb
  · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩
    show InRange (R 104 m) 104 a
    rw [inRange_iff (by omega_only [e2, h0, hw0])]
    omega_only [e2, ha, hb]
  · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), ?_⟩
    show InRange (rspOf m) 32 a
    rw [inRange_iff (by omega_only [hw0])]
    omega_only [e0, h0, h2, hb]

/-- **The leaf's footprint in owned cells**: the frame and `self`, the window. -/
theorem footR (hv : PreV m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k (E0 m) 112 (OA m ++ J) c6 (I6 m) g st) : FootIn c6 k g st.data (E0 m) 112 648 w6.S1 (ownR m) := by
  have gg := geo hv
  refine At2H.footIn hA (Cl := [(0, 17, 120), (1, 5, 40)]) (by decide +kernel) (fun q hq a h => ?_) ?_ fun a h => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · have hnw := hA.wf.noWrap 0 (g 17) 120 (by show (c6.regions g)[0]? = _; rw [Cut.regions_get]; rfl)
      rw [inRange_iff hnw, Fixed.frame (m0 := E0 m) hA.fixed] at h
      exact frIn hv h.1 h.2
    · rw [show g 5 = selfOf m from Fixed.rdi (m0 := E0 m) hA.fixed] at h
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), h⟩
  · intro o ho
    rw [show c6.H k g st.data = [] from rfl] at ho
    cases ho
  · rw [winBase_eq] at h
    have h0 := gg.h0
    have hw0 := gg.w0
    have hW := gg.hW
    have hw : Wi (W 760 m, stack + 648) (W 760 m, stack + 656) :=
      ⟨Nat.le_refl _, by show (W 760 m).toNat + (stack + 648) ≤ (W 760 m).toNat + (stack + 656); omega_only []⟩
    have hn : NoWrap (W 760 m) (stack + 656) := by unfold NoWrap; omega_only [hW, h0, hw0]
    exact ⟨_, List.mem_cons_self .., in_wi hw hn h⟩

/-- **The leaf's writes** (the frame, `value`): the state since the entry kept, `point`'s header unchanged, `value`. -/
theorem growLeafV (hv : PreV m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2H k (E0 m) 112 (OA m ++ J) c6 (I6 m) g st) (hm : Match (c6.envAt k g st.data) w6.S1 st1.data) :
    Ps m (t2 m) (sent m) st1.data.dmem ∧ SameOn m.dmem st1.data.dmem (selfOf m, 24) ∧
      word st1.data.dmem (selfOf m + BitVec.ofNat 64 24) = (nv m).extractLsb' 0 64 ∧
      word st1.data.dmem (selfOf m + BitVec.ofNat 64 32) = (nv m).extractLsb' 64 64 := by
  obtain ⟨-, -, -, h26, h27, hps, hself⟩ := hA.p
  have hfr := At2H.leafCells hA rfl hm (R := [(1, 24, 40)]) (by decide +kernel)
  have e5 : g 5 = selfOf m := Fixed.rdi (m0 := E0 m) hA.fixed
  have hr1 : c6.rs[1]? = some (5, 40) := by decide
  have v24 := At2H.leafWord hA hm (r := 1) hr1 (o := 24) (by decide) (t := .var 26) (by decide +kernel)
  have v32 := At2H.leafWord hA hm (r := 1) hr1 (o := 32) (by decide) (t := .var 27) (by decide +kernel)
  simp only [Sym.eval, vars_envAt] at v24 v32
  rw [e5, h26] at v24
  rw [e5, h27] at v32
  have hnwQ : NoWrap (selfOf m) 40 := hv.toClassic.qN
  have hs' : SameOutside st.data.dmem st1.data.dmem fun a =>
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
  exact ⟨hPs, fun a ha => (hs24 a ha).trans (hself a (in_wi (c' := (selfOf m, 24)) (c := (selfOf m, 40))
    ⟨Nat.le_refl _, by dsimp only; omega_only []⟩ hnwQ ha)), v24, v32⟩

/-- **`point` full at the call**: the capacity test's condition. -/
theorem growFull (hv : PreV m) {J : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k (E0 m) 112 (OA m ++ J) c6 (I6 m) g st) (hc : CondsOk (c6.envAt k g st.data) growLeaf.conds) :
    lenAt m.dmem (selfOf m) = capAt m.dmem (selfOf m) := by
  obtain ⟨-, -, -, -, -, hps, hself⟩ := hA.p
  have e5 : g 5 = selfOf m := Fixed.rdi (m0 := E0 m) hA.fixed
  have hr1 : c6.rs[1]? = some (5, 40) := by decide
  have hnwQ : NoWrap (selfOf m) 40 := hv.toClassic.qN
  have hmS : Mapped st.data.dmem (selfOf m) 40 := hps.1.sepO.map (selfOf m, 40) (by simp [ownI])
  have hr1' : (c6.regions g)[1]? = some (g 5, 40) := by
    rw [Cut.regions_get, hr1]
    rfl
  have l16 := ev_load (k := k) (c := c6.toCut) (g := g) (d := st.data) (o := 16) hr1' (by rw [e5]; exact hmS)
    (by decide)
  have l0 := ev_load (k := k) (c := c6.toCut) (g := g) (d := st.data) (o := 0) hr1' (by rw [e5]; exact hmS)
    (by decide)
  rw [e5] at l16 l0
  have hk16 : word st.data.dmem (selfOf m + BitVec.ofNat 64 16) = word m.dmem (selfOf m + BitVec.ofNat 64 16) :=
    hself.word hnwQ (o := 16) (by show 16 + 8 ≤ 40; omega)
  have hk0 : word st.data.dmem (selfOf m + BitVec.ofNat 64 0) = word m.dmem (selfOf m + BitVec.ofNat 64 0) :=
    hself.word hnwQ (o := 0) (by show 0 + 8 ≤ 40; omega)
  have h1 : (SBool.not (SBool.cmp .eq .W64 (.load 1 16 8) (.load 1 0 8))).eval (c6.envAt k g st.data) = false :=
    hc.1
  have h2 : (!(CmpOp.apply .eq .W64 ((c6.envAt k g st.data).load 1 16 8) ((c6.envAt k g st.data).load 1 0 8))) =
    false := h1
  have l16' : (c6.envAt k g st.data).load 1 16 8 = word m.dmem (selfOf m + BitVec.ofNat 64 16) := l16.trans hk16
  have l0' : (c6.envAt k g st.data).load 1 0 8 = word m.dmem (selfOf m) := by
    have := l0.trans hk0
    rwa [BitVec.add_zero] at this
  rw [l16', l0'] at h2
  have heq : word m.dmem (selfOf m + BitVec.ofNat 64 16) = word m.dmem (selfOf m) := by
    simpa [CmpOp.apply] using h2
  unfold lenAt capAt
  rw [heq]

end

end

end X86.Auto.Rnd
