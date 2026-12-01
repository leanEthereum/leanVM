module

public import X86.Auto.RoundMov

/-!
# `Sumcheck::round`: the end, over the final state's views (`Fin`)
-/

namespace X86.Auto.Rnd

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit X86.Pilot.PushKit
  X86.Pilot.ProverTr X86.Auto.V X86.Code.F.Round_2cec2052
open X86.Pilot.Round (selfOf psOf oneP t0 t1 t2 ch0 ch1 nv sent gF someOf z0 z1 o0 o1 i0 i1 v0 v1 invR prodN c1lo c1hi)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- The owned cells with `point`'s current block. -/
def ownF (m : MachineData) (d : DataMem) : List Rng :=
  [(W 760 m, stack + 656), (R 104 m, 104), (rspOf m, 32), (psOf m, 256), (selfOf m, 40)] ++
    blkCells d (selfOf m) 16

/-- **What the final store needs**: `point` still the entry's vector (room left, its items), the state after the
sample as views over the cells with `point`'s current block, the move of the two vectors, `value`. -/
def Fin (m : MachineData) (d : DataMem) : Prop :=
  VecAt d (selfOf m) 16 ∧ lenAt d (selfOf m) = lenAt m.dmem (selfOf m) ∧ lenAt d (selfOf m) < capAt d (selfOf m) ∧
    RustStd.items (RustStd.Dec.words 2) d (selfOf m) = yp0 m ∧
    PSV d (ownF m d) (ro m) (psOf m) (t2 m) (ys0 m ++ sent m) ∧
    Mov m.dmem d (blk2 m m.dmem) (blk2 m d) (FS0 m) ∧
    word d (selfOf m + BitVec.ofNat 64 24) = (nv m).extractLsb' 0 64 ∧
    word d (selfOf m + BitVec.ofNat 64 32) = (nv m).extractLsb' 64 64

/-- At the store (cut 9): the challenge in R14:R15, `len` in R12, `point`'s header words in RAX and the stack, `Fin`. -/
def I9 (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 18 = rspOf m + BitVec.ofNat 64 8 ∧ g 24 = ch0 m ∧ g 25 = ch1 m ∧ g 33 = word m.dmem
      (selfOf m + BitVec.ofNat 64 16) ∧
    g 36 = word d.dmem (selfOf m + BitVec.ofNat 64 8) ∧ g 37 = word d.dmem (selfOf m) ∧ Fin m d.dmem

def AtC9 (k : Nat) (m : MachineData) (st : MachineState) : Prop :=
  ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 112 (OA m ++ J) c9 (I9 m) g st

/-- **No growth**: the join's walk to the store, `Fin` from the views. -/
theorem step7 (hp : Placed code k) (hv : PreV m) {st : MachineState} (hA : AtC7 k m st) :
    Eventually stepX (fun st' => AtC9 k m st') st := by
  obtain ⟨J, hJ, g, hA⟩ := hA
  obtain ⟨h18, h24, h25, hv24, hv32, h33, hlt, hps, hs24⟩ := hA.p
  refine hA.walk hp w7 (by walk_ret) ?_
  auto_leaves
    cut (
      auto_toL hA c9 (I9 m) [I9, h24, h25, h33] with ((36, .load 1 8 8) :: (37, .load 1 0 8) :: Skel.idσ [33]) pre (
        have hfr := At2H.leafFr hA rfl hm (by decide +kernel)
        have hps1 := psLeaf2 hv hps hfr (hm.kept hA.wf)
        have e5 : g 5 = selfOf m := Fixed.rdi (m0 := E0 m) hA.fixed
        have hr1 : c7.rs[1]? = some (5, 40) := by decide
        have hnwQ : NoWrap (selfOf m) 40 := hv.toClassic.qN
        have hmS : Mapped st.data.dmem (selfOf m) 40 := hps.1.sepO.map (selfOf m, 40) (by simp [ownI])
        have hr1' : (c7.regions g)[1]? = some (g 5, 40) := by
          rw [Cut.regions_get, hr1]
          rfl
        have l8 := ev_load (k := k) (c := c7.toCut) (g := g) (d := st.data) (o := 8) hr1' (by rw [e5]; exact hmS)
          (by decide)
        have l0 := ev_load (k := k) (c := c7.toCut) (g := g) (d := st.data) (o := 0) hr1' (by rw [e5]; exact hmS)
          (by decide)
        rw [e5] at l8 l0
        have w' : ∀ o, o + 8 ≤ 40 → word st'.data.dmem (selfOf m + BitVec.ofNat 64 o) =
            word st.data.dmem (selfOf m + BitVec.ofNat 64 o) := fun o ho => hps1.2.word hnwQ (o := o) ho
        have g36 : Sym.eval (c7.envAt k g st.data) (.load 1 8 8) =
            word st'.data.dmem (selfOf m + BitVec.ofNat 64 8) := by
          rw [l8]
          exact (w' 8 (by omega)).symm
        have g37 : Sym.eval (c7.envAt k g st.data) (.load 1 0 8) = word st'.data.dmem (selfOf m) := by
          rw [l0]
          have := w' 0 (by omega)
          rw [BitVec.add_zero] at this ⊢
          exact this.symm
        have hs24' : SameOn m.dmem st'.data.dmem (selfOf m, 24) := fun a ha =>
          (hps1.2 a (in_wi (c' := (selfOf m, 24)) (c := (selfOf m, 40)) ⟨Nat.le_refl _, by dsimp only; omega_only []⟩
            hnwQ ha)).trans (hs24 a ha)
        have hpt := ptV hv hps1.1 hs24'
        have hFin : Fin m st'.data.dmem :=
          ⟨hpt.1, hpt.2.2.2.1, by rw [hpt.2.2.2.1, hpt.2.1]; exact hlt, hpt.2.2.2.2, by
            unfold ownF
            rw [blkCells_same hs24']
            exact hps1.1.1, (Mov2.ofStream hps1.1.2 hs24').mov, by rw [w' 24 (by omega)]; exact hv24,
            by rw [w' 32 (by omega)]; exact hv32⟩
        skip)
      all_goals first | exact g36 | exact g37 | exact hFin | exact Or.inl ⟨J, hJ, _, hB⟩ | skip)

end

end

end X86.Auto.Rnd
