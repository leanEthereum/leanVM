module

public import X86.Pilot.NewCall0AdPre
public import X86.Pilot.NewCall0XProgram19
public import X86.Pilot.SweepNC0SProgram

/-!
# `New_call`'s adapter: the proved arms as the node's task contract

The node assumes the pool task (`New_call`) in the shape `NodeAggCallees.TaskH`: precondition `Pre ∧ TaskP F`, each
slot meaning `F.witC`, `F.witX` or `F.witS` of what its arm reads (`TaskH.RV`, `TaskH.BL`). The arms are proved over
their own models: `newCall0X19` (leanXMSS, `NewCall0XModel.lxHs`, precondition `PX`), `NewCall0SProgram.steps_of`
(leanSPHINCS, `NewCall0SModel.lsHs`, precondition `PS`), the child's a hypothesis (`ChildOk` over `Pc`).

`newCall0Ad`: the node's `TaskH` contract, given the child arm with `Pc` implied by the node's precondition and its
slots' meaning implying `TaskH.RV` (its blocks `TaskH.BL`), and the signer models pinned (`WitOk`: `F.witX` and
`F.witS` of an element's bytes are `lxHs` and `lsHs` over memory holding it with the image loaded). `newCall0AdC`:
the same with the child's meaning stated directly as `TaskH.RV F`, `TaskH.BL F`.
-/

namespace X86.Pilot.NewCall0AdTask

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.NewCall0Model
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NewCall0AdPre

@[expose] public section

/-- **The signer models pinned**: `F.witX` (`F.witS`) of a leanXMSS (leanSPHINCS) element's bytes is the arm's model
over a memory holding them, with the image loaded. -/
structure WitOk [XHost] (F : Fns) : Prop where
  x : ∀ m T, X86.Code.ImageLoaded m → Mapped m.dmem T 2468 →
    F.witX (bytesAt m.dmem T 2468) = NewCall0XModel.lxHs m.dmem T
  s : ∀ m T, X86.Code.ImageLoaded m → Mapped m.dmem T 7804 →
    F.witS (bytesAt m.dmem T 7804) = NewCall0SModel.lsHs m.dmem T

section
variable [XHost] [AllocModel] {F : Fns}

omit [XHost] in
/-- Slots done under one meaning are done under a weaker one with the same blocks. -/
theorem done_mono {m : MachineData} {RV1 RV2 : SlotV} {BL1 BL2 : SlotB} {d : DataMem} {e : Nat}
    (hrv : ∀ b, sOf m ≤ b → b < e → ∀ D ws, RV1 m b D ws → RV2 m b D ws)
    (hbl : ∀ b, sOf m ≤ b → b < e → ∀ D ws, BL2 m b D ws = BL1 m b D ws)
    (h : Done m RV1 BL1 d e) : Done m RV2 BL2 d e := by
  obtain ⟨D, hs, ha⟩ := h
  refine ⟨D, fun b h1 h2 => ?_, fun b1 b2 h1 h12 h2 => ?_⟩
  · have hb := hs b h1 h2
    exact ⟨hrv b h1 h2 _ _ hb.val, fun x hx => hb.blk x (by rwa [hbl b h1 h2] at hx),
      fun x hx => hb.same x (by rwa [hbl b h1 h2] at hx)⟩
  · rw [hbl b1 h1 (by omega), hbl b2 (by omega) h2]
    exact ha b1 b2 h1 h12 h2

/-- A leanXMSS slot: `RVx` is `TaskH.RV`. -/
theorem rv_x (hW : WitOk F) {m : MachineData} (hi : X86.Code.ImageLoaded m) {b : Nat} (h1 : nC m ≤ b)
    (h2 : b < nC m + nX m) (hM : Mapped m.dmem (NewCall0XModel.xT m b) 2468) (D : DataMem) (ws : List (BitVec 64)) :
    NewCall0XModel.RVx m b D ws → TaskH.RV F m b D ws := by
  have hc : ¬b < nC m := by omega
  unfold NewCall0XModel.RVx TaskH.RV TaskH.resW
  rw [hW.x m _ hi hM]
  cases NewCall0XModel.lxHs m.dmem (NewCall0XModel.xT m b) <;>
    simp only [hc, h2, ite_false, ite_true, Option.map_some, Option.map_none, imp_self]

omit [AllocModel] in
theorem bl_x (hW : WitOk F) {m : MachineData} (hi : X86.Code.ImageLoaded m) {b : Nat} (h1 : nC m ≤ b)
    (h2 : b < nC m + nX m) (hM : Mapped m.dmem (NewCall0XModel.xT m b) 2468) (D : DataMem) (ws : List (BitVec 64)) :
    TaskH.BL F m b D ws = NewCall0XModel.BLx m b D ws := by
  have hc : ¬b < nC m := by omega
  unfold NewCall0XModel.BLx TaskH.BL TaskH.resW
  rw [hW.x m _ hi hM]
  cases NewCall0XModel.lxHs m.dmem (NewCall0XModel.xT m b) <;>
    simp only [hc, h2, ite_false, ite_true, Option.map_some, Option.map_none, List.nil_append,
      NewCall0XModel.hBlksW, List.filter_filter, Bool.and_self]

/-- A leanSPHINCS slot: `RVs` is `TaskH.RV`. -/
theorem rv_s (hW : WitOk F) {m : MachineData} (hi : X86.Code.ImageLoaded m) {b : Nat} (h1 : nC m + nX m ≤ b)
    (hM : Mapped m.dmem (NewCall0SModel.sT m b) 7804) (D : DataMem) (ws : List (BitVec 64)) :
    NewCall0SModel.RVs m b D ws → TaskH.RV F m b D ws := by
  have hc : ¬b < nC m := by omega
  have hx : ¬b < nC m + nX m := by omega
  unfold NewCall0SModel.RVs TaskH.RV TaskH.resW
  rw [hW.s m _ hi hM]
  cases NewCall0SModel.lsHs m.dmem (NewCall0SModel.sT m b) <;>
    simp only [hc, hx, ite_false, Option.map_some, Option.map_none, imp_self]

omit [AllocModel] in
theorem bl_s (hW : WitOk F) {m : MachineData} (hi : X86.Code.ImageLoaded m) {b : Nat} (h1 : nC m + nX m ≤ b)
    (hM : Mapped m.dmem (NewCall0SModel.sT m b) 7804) (D : DataMem) (ws : List (BitVec 64)) :
    TaskH.BL F m b D ws = NewCall0SModel.BLs m b D ws := by
  have hc : ¬b < nC m := by omega
  have hx : ¬b < nC m + nX m := by omega
  unfold NewCall0SModel.BLs TaskH.BL TaskH.resW
  rw [hW.s m _ hi hM]
  cases NewCall0SModel.lsHs m.dmem (NewCall0SModel.sT m b) <;>
    simp only [hc, hx, ite_false, Option.map_some, Option.map_none, List.nil_append,
      NewCall0XModel.hBlksW, List.filter_filter, Bool.and_self]

/-- **The arms' postcondition is the node's**, for a child meaning implying `TaskH.RV` with `TaskH.BL`'s blocks. -/
theorem post_of (hW : WitOk F) {RVc : SlotV} {BLc : SlotB} {m m' : MachineData} (hp : TaskH.TaskP F m)
    (hrc : ∀ b, sOf m ≤ b → b < eOf m → b < nC m → ∀ D ws, RVc m b D ws → TaskH.RV F m b D ws)
    (hbc : ∀ b, sOf m ≤ b → b < eOf m → b < nC m → ∀ D ws, TaskH.BL F m b D ws = BLc m b D ws)
    (hq : Post (NewCall0XModel.RVg RVc NewCall0SModel.RVs) (NewCall0XModel.BLg BLc NewCall0SModel.BLs) m m') :
    TaskH.Post F m m' := by
  refine ⟨done_mono (fun b h1 h2 D ws => ?_) (fun b h1 h2 D ws => ?_) hq.1, hq.2⟩
  · unfold NewCall0XModel.RVg
    by_cases hc : b < nC m
    · simp only [hc, ite_true]; exact hrc b h1 h2 hc D ws
    · by_cases hx : b < nC m + nX m
      · simp only [hc, hx, ite_false, ite_true]
        exact rv_x hW hp.img (by omega) hx ((px_of hp).tM b (by omega) hx).1 D ws
      · simp only [hc, hx, ite_false]
        exact rv_s hW hp.img (by omega) ((ps_of hp).tM b (by omega) h2).1 D ws
  · unfold NewCall0XModel.BLg
    by_cases hc : b < nC m
    · simp only [hc, ite_true]; exact hbc b h1 h2 hc D ws
    · by_cases hx : b < nC m + nX m
      · simp only [hc, hx, ite_false, ite_true]
        exact bl_x hW hp.img (by omega) hx ((px_of hp).tM b (by omega) hx).1 D ws
      · simp only [hc, hx, ite_false]
        exact bl_s hW hp.img (by omega) ((ps_of hp).tM b (by omega) h2).1 D ws

end

/-- **`New_call` meets the node's task contract** (`NodeAggCallees.TaskH`, `SweepNodeProgram.NodeHyps.task`), given
the C library, live blocks ending at an address, the signer models pinned, and the child arm: its turn over the
precondition `Pg Pc PS`, `Pc` implied by the node's precondition, its slots' meaning implying `TaskH.RV` with
`TaskH.BL`'s blocks. -/
theorem newCall0Ad [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) (htop : Sd.TopOk)
    {F : Fns} (hW : WitOk F) {Pc : MachineData → Prop} {RVc : SlotV} {BLc : SlotB}
    (hc : ChildOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc NewCall0SModel.PS)
      (NewCall0XModel.RVg RVc NewCall0SModel.RVs) (NewCall0XModel.BLg BLc NewCall0SModel.BLs))
    (hpc : ∀ m, Pre m → TaskH.TaskP F m → Pc m)
    (hrc : ∀ m, Pre m → TaskH.TaskP F m → ∀ b, sOf m ≤ b → b < eOf m → b < nC m → ∀ D ws,
      RVc m b D ws → TaskH.RV F m b D ws)
    (hbc : ∀ m, Pre m → TaskH.TaskP F m → ∀ b, sOf m ≤ b → b < eOf m → b < nC m → ∀ D ws,
      TaskH.BL F m b D ws = BLc m b D ws) :
    Spec (Host.addrOf X86.Code.F.New_call.offset) (TaskH.Pre F) (TaskH.Post F) := by
  intro m ⟨hpre, hp⟩
  have hs := newCall0X19 h hlibc hp.sz (NewCall0XChHmLab.Lab.of_atBinary hp.bin) htop hc
    (NewCall0SComp.sphOk_of (NewCall0SProgram.steps_of h hlibc))
  exact Eventually.mono (hs m ⟨hpre, hpc m hpre hp, px_of hp, ps_of hp⟩) fun _ ⟨h1, h2, hq⟩ =>
    ⟨h1, h2, post_of hW hp (hrc m hpre hp) (hbc m hpre hp) hq⟩

/-- `newCall0Ad` with the child arm's meaning and blocks the node's (`TaskH.RV F`, `TaskH.BL F`). -/
theorem newCall0AdC [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) (htop : Sd.TopOk)
    {F : Fns} (hW : WitOk F) {Pc : MachineData → Prop}
    (hc : ChildOk X86.Code.F.New_call.offset (NewCall0XModel.Pg Pc NewCall0SModel.PS)
      (NewCall0XModel.RVg (TaskH.RV F) NewCall0SModel.RVs) (NewCall0XModel.BLg (TaskH.BL F) NewCall0SModel.BLs))
    (hpc : ∀ m, Pre m → TaskH.TaskP F m → Pc m) :
    Spec (Host.addrOf X86.Code.F.New_call.offset) (TaskH.Pre F) (TaskH.Post F) :=
  newCall0Ad h hlibc htop hW hc hpc (fun _ _ _ _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ _ _ _ => rfl)

end

end X86.Pilot.NewCall0AdTask
