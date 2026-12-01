module

public import X86.Pilot.NewCall0AdPre
public import X86.Pilot.NewCall0XProgram1
public import X86.Pilot.NewCall0XKit5
public import X86.Pilot.NewCall0XSteps1
public import X86.Pilot.NewCall0W5
public import X86.Code.F.New_call_8b9d0ddb
public import X86.Sym
public import X86.Pilot.NewCall0XKit7
public import X86.Pilot.SweepSTLvProgram
public import X86.Pilot.NewCall0XKit9
public import X86.Code.F.Hints_digit_hints_05ea7afd
public import X86.Pilot.SweepPSProgram
public import X86.Pilot.NewCall0XKit2
public import X86.Pilot.NewCall0XKit4
public import X86.Pilot.NewCall0WBase
public import X86.Pilot.NewCall0XCopy
public import X86.Pilot.NewCall0XKit11
public import X86.Code.F.Hash_th_f3ef5305
public import X86.Pilot.Program
public import X86.Pilot.NewCall0XKit12
public import X86.Code.F.Wots_codeword_4f51722f
public import X86.Pilot.NewCall0XKit13
public import X86.Pilot.NewCall0XKit14
public import X86.Pilot.NewCall0XKit15
public import X86.Pilot.NewCall0XCopy2
public import X86.Pilot.NewCall0XW1367
public import X86.Pilot.NewCall0XKit17
public import X86.Pilot.NewCall0XKit18
public import X86.Pilot.NewCall0XKit19
public import X86.Pilot.DropCall3Program
public import X86.Pilot.NewCall0XKit21
public import X86.Pilot.DRdFoldKit2
public import X86.Pilot.NewCall0XKit22
public import X86.Pilot.GrowNNProgram
public import X86.Pilot.BitsBaseKit
public import X86.Pilot.NewCall0XChComp
public import X86.Pilot.NewCall0XChKit
public import X86.Pilot.NewCall0XChKit2
public import X86.Pilot.NewCall0XChKit4
public import X86.Pilot.NewCall0XChLen
public import X86.Pilot.NewCall0XChTac
public import X86.Pilot.NewCall0XChKit5
public import X86.Pilot.NewCall0XChKit6
public import X86.Pilot.NewCall0XChAl2
public import X86.Pilot.NewCall0XChGa
public import X86.Pilot.NewCall0XChSe
public import X86.Pilot.SpecExtendLvProgram
public import X86.Pilot.NewCall0XChHm
public import X86.Pilot.SdTail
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
structure WitOk [XHostV] (F : Fns) : Prop where
  x : ∀ m T, X86.Code.ImageLoaded m → Mapped m.dmem T 2468 →
    F.witX (bytesAt m.dmem T 2468) = NewCall0XModel.lxHs m.dmem T
  s : ∀ m T, X86.Code.ImageLoaded m → Mapped m.dmem T 7804 →
    F.witS (bytesAt m.dmem T 7804) = NewCall0SModel.lsHs m.dmem T

section
variable [XHostV] [AllocModel] {F : Fns}

omit [XHostV] in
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

end

end X86.Pilot.NewCall0AdTask
