module

public import ProverAsm.Bus.X64.Products.Slots.Tramp.RmsJob
public import ProverAsm.Bus.X64.Products.Slots.FamsCode
public import ProverAsm.Bus.X64.Products.Slots.Outs

/-!
# `fold_and_message_scalar`'s job

`size_famsTask`: task `i` publishes `4` scalars per folded row of its pairs, `famsTask_inRows`: inside
the output's rows (`famsRows`). `fams_outsOk`: the tasks' rows as `OutsOk` asks, `fams_taskSpec`: the
task's contract (`FamsSpec`) in the trampoline's terms. `fams_jobSpec`: the trampoline (`famsCode`)
meets `FamsJobSpec` (`slot_jobSpec`).
-/

namespace ProverAsm.Bus.X64.Products.Tramp

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Model.Gkr LeanVM.Parameters

public section

/-- **Task `i`'s rows**: four scalars for each folded row from `32 i` to its end row. -/
theorem size_famsTask (r : E) (eq : SplitEq) (values : Array E) (rows pairs : Nat)
    (identity identityPairs : List (Nat × Nat)) (i : Nat) :
    (LayerState.foldAndMessageTask r eq values rows pairs identity identityPairs i).1.size =
      4 * (min (2 * min (i * 16 + 16) pairs) rows - 2 * (i * 16)) := by
  simp only [LayerState.foldAndMessageTask, LayerState.pairsPerTask, Array.size_extract,
    Array.size_append, Array.size_replicate]
  omega

/-- **Task `i`'s rows are inside the output's**, `i` below the tasks. -/
theorem famsTask_inRows {r : E} {eq : SplitEq} {values : Array E} {rows pairs : Nat}
    {identity identityPairs : List (Nat × Nat)} {dst : BitVec 64} (hp : pairs = (rows + 1) / 2)
    (hnw : NoWrap dst (24 * (4 * rows))) {i : Nat} (hi : i < (pairs + 15) / 16) {p : BitVec 64}
    (h : InRange (famsOut dst r eq values rows pairs identity identityPairs i).1
      (famsOut dst r eq values rows pairs identity identityPairs i).2 p) :
    famsRows dst rows p := by
  have h16 := mul_le_of_lt_ceil (R := 16) (by decide) hi
  simp only [famsOut, size_famsTask] at h
  exact inRange_of_off hnw (by omega) h

/-- Task `i`'s rows are not empty, `i` below the tasks. -/
theorem famsTask_pos {r : E} {eq : SplitEq} {values : Array E} {rows pairs : Nat}
    {identity identityPairs : List (Nat × Nat)} {dst : BitVec 64} (hp : pairs = (rows + 1) / 2)
    {i : Nat} (hi : i < (pairs + 15) / 16) :
    0 < (famsOut dst r eq values rows pairs identity identityPairs i).2 := by
  have h16 := mul_le_of_lt_ceil (R := 16) (by decide) hi
  simp only [famsOut, size_famsTask]
  omega

/-- **The tasks' rows as `OutsOk` asks.** -/
theorem fams_outsOk {y : SlotView} (hk : y.k = 4) {r : E} {eq : SplitEq} {values : Array E}
    {rows pairs : Nat} {identity identityPairs : List (Nat × Nat)} {dst : BitVec 64}
    (hp : pairs = (rows + 1) / 2) (hnw : NoWrap dst (24 * (4 * rows))) :
    let task := LayerState.foldAndMessageTask r eq values rows pairs identity identityPairs
    OutsOk y ((pairs + 15) / 16) (famsRows dst rows) (fun i ↦ List.ofFn (task i).2)
      (fun i d ↦ putBytes d (off dst (3072 * i)) ((task i).1.toList.flatMap E.toBytes))
      (fun i ↦ [famsOut dst r eq values rows pairs identity identityPairs i])
      (fun i d ↦ EsAt d (off dst (3072 * i)) (task i).1.toList) := by
  intro task
  have hb : ∀ i, ((task i).1.toList.flatMap E.toBytes).length ≤ 2 ^ 64 := fun i ↦ by
    rw [SlotView.length_flatMap_toBytes]
    simp only [task, Array.length_toList, size_famsTask]
    omega
  have hlen : ∀ i, ((task i).1.toList.flatMap E.toBytes).length = (famsOut dst r eq values rows pairs identity identityPairs i).2 :=
    fun i ↦ by rw [SlotView.length_flatMap_toBytes]; rfl
  have hloc := outLocal_putAll (a := fun i ↦ off dst (3072 * i))
    (bs := fun i ↦ (task i).1.toList.flatMap E.toBytes) hb fun i ↦ [i]
  have hreg : ∀ i, putRegs (fun i ↦ off dst (3072 * i)) (fun i ↦ (task i).1.toList.flatMap E.toBytes) [i] =
      [famsOut dst r eq values rows pairs identity identityPairs i] := fun i ↦ by
    rw [putRegs_eq hlen]; rfl
  refine ⟨hloc.congr fun i p ↦ by rw [hreg], fun i hi p ⟨x, hx, hpx⟩ ↦ ?_, fun i hi x hx ↦ ?_,
    fun i hi x hx ↦ ?_, fun _ _ ↦ List.pairwise_singleton _ _, fun i hi d d' hq p hp' ↦ ?_,
    fun _ ↦ by rw [hk]; exact List.length_ofFn⟩
  · rw [List.mem_singleton] at hx; subst hx
    exact famsTask_inRows hp hnw hi hpx
  · rw [List.mem_singleton] at hx; subst hx
    exact famsTask_pos hp hi
  · rw [List.mem_singleton] at hx; subst hx
    have h16 := mul_le_of_lt_ceil (R := 16) (by decide) hi
    unfold NoWrap at hnw ⊢
    simp only [famsOut, size_famsTask]
    rw [Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [← hreg] at hp'
    exact putAll_post (l := [i]) hb (List.pairwise_singleton _ _) (fun j hj ↦ by
      rw [List.mem_singleton] at hj; subst hj; exact hq.2) hp'

variable [Host]

/-- **The task's contract on the job's tasks.** -/
theorem fams_taskSpec {S' : Nat} (h : FamsSpec S') {y : SlotView} (hk : y.k = 4) {pairs rows : Nat}
    {identity : List (Nat × Nat)} {values : Array E} {r : E} {identityPairs : List (Nat × Nat)}
    {eq : SplitEq} {dst : BitVec 64} {inputs : BitVec 64 → Prop} (hsz : 24 * values.size < 2 ^ 63)
    (hsort : Sorted identity) (hsortP : Sorted identityPairs) (hdst : dst.toNat % 8 = 0)
    (hlo : eq.loBits < 64) (hp : pairs = (rows + 1) / 2) (hr : rows = (values.size / 4 + 1) / 2) :
    let task := LayerState.foldAndMessageTask r eq values rows pairs identity identityPairs
    SlotTaskSpec S' famsLabel y ((pairs + 15) / 16)
      (fun d ↦ FamsEnvAt inputs d y.env pairs rows identity values r identityPairs eq dst) inputs
      (fun i ↦ List.ofFn (task i).2) (fun i ↦ [famsOut dst r eq values rows pairs identity identityPairs i])
      (fun i d ↦ EsAt d (off dst (3072 * i)) (task i).1.toList) := by
  intro task i hi
  refine specOrStop_mono (h pairs rows identity values r identityPairs eq dst i inputs)
    (fun m ⟨hpre, hrsi, hrdx⟩ ↦ ?_) fun m m' _ hq ↦ ?_
  · rw [hk] at hpre
    unfold FamsPre
    rw [hrsi]
    have := mul_le_of_lt_ceil (R := 16) (by decide) hi
    exact ⟨hpre, hrdx, by omega, hsz, hsort, hsortP, hdst, hlo, by omega⟩
  · unfold TaskPost at hq ⊢
    rw [hk]
    exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2⟩

/-- **`fold_and_message_scalar`'s job** (`FamsJobSpec`): as `rms_jobSpec`, the task's contract with
`S'` bytes of stack. -/
theorem fams_jobSpec {k : Nat} (hp : Placed FamsCode.famsCode.code k) {rt : Runtime} {S S' dtp : Nat}
    {cell tb : BitVec 64} (htls : TlsGetAddrSpec rt S' tb) (hplt : PltJmp "__tls_get_addr")
    (hcell : tb + addrOf dtpoff = cell) (hcellNW : cell.toNat + 8 ≤ 2 ^ 64) (hS : S' + fr 3 ≤ S)
    (hf : FamsSpec S') : FamsJobSpec rt S dtp cell := by
  intro y vt pairs rows identity values r identityPairs eq dst inputs hst hk hsort hsortP hdst hlo hpr hr
    hsz hnw
  have hcl := fams_taskSpec (inputs := inputs) (r := r) hf hk hsz hsort hsortP hdst hlo hpr hr
  rw [← FamsCode.famsCode_cl] at hcl
  exact slot_jobSpec (tc := FamsCode.famsCode) hp FamsCode.famsCode_entry htls hplt hcell hcellNW
    (by rw [FamsCode.famsCode_m3]; exact hS) (by rw [hst, FamsCode.famsCode_stride])
    (by rw [hk, FamsCode.famsCode_m3]) hcl (fams_outsOk hk hpr hnw)

end

#guard_axioms fams_jobSpec

end ProverAsm.Bus.X64.Products.Tramp
