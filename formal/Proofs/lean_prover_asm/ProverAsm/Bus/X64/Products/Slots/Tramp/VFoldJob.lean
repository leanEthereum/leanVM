module

public import ProverAsm.Bus.X64.Products.Slots.Tramp.RmsJob
public import ProverAsm.Bus.X64.Products.Slots.VFoldCode
public import ProverAsm.Bus.X64.Products.Slots.Outs

/-!
# `vertical::fold`'s job

`vfoldGroups_lt`: the groups a task folds are its tree's output groups, `vfoldGroups_pairwise`: of
one tree, in increasing order. `vfold_outsOk`: the tasks' groups as `OutsOk` asks, `vfold_taskSpec`:
the task's contract (`VFoldSpec`) in the trampoline's terms. `vfold_jobSpec`: the trampoline
(`vfoldCode`) meets `VFoldJobSpec` (`slot_jobSpec`).
-/

namespace ProverAsm.Bus.X64.Products.Tramp

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Gkr LeanVM.Parameters

public section

theorem vNOut_of (inputs : Fin 3 → Vertical.Input) {t : Nat} (h : t < 3) :
    vNOut inputs t = Vertical.nOutOf inputs ⟨t, h⟩ := by
  simp only [vNOut, h, ↓reduceDIte]

/-- **A group a task folds is one of its tree's output groups.** -/
theorem vfoldGroups_lt {inputs : Fin 3 → Vertical.Input} {i : Nat} {j : Fin 3 × Nat}
    (h : j ∈ vfoldGroups inputs i) : j.2 < Vertical.nOutOf inputs j.1 := by
  unfold vfoldGroups at h
  simp only at h
  split at h
  · rename_i ht
    simp only [List.mem_map, List.mem_filter, List.mem_range'_1] at h
    obtain ⟨g, ⟨⟨_, hg⟩, _⟩, rfl⟩ := h
    have := vNOut_of inputs ht
    simp only
    omega
  · exact absurd h List.not_mem_nil

/-- **A task's groups are of one tree, in increasing order.** -/
theorem vfoldGroups_pairwise (inputs : Fin 3 → Vertical.Input) (i : Nat) :
    (vfoldGroups inputs i).Pairwise fun a b ↦ a.1 = b.1 ∧ a.2 < b.2 := by
  unfold vfoldGroups
  simp only
  split
  · exact ((List.pairwise_lt_range' 1 (by decide)).filter _).map _ fun a b h ↦ ⟨rfl, h⟩
  · exact List.Pairwise.nil

/-- **The tasks' groups as `OutsOk` asks.** -/
theorem vfold_outsOk {R : LaneReps} (enc : GroupEnc R) {y : SlotView} (hk : y.k = 12)
    {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq} {dst : Fin 3 → BitVec 64} {tasks : Nat}
    (hnw : ∀ t : Fin 3, NoWrap (dst t) (1536 * Vertical.nOutOf inputs t)) :
    OutsOk y tasks (vfoldW inputs dst)
      (fun i ↦ (List.finRange 3).flatMap fun t ↦ List.ofFn (vfoldValue inputs r eq i t))
      (fun i d ↦ (vfoldGroups inputs i).foldl (fun d j ↦
        putBytes d (vfoldOut dst j).1 (enc.enc (Vertical.foldGroup inputs (Vertical.splat r) j.1 j.2))) d)
      (fun i ↦ (vfoldGroups inputs i).map (vfoldOut dst))
      (fun i d ↦ ∀ j ∈ vfoldGroups inputs i,
        BytesAt d (vfoldOut dst j).1 (enc.enc (Vertical.foldGroup inputs (Vertical.splat r) j.1 j.2))) := by
  let a : Fin 3 × Nat → BitVec 64 := fun j ↦ (vfoldOut dst j).1
  let bs : Fin 3 × Nat → List UInt8 := fun j ↦ enc.enc (Vertical.foldGroup inputs (Vertical.splat r) j.1 j.2)
  have hb : ∀ j, (bs j).length ≤ 2 ^ 64 := fun j ↦ by simp only [bs, enc.length]; omega
  have hreg : ∀ i, putRegs a bs (vfoldGroups inputs i) = (vfoldGroups inputs i).map (vfoldOut dst) :=
    fun i ↦ by rw [putRegs_eq (n := fun _ ↦ 1536) fun j ↦ enc.length _]; rfl
  have hin : ∀ i, ∀ j ∈ vfoldGroups inputs i, ∀ p, InRange (vfoldOut dst j).1 1536 p →
      InRange (dst j.1) (1536 * Vertical.nOutOf inputs j.1) p := fun _ j hj p hp ↦
    inRange_of_off (hnw j.1) (by have := vfoldGroups_lt hj; rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ this) hp
  have hap : ∀ i, (vfoldGroups inputs i).Pairwise fun j j' ↦
      ∀ q, InRange (a j) (bs j).length q → ¬ InRange (a j') (bs j').length q := fun i ↦
    (vfoldGroups_pairwise inputs i).imp_of_mem fun {j j'} hj hj' ⟨he, hlt⟩ q hq ↦ by
      simp only [a, bs, enc.length, vfoldOut] at hq ⊢
      rw [← he]
      have h1 := vfoldGroups_lt hj
      have h2 := vfoldGroups_lt hj'
      rw [← he] at h2
      exact apart_off (hnw j.1) (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h1)
        (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h2) (by omega) hq
  refine ⟨(outLocal_putAll hb fun i ↦ vfoldGroups inputs i).congr fun i p ↦ by rw [hreg],
    fun i _ p hp ↦ ?_, fun i _ x hx ↦ ?_, fun i _ x hx ↦ ?_, fun i _ ↦ ?_, fun i _ d d' hq p hp ↦ ?_,
    fun i ↦ ?_⟩
  · obtain ⟨x, hx, hpx⟩ := hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact ⟨j.1, hin i j hj p hpx⟩
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    show 0 < 1536
    decide
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    have h1 := vfoldGroups_lt hj
    have hw := hnw j.1
    unfold NoWrap at hw ⊢
    simp only [vfoldOut]
    have : 1536 * j.2 + 1536 ≤ 1536 * Vertical.nOutOf inputs j.1 := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h1
    rw [Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [List.pairwise_map]
    refine (vfoldGroups_pairwise inputs i).imp_of_mem fun {j j'} hj hj' ⟨he, hlt⟩ ↦ ?_
    have h1 := vfoldGroups_lt hj
    have h2 := vfoldGroups_lt hj'
    rw [← he] at h2
    simp only [vfoldOut]
    rw [← he]
    exact apart_off_num (hnw j.1) (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h1)
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h2) (by decide) (by decide) (by omega)
  · rw [← hreg] at hp
    exact putAll_post hb (hap i) hq hp
  · rw [hk]
    simp [List.length_flatMap]

variable [Host]

/-- **The task's contract on the job's tasks.** -/
theorem vfold_taskSpec {R : LaneReps} {enc : GroupEnc R} {S' : Nat} (h : VFoldSpec R enc S') {y : SlotView}
    (hk : y.k = 12) {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq} {dst : Fin 3 → BitVec 64}
    {inp : BitVec 64 → Prop} (hdst : ∀ t, (dst t).toNat % 32 = 0)
    (hfit : ∀ t, EqFits eq (Vertical.nOutOf inputs t)) (hok : ∀ t, VInputOk (inputs t)) :
    SlotTaskSpec S' vFoldLabel y (vfoldTasks (vNOut inputs)).length
      (fun d ↦ VFoldEnvAt R inp d y.env inputs r eq dst) inp
      (fun i ↦ (List.finRange 3).flatMap fun t ↦ List.ofFn (vfoldValue inputs r eq i t))
      (fun i ↦ (vfoldGroups inputs i).map (vfoldOut dst))
      (fun i d ↦ ∀ j ∈ vfoldGroups inputs i,
        BytesAt d (vfoldOut dst j).1 (enc.enc (Vertical.foldGroup inputs (Vertical.splat r) j.1 j.2))) := by
  intro i hi
  refine specOrStop_mono (h inputs r eq dst i inp) (fun m ⟨hpre, hrsi, hrdx⟩ ↦ ?_) fun m m' _ hq ↦ ?_
  · rw [hk] at hpre
    unfold VFoldPre
    rw [hrsi]
    exact ⟨hpre, hrdx, hi, fun t ↦ ⟨hdst t, hfit t, hok t⟩⟩
  · unfold TaskPost at hq ⊢
    rw [hk]
    exact hq

/-- **`vertical::fold`'s job** (`VFoldJobSpec`): as `rms_jobSpec`, nine `ymm`s, the task's contract
with `S'` bytes of stack. -/
theorem vfold_jobSpec {R : LaneReps} {enc : GroupEnc R} {k : Nat} (hp : Placed VFoldCode.vfoldCode.code k)
    {rt : Runtime} {S S' dtp : Nat} {cell tb : BitVec 64} (htls : TlsGetAddrSpec rt S' tb)
    (hplt : PltJmp "__tls_get_addr") (hcell : tb + addrOf dtpoff = cell)
    (hcellNW : cell.toNat + 8 ≤ 2 ^ 64) (hS : S' + fr 9 ≤ S) (hv : VFoldSpec R enc S') :
    VFoldJobSpec R enc rt S dtp cell := by
  intro y vt inputs r eq dst inp hst hk hnw hdst hfit hok
  have hcl := vfold_taskSpec (inp := inp) (r := r) hv hk hdst hfit hok
  rw [← VFoldCode.vfoldCode_cl] at hcl
  exact slot_jobSpec (tc := VFoldCode.vfoldCode) hp VFoldCode.vfoldCode_entry htls hplt hcell hcellNW
    (by rw [VFoldCode.vfoldCode_m3]; exact hS) (by rw [hst, VFoldCode.vfoldCode_stride])
    (by rw [hk, VFoldCode.vfoldCode_m3]) hcl (vfold_outsOk enc hk hnw)

end

#guard_axioms vfold_jobSpec

end ProverAsm.Bus.X64.Products.Tramp
