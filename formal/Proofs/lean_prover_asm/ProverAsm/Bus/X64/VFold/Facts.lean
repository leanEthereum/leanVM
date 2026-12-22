module

public import ProverAsm.Bus.X64.VFold.Cuts
public import ProverAsm.Bus.X64.Products.Defs
public import ProverAsm.Bus.X64.ProductsInto.Facts

/-!
# `vertical::fold`'s task: what its cuts carry

- the regions the task writes (`outs`): the result and the groups it folds;
- the outer memory (`Out`, for `At2`): the stack below the frame; the regions it writes are the
  frame's heap part (`Hv`);
- the environment at the entry (`env_m0`), every object of it within the bytes the task reads,
  which are apart from the stack and from what it writes (`within_off`).
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees

set_option Elab.async false

@[expose] public section

/-- The regions the task writes: the result's 288 bytes at RDI and the groups it folds. -/
def outs (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64) (i : Nat) (m0 : MachineData) :
    List (BitVec 64 × Nat) :=
  (reg m0 .rdi, 288) :: (vfoldGroups inputs i).map (vfoldOut dst)

/-- The stack below the frame: `At2`'s outer memory. -/
def Out (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 48) a

/-- The frame's heap part: the regions the task writes. -/
def Hv (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64) (i : Nat) (m0 : MachineData) :
    (Nat → BitVec 64) → BitVec 64 → Prop :=
  fun _ => InRegions (outs inputs dst i m0)

section
variable [Host] {R : LaneReps} {S : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData}

/-- The entry state, unpacked. -/
theorem pre_parts (hpre : VFoldPre R S inputs r eq dst i inp m0) :
    m0.df = false ∧ StackOk m0 S ∧ (rspOf m0).toNat % 16 = 8 ∧
      RodataPre S productsRodata (outs inputs dst i m0) m0 ∧
      GotAt m0 S (outs inputs dst i m0) ["memcpy", "memset"] ∧
      Reads inp (fun d ↦ VFoldEnvAt R inp d (reg m0 .rsi) inputs r eq dst) m0.dmem ∧
      (∀ q ∈ outs inputs dst i m0, Mapped m0.dmem q.1 q.2 ∧ OffStack m0 S q.1 q.2) ∧
      (outs inputs dst i m0).Pairwise (fun a b ↦ Apart a.1 a.2 b.1 b.2) ∧
      (∀ p, inp p → ¬scratchRet m0 S p ∧ ¬InRegions (outs inputs dst i m0) p) ∧
      (reg m0 .rdx).toNat = i ∧ i < (vfoldTasks (vNOut inputs)).length ∧
      ∀ t, (dst t).toNat % 32 = 0 ∧ EqFits eq (Vertical.nOutOf inputs t) ∧ VInputOk (inputs t) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, h10, h11, h12⟩ := hpre
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

theorem stack_facts (hpre : VFoldPre R S inputs r eq dst i inp m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨(pre_parts hpre).2.1.1, (pre_parts hpre).2.1.2.1⟩

theorem rsp_sub_toNat (hpre : VFoldPre R S inputs r eq dst i inp m0) {n : Nat} (hn : n ≤ S) :
    (rspOf m0 - BitVec.ofNat 64 n).toNat = (rspOf m0).toNat - n :=
  ProverAsm.Commit.X64.toNat_sub_ofNat (by have := (stack_facts hpre).1; omega)

theorem Out_iff (hpre : VFoldPre R S inputs r eq dst i inp m0) (hS : 48 ≤ S) {a : BitVec 64} :
    Out S m0 a ↔ (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 48 := by
  have := stack_facts hpre
  unfold Out
  rw [inRange_iff (by rw [rsp_sub_toNat hpre le_rfl]; omega), rsp_sub_toNat hpre le_rfl]
  omega

theorem scratchRet_iff (hpre : VFoldPre R S inputs r eq dst i inp m0) {a : BitVec 64} :
    scratchRet m0 S a ↔ (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := by
  have := stack_facts hpre
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub_toNat hpre le_rfl]; omega), rsp_sub_toNat hpre le_rfl]
  omega

/-- **The environment at the entry.** -/
theorem env_m0 (hpre : VFoldPre R S inputs r eq dst i inp m0) :
    VFoldEnvAt R inp m0.dmem (reg m0 .rsi) inputs r eq dst :=
  (pre_parts hpre).2.2.2.2.2.1 _ fun _ _ => rfl

/-- A byte the task reads: not on the stack (its frame included), not outer memory, in no region
the task writes. -/
theorem inp_off (hpre : VFoldPre R S inputs r eq dst i inp m0) (hS : 48 ≤ S) {p : BitVec 64}
    (h : inp p) : ¬scratchRet m0 S p ∧ ¬Out S m0 p ∧ ¬InRegions (outs inputs dst i m0) p := by
  obtain ⟨h1, h2⟩ := (pre_parts hpre).2.2.2.2.2.2.2.2.1 p h
  refine ⟨h1, fun ho => h1 ?_, h2⟩
  rw [Out_iff hpre hS] at ho
  rw [scratchRet_iff hpre]
  omega

/-- **An object within the bytes the task reads**: apart from the stack (the frame and the
callees' stack included) and from each region the task writes, not outer memory. -/
theorem within_off (hpre : VFoldPre R S inputs r eq dst i inp m0) (hS : 48 ≤ S) {a : BitVec 64}
    {n : Nat} (hw : Within inp a n) (hnw : NoWrap a n) (hn : 0 < n) :
    Apart a n (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      (∀ q ∈ outs inputs dst i m0, NoWrap q.1 q.2 → 0 < q.2 → Apart a n q.1 q.2) ∧
      ∀ j < n, ¬Out S m0 (a + BitVec.ofNat 64 j) := by
  have hsf := stack_facts hpre
  unfold NoWrap at hnw
  have hj : ∀ j < n, (a + BitVec.ofNat 64 j).toNat = a.toNat + j := fun j hj =>
    toNat_add_ofNat _ _ (by omega)
  refine ⟨?_, fun q hq hqn hq0 => ?_, fun j hj' => (inp_off hpre hS (hw j hj')).2.1⟩
  · by_contra h
    obtain ⟨x, hx1, hx2⟩ := common_of_not_apart hn (by omega) h
    rw [rsp_sub_toNat hpre le_rfl] at hx2
    have := (inp_off hpre hS (hw (x.toNat - a.toNat) (by omega))).1
    rw [scratchRet_iff hpre, hj _ (by omega)] at this
    omega
  · by_contra h
    unfold NoWrap at hqn
    obtain ⟨x, hx1, hx2⟩ := common_of_not_apart hn hq0 h
    have := (inp_off hpre hS (hw (x.toNat - a.toNat) (by omega))).2.2
    refine this ⟨q, hq, (inRange_iff hqn).mpr ?_⟩
    rw [hj _ (by omega)]
    omega

omit [Host] in
/-- The bytes of a `usize` are data memory. -/
theorem UsizeAt.mapped {d : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) : Mapped d a 8 :=
  fun j hj => by
    rw [h.2 j (by rw [NativeRustc.length_wordBytes]; exact hj)]; rfl

omit [Host] in
/-- Consecutive `usize`s are data memory. -/
theorem mapped_words {d : DataMem} {a : BitVec 64} {k : Nat} (h : ∀ w < k, ∃ n, UsizeAt d (off a (8 * w)) n) :
    Mapped d a (8 * k) := fun j hj => by
  obtain ⟨n, hn⟩ := h (j / 8) (by omega)
  have := UsizeAt.mapped hn (j % 8) (by omega)
  rwa [off, addr_add, show 8 * (j / 8) + j % 8 = j by omega] at this

end

end

end ProverAsm.Bus.X64.VFold
