module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Small

/-!
# `stack_offsets`: the sort's calls

`si_step` and `sd_step`: `insertion_sort_shift_left` below 21 sizes and `driftsort_main` from 21,
by their contracts (`InsertionSpec`, `DriftsortSpec`): the order's buffer, filled with `0..n`,
becomes the model's order (`sorted_eq_order`).

A callee entered 80 bytes below the entry's RSP sees three kinds of bytes, pairwise apart and each
apart from its stack (`apart_of_disj`): the frame above its return slot (`FrHi`), the bytes the
function only reads (`Mine`), and the order's buffer.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Model.Layout
open ProverAsm.Bus.X64.Coarsen (RtAt NewBlk)
open ProverX64V3Clmul.Verifier.MultilinearStackOffsets

set_option Elab.async false

@[expose] public section

sym_walk wSi := run code (jumpTable code) cuts si.i si.S

sym_walk wSd := run code (jumpTable code) cuts sd.i sd.S

/-- Two ranges whose bytes have disjoint properties are apart. -/
theorem apart_of_disj {P Q : BitVec 64 → Prop} {b b2 : BitVec 64} {n n2 : Nat} (hn : 0 < n)
    (hn2 : 0 < n2) (h1 : ∀ i < n, P (b + BitVec.ofNat 64 i)) (h2 : ∀ i < n2, Q (b2 + BitVec.ofNat 64 i))
    (hd : ∀ a, P a → Q a → False) : Apart b n b2 n2 := by
  refine Classical.byContradiction fun hap => ?_
  obtain ⟨a, ⟨h1', h2'⟩, h3, h4⟩ := common_of_not_apart hn hn2 hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1' h2'
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  exact hd _ (h1 i hi) (hj' ▸ h2 j hj)

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {sizes : List Nat}
  {m0 : MachineData}

/-- A byte of the frame above a callee's return slot. -/
def FrHi (m0 : MachineData) (a : BitVec 64) : Prop :=
  (rspOf m0).toNat - 72 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8

/-- A byte of the order's buffer, a block the function allocated. -/
def InBuf (σ0 : RtState) (m0 : MachineData) (σ : RtState) (a : BitVec 64) : Prop :=
  (σ0.own a ∨ Unm m0 a) ∧ ¬σ.own a

/-- The three kinds of bytes a callee sees. -/
def Kind (σ0 : RtState) (S : Nat) (m0 : MachineData) (σ : RtState) (a : BitVec 64) : Nat → Prop
  | 0 => FrHi m0 a
  | 1 => Mine σ0 S m0 a
  | _ => InBuf σ0 m0 σ a

/-- **Bytes of different kinds differ.** -/
theorem kind_disj (hpre : StackOffsetsPre rt S σ0 sizes m0) (hS : 80 ≤ S) {σ : RtState}
    {p q : Nat} (hpq : p ≠ q) (hp : p < 3) (hq : q < 3) (a : BitVec 64)
    (h1 : Kind σ0 S m0 σ a p) (h2 : Kind σ0 S m0 σ a q) : False := by
  have fr_mine : FrHi m0 a → Mine σ0 S m0 a → False := fun hf hm =>
    hm.2.2 (frame_stack hpre hS (by unfold FrHi at hf; omega) hf.2)
  have fr_buf : FrHi m0 a → InBuf σ0 m0 σ a → False := fun hf hb => by
    obtain ⟨hm, ho, -⟩ := frame_ok hpre hS (by unfold FrHi at hf; omega) hf.2
    rcases hb.1 with h | h
    · exact ho h
    · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  have mine_buf : Mine σ0 S m0 a → InBuf σ0 m0 σ a → False := fun hm hb => by
    rcases hb.1 with h | h
    · exact hm.2.1 h
    · exact hm.not_unm h
  match p, q, hp, hq with
  | 0, 0, _, _ | 1, 1, _, _ | 2, 2, _, _ => exact absurd rfl hpq
  | 0, 1, _, _ => exact fr_mine h1 h2
  | 1, 0, _, _ => exact fr_mine h2 h1
  | 0, 2, _, _ => exact fr_buf h1 h2
  | 2, 0, _, _ => exact fr_buf h2 h1
  | 1, 2, _, _ => exact mine_buf h1 h2
  | 2, 1, _, _ => exact mine_buf h2 h1

/-- **A callee's regions**: of one kind each, apart from its stack, none the runtime's. -/
theorem kind_offStack (hpre : StackOffsetsPre rt S σ0 sizes m0) (hS : 80 ≤ S) (hSr : Sr + 80 ≤ S)
    {σ : RtState} {d : MachineData} (hrt : RtAt rt σ0 m0 σ d)
    (hrsp : rspOf d = rspOf m0 - BitVec.ofNat 64 80) {b : BitVec 64} {n p : Nat} (hp : p < 3)
    (hn : 0 < n) (hnw : NoWrap b n) (hk : ∀ i < n, Kind σ0 S m0 σ (b + BitVec.ofNat 64 i) p) :
    OffStack d Sr b n ∧ ∀ i < n, ¬σ.own (off b i) := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h80 := Coarsen.rsp_sub (x := rspOf m0) (n := 80) (by omega)
  refine ⟨⟨hnw, ?_⟩, fun i hi ho => ?_⟩
  · have hsr : (rspOf d - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 80 - Sr := by
      rw [hrsp, Coarsen.rsp_sub (by rw [h80]; omega), h80]
    refine apart_of_disj (P := fun a => Kind σ0 S m0 σ a p) (Q := fun a => scratchRet m0 S a ∧ a.toNat < (rspOf m0).toNat - 72) hn
      (by omega) hk (fun i hi => ?_) fun a h1 h2 => ?_
    · have ht : (rspOf d - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i).toNat =
          (rspOf m0).toNat - 80 - Sr + i := by rw [toNat_add_ofNat _ _ (by omega), hsr]
      refine ⟨?_, by rw [ht]; omega⟩
      unfold scratchRet
      rw [inRange_iff (by rw [Coarsen.rsp_sub hS0]; omega), Coarsen.rsp_sub hS0, ht]
      omega
    · match p, hp, h1 with
      | 0, _, h => have h : FrHi m0 a := h; unfold FrHi at h; omega
      | 1, _, h => have h : Mine σ0 S m0 a := h; exact h.2.2 h2.1
      | 2, _, h =>
        have h : InBuf σ0 m0 σ a := h
        obtain ⟨hm, ho⟩ := stack_ok hpre h2.1
        rcases h.1 with h | h
        · exact ho h
        · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  · match p, hp, hk i hi with
    | 0, _, h =>
      have h : FrHi m0 _ := h
      exact frame_not_own hpre hS hrt (by unfold FrHi at h; omega) h.2 ho
    | 1, _, h => have h : Mine σ0 S m0 _ := h; exact mine_not_own hrt h ho
    | 2, _, h => have h : InBuf σ0 m0 σ _ := h; exact h.2 ho

end

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets
