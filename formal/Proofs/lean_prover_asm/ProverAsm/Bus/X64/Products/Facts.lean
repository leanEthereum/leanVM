module

public import ProverAsm.Bus.X64.Products.Cuts
public import ProverAsm.Bus.X64.Products.Defs
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Runtime.X64.GotSlots

/-!
# `gkr::prove_products_with`: what its cuts carry

- the outer memory (`Out`, for `At2`): the runtime's memory at the entry and the stack below the
  frame; the frame's heap part (`Hp`) the runtime's memory at the entry and what was not data
  memory then (the blocks the function allocates);
- the local area's base (`LocOk`): 64-aligned, at most 63 bytes below the frame's 48;
- the entry state's facts the frame needs, from `ProductsPre`'s `RtPre`: the stack (`StackOk`),
  the GOT slots (`got_facts`);
- `Base`: what every cut from `f` on carries.
-/

namespace ProverAsm.Bus.X64.Products

open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement.Bus.X64

set_option Elab.async false

@[expose] public section

/-! ## Memory -/

/-- The outer memory: the runtime's at the entry and the stack below the frame. -/
def Out (σ0 : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 48) a

/-- The frame's heap part: the runtime's memory at the entry and what was not data memory then. -/
def Hp (σ0 : RtState) (m0 : MachineData) : (Nat → BitVec 64) → BitVec 64 → Prop :=
  fun _ a => σ0.own a ∨ Unm m0 a

/-- The local area's base: 64-aligned, its 3072 bytes below the frame's 48, at most 63 bytes
lower. -/
def LocOk (m0 : MachineData) (l : BitVec 64) : Prop :=
  l.toNat % 64 = 0 ∧ l.toNat + 3120 ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat ≤ l.toNat + 3183

/-! ## The stack -/

section
variable {S : Nat} {m0 : MachineData}

theorem rsp_sub_toNat (hs : StackOk m0 S) {n : Nat} (hn : n ≤ S) :
    (rspOf m0 - BitVec.ofNat 64 n).toNat = (rspOf m0).toNat - n :=
  toNat_sub_ofNat (by have := hs.1; omega)

theorem scratchRet_iff (hs : StackOk m0 S) {a : BitVec 64} :
    scratchRet m0 S a ↔ (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := by
  have := hs.1
  have := hs.2.1
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub_toNat hs le_rfl]; omega), rsp_sub_toNat hs le_rfl]
  omega

theorem scratch_iff (hs : StackOk m0 S) {a : BitVec 64} :
    scratch m0 S a ↔ (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat := by
  have := hs.1
  have := hs.2.1
  unfold scratch
  rw [inRange_iff (by rw [rsp_sub_toNat hs le_rfl]; omega), rsp_sub_toNat hs le_rfl]
  omega

theorem below_iff (hs : StackOk m0 S) (hS : 48 ≤ S) {a : BitVec 64} :
    InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 48) a ↔
      (rspOf m0).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat - 48 := by
  have := hs.1
  have := hs.2.1
  rw [inRange_iff (by rw [rsp_sub_toNat hs le_rfl]; omega), rsp_sub_toNat hs le_rfl]
  omega

/-- A range of the stack: data memory at the entry. -/
theorem stack_mapped (hs : StackOk m0 S) {b : BitVec 64} {n : Nat}
    (h1 : (rspOf m0).toNat - S ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m0).toNat + 8) :
    Mapped m0.dmem b n := by
  have := hs.1
  have := hs.2.1
  intro i hi
  have e : b + BitVec.ofNat 64 i =
      rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (b.toNat - ((rspOf m0).toNat - S) + i) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by rw [rsp_sub_toNat hs le_rfl]; omega),
      rsp_sub_toNat hs le_rfl]
    omega
  rw [e]
  exact hs.2.2 _ (by omega)

end

/-! ## Mapped words -/

/-- A `usize`'s 8 bytes are data memory. -/
theorem UsizeAt.mapped {d : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) : Mapped d a 8 :=
  fun i hi => by rw [bytes_of_usizeAt h i hi]; rfl

/-- `Mapped` of consecutive pieces. -/
theorem Mapped.append {d : DataMem} {a : BitVec 64} {n n' : Nat} (h : Mapped d a n)
    (h' : Mapped d (off a n) n') : Mapped d a (n + n') := fun i hi => by
  by_cases hin : i < n
  · exact h i hin
  · have := h' (i - n) (by omega)
    rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, show n + (i - n) = i by omega] at this

theorem off_off (a : BitVec 64) (i j : Nat) : off (off a i) j = off a (i + j) := by
  rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A `Vec`'s 24 bytes are data memory. -/
theorem VecAt.mapped {d : DataMem} {a p : BitVec 64} {n : Nat} (h : VecAt d a p n) : Mapped d a 24 := by
  obtain ⟨_, h0, h8, h16, -⟩ := h
  exact Mapped.append (Mapped.append (UsizeAt.mapped h0) (UsizeAt.mapped h8))
    (n' := 8) (UsizeAt.mapped h16)

/-- A `Leaves`' 96 bytes are data memory. -/
theorem LeavesAt.mapped {d : DataMem} {p : BitVec 64} {b : LeavesBufs} {l : LeafVecs}
    (h : LeavesAt d p b l) : Mapped d p 96 := by
  obtain ⟨⟨⟨h0, -⟩, -⟩, ⟨⟨h1, -⟩, -⟩, ⟨⟨h2, -⟩, -⟩, h3, -, -⟩ := h
  exact Mapped.append (Mapped.append (Mapped.append (VecAt.mapped h0) (VecAt.mapped h1))
    (n' := 24) (VecAt.mapped h2)) (n' := 24) (VecAt.mapped h3)

/-! ## The entry state -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

theorem pre_rt (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) : RtPre rt S σ0 m0 :=
  hpre.2.2.1

theorem pre_df (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) : m0.df = false := hpre.1

theorem pre_stack (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) : StackOk m0 S :=
  (pre_rt hpre).1

omit [Host] in
theorem gots_sublist : gots.Sublist runtimeSyms := by decide

/-- The `Leaves`' region: 288 bytes at RSI. -/
abbrev leavesR (m0 : MachineData) : BitVec 64 × Nat := (reg m0 .rsi, 288)

/-- The `Leaves`: off the stack, none of the runtime's, apart from its GOT slots. -/
theorem leaves_region (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) :
    OffStack m0 S (reg m0 .rsi) 288 ∧ (∀ i < 288, ¬σ0.own (off (reg m0 .rsi) i)) ∧
      GotApart (reg m0 .rsi) 288 :=
  hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 (leavesR m0) (by simp [ProductsArgs.regions, leavesBytes])

/-- The `Leaves`' 288 bytes are data memory. -/
theorem leaves_mapped (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) :
    Mapped m0.dmem (reg m0 .rsi) 288 := by
  have h := hpre.2.2.2.2.2.1
  have h0 := LeavesAt.mapped (h 0).1
  have h1 := LeavesAt.mapped (h 1).1
  have h2 := LeavesAt.mapped (h 2).1
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.mul_zero, leavesBytes] at h0 h1 h2
  rw [off, BitVec.add_zero] at h0
  exact Mapped.append (Mapped.append h0 h1) h2

/-- The GOT slots: their words, apart from the stack and the `Leaves`, none of the runtime's. -/
theorem got_facts (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) :
    GotAt m0 S [leavesR m0] gots ∧ ∀ l ∈ gots, ∀ i < 8, ¬σ0.own (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨hos, hown, hga⟩ := leaves_region hpre
  have := gotAt_of_regions (pre_rt hpre) (rs := [leavesR m0])
    ⟨by simp only [List.mem_singleton, forall_eq]; exact ⟨hos, hown, hga⟩, by simp⟩ gots_sublist
  simpa using this

/-- **A frame byte**: data memory at the entry, not outer memory. -/
theorem frame_ok (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 48 ≤ S) {x : BitVec 64}
    (h1 : (rspOf m0).toNat - 48 ≤ x.toNat) (h2 : x.toNat < (rspOf m0).toNat + 8) :
    (m0.dmem.get? x).isSome ∧ ¬Out σ0 S m0 x := by
  have hs := pre_stack hpre
  have := hs.1
  have hx : scratchRet m0 S x := (scratchRet_iff hs).mpr ⟨by omega, h2⟩
  have hm : (m0.dmem.get? x).isSome := by
    simpa using stack_mapped hs (b := x) (n := 1) (by omega) (by omega) 0 (by omega)
  refine ⟨hm, fun h => h.elim ((pre_rt hpre).2.2.2.1 x hx) fun h => ?_⟩
  rw [below_iff hs hS] at h
  omega

/-- **A GOT byte** is not outer memory. -/
theorem got_not_out (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 48 ≤ S) {l : Label}
    (hl : l ∈ gots) {i : Nat} (hi : i < 8) : ¬Out σ0 S m0 (gotAddr l + BitVec.ofNat 64 i) := by
  have hs := pre_stack hpre
  obtain ⟨hg, hown⟩ := got_facts hpre
  obtain ⟨-, hnw, hap, -⟩ := hg.1 l hl
  refine fun h => h.elim (hown l hl i hi) fun h => ?_
  unfold Apart at hap
  unfold NoWrap at hnw
  rw [rsp_sub_toNat hs le_rfl] at hap
  rw [below_iff hs hS, toNat_add_ofNat _ _ (by omega)] at h
  have := hs.1
  omega

/-- **A `Leaves` byte** is not outer memory. -/
theorem leaves_not_out (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 48 ≤ S) {i : Nat}
    (hi : i < 288) : ¬Out σ0 S m0 (reg m0 .rsi + BitVec.ofNat 64 i) := by
  have hs := pre_stack hpre
  obtain ⟨⟨hnw, hap⟩, hown, -⟩ := leaves_region hpre
  refine fun h => h.elim (hown i hi) fun h => ?_
  unfold Apart at hap
  unfold NoWrap at hnw
  rw [rsp_sub_toNat hs le_rfl] at hap
  rw [below_iff hs hS, toNat_add_ofNat _ _ (by omega)] at h
  have := hs.1
  omega

/-- A range of the stack below the frame: data memory, apart from the frame, the `Leaves` and the
GOT slots, outer memory. -/
theorem stack_fresh (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 48 ≤ S) {d : MachineData}
    (hk : Kept m0.dmem d.dmem) {b : BitVec 64} {n : Nat} (h1 : (rspOf m0).toNat - S ≤ b.toNat)
    (h2 : b.toNat + n ≤ (rspOf m0).toNat - 48) :
    Mapped d.dmem b n ∧ NoWrap b n ∧ Apart b n (rspOf m0 - BitVec.ofNat 64 48) 56 ∧
      Apart b n (reg m0 .rsi) 288 ∧
      (∀ l ∈ gots, Apart b n (gotAddr l) 8) ∧ ∀ i < n, Out σ0 S m0 (b + BitVec.ofNat 64 i) := by
  have hs := pre_stack hpre
  have := hs.1
  have := hs.2.1
  have h48 := rsp_sub_toNat hs (n := 48) hS
  obtain ⟨⟨-, hlap⟩, -, -⟩ := leaves_region hpre
  unfold Apart at hlap
  rw [rsp_sub_toNat hs le_rfl] at hlap
  refine ⟨fun i hi => hk _ (stack_mapped hs (by omega) (by omega) i hi), by unfold NoWrap; omega,
    by unfold Apart; rw [h48]; omega, by unfold Apart; omega, fun l hl => ?_, fun i hi => .inr ?_⟩
  · obtain ⟨-, hnw, hap, -⟩ := (got_facts hpre).1.1 l hl
    unfold Apart at hap ⊢
    rw [rsp_sub_toNat hs le_rfl] at hap
    omega
  · rw [below_iff hs hS, toNat_add_ofNat _ _ (by omega)]; omega

end

/-! ## The cuts' common facts -/

/-- What every cut from `f` on carries: the direction flag clear, the local area at ghost 24 and the
return slot 8 below it. -/
structure Base (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  loc : LocOk m0 (g 24)
  ret : g 25 = g 24 - BitVec.ofNat 64 8

end

end ProverAsm.Bus.X64.Products
