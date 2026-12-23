module

public import ProverAsm.Bus.X64.Sort.Sort8K.Code
public import ProverAsm.Bus.X64.Sort.Move
public import ProverAsm.Contract.Sort.Unstable
public import Elf.X64.Sym.Cfg.Rt

/-!
# `sort8_stable`: its entry and the memory it writes

`sort8_stable` (`Sort8Spec`) writes its frame (the 40 bytes below the return address), the scratch at RDX and `dst`
at RSI; `v`'s 128 bytes at RDI it only reads. `entry_at`: the entry cut, its regions the frame, `v`, `dst`, the
scratch. No memory is outer (`NoOut`); besides the frame, the function writes `dst` and the scratch (`Wr`).

The elements: `At` reads an element's 16 bytes only (`Local`), which are data memory (`ElemMapped`).
-/

namespace ProverAsm.Bus.X64.Sort.Sort8K

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort
open ProverAsm.Commit.X64 (wfro_of)
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

/-- No outer memory. -/
abbrev NoOut : BitVec 64 → Prop := fun _ => False

/-- The memory the function writes besides its frame: `dst`'s and the scratch's 128 bytes. -/
def Wr (m0 : MachineData) : (Nat → BitVec 64) → BitVec 64 → Prop :=
  fun _ a => InRange (reg m0 .rsi) 128 a ∨ InRange (reg m0 .rdx) 128 a

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (m0 : MachineData) : Nat → BitVec 64 := entryG m0 40 []

/-- The facts at the entry: the direction flag clear, the runtime's invariant. -/
def PE (rt : Runtime) (σ : RtState) : (Nat → BitVec 64) → MachineData → Prop :=
  fun _ d => d.df = false ∧ rt.Inv σ d.dmem

section
variable [Host] {α : Type} {rt : Runtime} {S : Nat} {σ : RtState} {At : DataMem → BitVec 64 → α → Prop}
  {xs : List α} {m0 : MachineData} {k : Nat}

theorem g0_reg (r : Reg64) : g0 m0 r.idx = m0.regs.get64 r := by
  rw [g0, entryG_low (by cases r <;> decide)]; exact fixedG_reg m0 40 r

theorem g0_17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 40 := by
  rw [g0, entryG_low (by decide)]; rfl

/-- The stack's bounds at the entry. -/
theorem stack_facts (hpre : Sort8Pre rt S σ At 16 xs m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨hpre.1.1.1, hpre.1.1.2.1⟩

/-- A byte of the frame, the 48 bytes from 40 below the entry's RSP: on the stack, data memory, not the runtime's. -/
theorem frame_ok (hpre : Sort8Pre rt S σ At 16 xs m0) (hS : 40 ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - 40 ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) :
    scratchRet m0 S a ∧ (m0.dmem.get? a).isSome ∧ ¬σ.own a := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hsr : scratchRet m0 S a := by
    unfold scratchRet
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega
  refine ⟨hsr, ?_, hpre.1.2.2.2.1 a hsr⟩
  unfold scratchRet at hsr
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at hsr
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by rw [rsp_sub hS0]; omega) (by rw [rsp_sub hS0]; omega)
  exact hpre.1.1.2.2 i hi

/-- A range off the stack is apart from the frame. -/
theorem apart_frame (hpre : Sort8Pre rt S σ At 16 xs m0) (hS : 40 ≤ S) {b : BitVec 64} {n : Nat}
    (h : OffStack m0 S b n) : Apart (rspOf m0 - BitVec.ofNat 64 40) 48 b n := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have h2 := h.2
  unfold Apart at h2 ⊢
  rw [rsp_sub hS0] at h2
  rw [rsp_sub (by omega)]
  omega

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 40, 48), (reg m0 .rdi, 128), (reg m0 .rsi, 128), (reg m0 .rdx, 128)] := by
  show [(g0 m0 17, 48), (g0 m0 5, 128), (g0 m0 4, 128), (g0 m0 3, 128)] = _
  rw [g0_17, show (5 : Nat) = Reg64.rdi.idx from rfl, g0_reg, show (4 : Nat) = Reg64.rsi.idx from rfl, g0_reg,
    show (3 : Nat) = Reg64.rdx.idx from rfl, g0_reg]

/-- The three areas: `dst`, the scratch, `v`, each off the stack, none of the runtime's, pairwise apart. -/
theorem areas (hpre : Sort8Pre rt S σ At 16 xs m0) :
    OffStack m0 S (reg m0 .rsi) 128 ∧ OffStack m0 S (reg m0 .rdx) 128 ∧ OffStack m0 S (reg m0 .rdi) 128 ∧
      Apart (reg m0 .rsi) 128 (reg m0 .rdx) 128 ∧ Apart (reg m0 .rsi) 128 (reg m0 .rdi) 128 ∧
      Apart (reg m0 .rdx) 128 (reg m0 .rdi) 128 := by
  obtain ⟨-, -, -, -, -, ⟨hoff, hpw⟩, -⟩ := id hpre
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hpw
  exact ⟨(hoff (reg m0 .rsi, 8 * 16) (by simp)).1, (hoff (reg m0 .rdx, 8 * 16) (by simp)).1,
    (hoff (reg m0 .rdi, 8 * 16) (by simp)).1, hpw.1.1, hpw.1.2, hpw.2⟩

/-- **The entry's environment is well formed.** -/
theorem entry_wf (hmap : ElemMapped At 16) (hpre : Sort8Pre rt S σ At 16 xs m0) (hS : 40 ≤ S) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  obtain ⟨-, hlen, hv, hdst, hscr, -, -⟩ := id hpre
  obtain ⟨hD, hC, hV, hDC, hDV, hCV⟩ := areas hpre
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hv128 : Mapped m0.dmem (reg m0 .rdi) 128 := by
    have := ElemsAt.mapped hmap hv; rwa [hlen] at this
  refine wfro_of (fun x hx => ?_) (fun x hx => ?_) ?_ <;> rw [entry_regions] at *
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · unfold NoWrap; rw [rsp_sub (by omega)]; omega
    · exact hV.1
    · exact hD.1
    · exact hC.1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · intro i hi
      have ht : (rspOf m0 - BitVec.ofNat 64 40 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 40 + i := by
        rw [toNat_add_ofNat _ _ (by rw [rsp_sub (by omega)]; omega), rsp_sub (by omega)]
      exact (frame_ok hpre hS (by rw [ht]; omega) (by rw [ht]; omega)).2.1
    · exact hv128
    · exact hdst
    · exact hscr
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    refine ⟨⟨apart_frame hpre hS hV, apart_frame hpre hS hD, apart_frame hpre hS hC⟩, ⟨?_, ?_⟩, hDC⟩
    · unfold Apart at hDV ⊢; omega
    · unfold Apart at hCV ⊢; omega

/-- **At the entry.** -/
theorem entry_at (hmap : ElemMapped At 16) (hpre : Sort8Pre rt S σ At 16 xs m0) (hS : 40 ≤ S) :
    At2 k m0 40 NoOut (Wr m0) entry (PE rt σ) (g0 m0) ⟨m0, Host.addrOf k⟩ :=
  At2.entry2 (fsz := 40) (rest := [(5, 128), (4, 128), (3, 128)]) (labs := []) (lw := []) (ret := 0) (ro := [1])
    (entry_wf hmap hpre hS) (fun w hw => by cases hw) (fun _ _ _ _ _ _ h => h)
    ⟨hpre.2.2.2.2.2.2, hpre.1.2.1⟩

end

end

end ProverAsm.Bus.X64.Sort.Sort8K
