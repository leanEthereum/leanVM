module

public import ProverAsm.Bus.X64.ProductsInto.Kernel.Stage

/-!
# `vertical::products_into`'s closure: its entry

From `KPre`: the entry's environment is well formed (`entry_wf`: the frame, the result and the
operands apart where one of them is written), its table words are `reduceNibbles`' (`tab_bytes`),
the six buffers are 32-aligned (`entry_bounds`), and the machine is at the entry cut (`entry_at`).
-/

namespace ProverAsm.Bus.X64.ProductsInto.Kernel

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement

@[expose] public section

/-- The entry's label regions. -/
abbrev klabs : List (Label × Nat) := [(".LCPI311_0", 32)]

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (m0 : MachineData) : Nat → BitVec 64 := entryG m0 392 klabs

/-- The table's address. -/
abbrev ktbl [Kraken.Labels] : BitVec 64 := (Kraken.label! ".LCPI311_0").toBitVec

/-- The entry's regions: the frame, the result, the four operands, the table. -/
def kregs [Kraken.Labels] (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(rspOf m0 - BitVec.ofNat 64 392, 400), (reg m0 .rdi, 192), (reg m0 .rsi, 192), (reg m0 .rdx, 192),
    (reg m0 .rcx, 192), (reg m0 .r8, 192), (ktbl, 32)]

/-- The facts of `KPre` the entry uses, over naturals. -/
structure KF [Kraken.Labels] (Sk : Nat) (m0 : MachineData) : Prop where
  sk : 392 ≤ Sk
  le : Sk ≤ (rspOf m0).toNat
  top : (rspOf m0).toNat + 8 ≤ 2 ^ 64
  stk : Mapped m0.dmem (rspOf m0 - BitVec.ofNat 64 Sk) (Sk + 8)
  /-- The result, the operands and the table: not wrapping, off the stack, mapped, 32-aligned. -/
  buf : ∀ q ∈ (kregs m0).drop 1, q.1.toNat + q.2 ≤ 2 ^ 64 ∧
    (q.1.toNat + q.2 ≤ (rspOf m0).toNat - Sk ∨ (rspOf m0).toNat + 8 ≤ q.1.toNat) ∧
    Mapped m0.dmem q.1 q.2 ∧ q.1.toNat % 32 = 0
  /-- The result apart from the operands and the table. -/
  res : ∀ q ∈ (kregs m0).drop 2, (reg m0 .rdi).toNat + 192 ≤ q.1.toNat ∨ q.1.toNat + q.2 ≤ (reg m0 .rdi).toNat

end

public section

section
variable [Host] {k Sk : Nat} {m0 : MachineData}

theorem g0_17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 392 := by
  rw [g0, entryG_low (by decide)]; rfl

theorem g0_reg (r : Reg64) : g0 m0 r.idx = m0.regs.get64 r := by
  rw [g0, entryG_low (by cases r <;> decide)]; exact fixedG_reg m0 392 r

theorem g0_18 : g0 m0 18 = ktbl := by
  unfold g0 entryG
  rw [dite_eq_left ⟨by decide, by simp [klabs]⟩]
  rfl

/-- The entry's regions. -/
theorem entry_regions {g : Nat → BitVec 64} (hg : ∀ j < 19, g j = g0 m0 j) {d : MachineData} :
    (entry.envAt k g d).regions = kregs m0 := by
  show [(g 17, 400), (g 5, 192), (g 4, 192), (g 3, 192), (g 2, 192), (g 8, 192), (g 18, 32)] = _
  rw [hg 17 (by decide), hg 5 (by decide), hg 4 (by decide), hg 3 (by decide), hg 2 (by decide),
    hg 8 (by decide), hg 18 (by decide), g0_17, g0_18]
  rw [show (5 : Nat) = Reg64.rdi.idx from rfl, show (4 : Nat) = Reg64.rsi.idx from rfl,
    show (3 : Nat) = Reg64.rdx.idx from rfl, show (2 : Nat) = Reg64.rcx.idx from rfl,
    show (8 : Nat) = Reg64.r8.idx from rfl, g0_reg, g0_reg, g0_reg, g0_reg, g0_reg]
  rfl


omit [Host] in
theorem mapped_of_bytesAt {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) :
    Mapped d a bs.length := fun i hi => by rw [h i hi]; rfl

omit [Host] in
theorem rsp_sub_toNat {n : Nat} (h : n ≤ (rspOf m0).toNat) :
    (rspOf m0 - BitVec.ofNat 64 n).toNat = (rspOf m0).toNat - n := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := (rspOf m0).isLt
  omega

/-- **`KPre`'s facts**, over naturals. -/
theorem kf_of {a b c d : Fin 8 → E} (hpre : ProverAsm.Bus.X64.ProductsInto.KPre Sk a b c d m0)
    (hSk : 392 ≤ Sk) : KF Sk m0 := by
  obtain ⟨-, ⟨hle, htop, hstk⟩, -, ⟨htb, ⟨htm, htw, htap⟩, hta⟩, hxa, hxb, hxc, hxd, hmd, hal, hap, hapt⟩ :=
    hpre
  have hs := rsp_sub_toNat (m0 := m0) hle
  have off : ∀ r ∈ [Reg64.rdi, .rsi, .rdx, .rcx, .r8], (reg m0 r).toNat + 192 ≤ 2 ^ 64 ∧
      ((reg m0 r).toNat + 192 ≤ (rspOf m0).toNat - Sk ∨ (rspOf m0).toNat + 8 ≤ (reg m0 r).toNat) ∧
      (reg m0 r).toNat % 32 = 0 := fun r hr => by
    obtain ⟨hal, hnw, hap⟩ := hal r hr
    unfold NoWrap at hnw
    unfold Apart at hap
    rw [hs] at hap
    exact ⟨hnw, by omega, hal⟩
  have hx8 : ∀ {p : BitVec 64} {v : Fin 8 → E}, ProverAsm.Bus.X64.ProductsInto.X8At m0.dmem p v →
      Mapped m0.dmem p 192 := fun h => by
    have := mapped_of_bytesAt h
    rwa [ProverAsm.Bus.X64.ProductsInto.x8Bytes_length] at this
  refine ⟨hSk, hle, htop, hstk, fun q hq => ?_, fun q hq => ?_⟩
  · simp only [kregs, List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨h1, h2, h3⟩ := off .rdi (by simp); exact ⟨h1, h2, hmd, h3⟩
    · obtain ⟨h1, h2, h3⟩ := off .rsi (by simp); exact ⟨h1, h2, hx8 hxa, h3⟩
    · obtain ⟨h1, h2, h3⟩ := off .rdx (by simp); exact ⟨h1, h2, hx8 hxb, h3⟩
    · obtain ⟨h1, h2, h3⟩ := off .rcx (by simp); exact ⟨h1, h2, hx8 hxc, h3⟩
    · obtain ⟨h1, h2, h3⟩ := off .r8 (by simp); exact ⟨h1, h2, hx8 hxd, h3⟩
    · have hl : (Bus.reduceNibbles ++ Bus.reduceNibbles).length = 32 := by decide
      simp only [ProverAsm.Bus.X64.ProductsInto.kernelTable] at htm htw htap hta
      rw [hl] at htm htw htap
      unfold NoWrap at htw
      unfold Apart at htap
      rw [show (stackOf m0 Sk).toNat = (rspOf m0).toNat - Sk from hs] at htap
      refine ⟨htw, ?_, htm, by simpa [tableAlign] using hta⟩
      show (Kraken.label! ".LCPI311_0").toBitVec.toNat + 32 ≤ _ ∨ _ ≤ (Kraken.label! ".LCPI311_0").toBitVec.toNat
      omega
  · simp only [kregs, List.drop_succ_cons, List.drop_zero, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · have := hap .rsi (by simp); unfold Apart at this; omega
    · have := hap .rdx (by simp); unfold Apart at this; omega
    · have := hap .rcx (by simp); unfold Apart at this; omega
    · have := hap .r8 (by simp); unfold Apart at this; omega
    · unfold Apart at hapt
      show (reg m0 .rdi).toNat + 192 ≤ ktbl.toNat ∨ ktbl.toNat + 32 ≤ (reg m0 .rdi).toNat
      exact hapt

end

end

end ProverAsm.Bus.X64.ProductsInto.Kernel
