module

public import NativeRustcVmArm.Top.VerifyExecution.Keep

/-!
# `verify_execution`: `keccak_phase`'s areas

The regions `keccak_phase` writes (the `TState`, the two scratch areas, the column claims, the
Keccak output) and reads (the proof area, the tables' evaluations, the round constants, `RMFE_PROJECT`,
`KECCAK_RHO`) are data memory, the written ones and the stack pairwise apart and apart from the
read ones (`At.keccakAreas`).
-/

namespace NativeRustcVmArm.Top.VerifyExecution

open NativeRustcArm NativeRustcArm.Sym
open NativeRustcVm.Transcript
open NativeRustcVm (Region)
local notation "Ap" => NativeRustcVm.Apart
open NativeVm.Model (TState)

public section

variable [Labels] {a : Region} {m0 st : MachineData}

theorem projectAddr_eq : projectAddr = rodataAddr .rmfeProject := rfl
theorem rhoAddr_eq : rhoAddr = rodataAddr .keccakRho := rfl

/-- A read-only item apart from a range apart from all of them. -/
theorem itemApart {x : BitVec 64} {n : Nat} (h : RodataApart x n) :
    Ap x n rcAddr 192 ∧ Ap x n projectAddr 128 ∧ Ap x n rhoAddr 100 := by
  have h1 := h .keccakRC
  have h2 := h .rmfeProject
  have h3 := h .keccakRho
  rw [keccakRC_length] at h1
  rw [rmfeProject_length] at h2
  rw [keccakRho_length] at h3
  exact ⟨h1, h2, h3⟩

/-- The read-only items apart from the stack below SP. -/
theorem itemStack {m : MachineData} {N : Nat} (h : RodataAt m N) :
    Ap rcAddr 192 (stackBelow m N) N ∧ Ap projectAddr 128 (stackBelow m N) N ∧
      Ap rhoAddr 100 (stackBelow m N) N := by
  have h1 := NativeRustcVm.RodataAt.apart h .keccakRC
  have h2 := NativeRustcVm.RodataAt.apart h .rmfeProject
  have h3 := NativeRustcVm.RodataAt.apart h .keccakRho
  rw [keccakRC_length] at h1
  rw [rmfeProject_length] at h2
  rw [keccakRho_length] at h3
  exact ⟨h1, h2, h3⟩

/-- The read-only items are data memory, not wrapping. -/
theorem itemOk {m : MachineData} {N : Nat} (h : RodataAt m N) :
    Region.Ok m.dmem ⟨rcAddr, 192⟩ ∧ Region.Ok m.dmem ⟨projectAddr, 128⟩ ∧
      Region.Ok m.dmem ⟨rhoAddr, 100⟩ := by
  have b1 := NativeRustcVm.RodataAt.bytesAt h .keccakRC
  have b2 := NativeRustcVm.RodataAt.bytesAt h .rmfeProject
  have b3 := NativeRustcVm.RodataAt.bytesAt h .keccakRho
  have n1 := NativeRustcVm.RodataAt.noWrap h .keccakRC
  have n2 := NativeRustcVm.RodataAt.noWrap h .rmfeProject
  have n3 := NativeRustcVm.RodataAt.noWrap h .keccakRho
  have m1 := b1.mapped
  have m2 := b2.mapped
  have m3 := b3.mapped
  rw [keccakRC_length] at n1 m1
  rw [rmfeProject_length] at n2 m2
  rw [keccakRho_length] at n3 m3
  exact ⟨⟨m1, n1⟩, ⟨m2, n2⟩, ⟨m3, n3⟩⟩

/-- A working-area range apart from the proof area. -/
theorem Geo.apartWA (g : Geo a m0) {o n : Nat} (ho : o < 801568) (hn : o + n ≤ 801568) :
    Ap (m0.regs.X4.toBitVec + BitVec.ofNat 64 o) n a.addr a.size := by
  have := g.aw
  show _ ∨ _
  rw [g.wAddr ho]
  omega

private abbrev keccakWritten (m : MachineData) : List Region :=
  let w := m.regs.X4.toBitVec
  [⟨m.regs.X0.toBitVec, 688⟩, ⟨off w 311072, 205824⟩, ⟨off w 779040, 22528⟩,
    ⟨off w 125096, 97288⟩, ⟨off w 222384, 1608⟩]

private abbrev keccakRead (a : Region) (m : MachineData) : List Region :=
  [a, ⟨off m.regs.X4.toBitVec 113288, 11808⟩, rcRegion, projectRegion, rhoRegion]

private theorem keccakMapped (h : At m0 st) (g : Geo a m0) {s : TState}
    (hts : TStateAt st.dmem m0.regs.X0.toBitVec a s) {N : Nat} (hN : N ≤ 18304) :
    ∀ r ∈ keccakWritten m0 ++ keccakRead a m0, Region.Ok st.dmem r := by
  obtain ⟨o1, o2, o3⟩ := itemOk (h.rodataAt g hN)
  intro r hr
  simp only [keccakWritten, keccakRead, List.mem_append, List.mem_cons,
    List.mem_nil_iff, or_false] at hr
  rcases hr with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl)
  · exact hts.footprint.1
  · exact h.readable g (o := 311072) (n := 205824) (by omega) (by omega)
  · exact h.readable g (o := 779040) (n := 22528) (by omega) (by omega)
  · exact h.readable g (o := 125096) (n := 97288) (by omega) (by omega)
  · exact h.readable g (o := 222384) (n := 1608) (by omega) (by omega)
  · exact hts.footprint.2.1
  · exact h.readable g (o := 113288) (n := 11808) (by omega) (by omega)
  · exact o1
  · exact o2
  · exact o3

private theorem keccakWriteApart (h : At m0 st) (g : Geo a m0) {N : Nat} (hN : N ≤ 18304) :
    NativeRustcVm.Disjoint (stackRegion st N :: keccakWritten m0) := by
  let w := m0.regs.X4.toBitVec
  let t := m0.regs.X0.toBitVec
  have wSt : ∀ {o n : Nat}, o < 801568 → o + n ≤ 801568 →
      Ap (stackBelow st N) N (off w o) n := fun ho hn ↦ (h.offStack g ho hn hN).symm
  have tW : ∀ {o n : Nat}, o < 801568 → o + n ≤ 801568 →
      Ap t 688 (off w o) n := fun ho hn ↦ (g.apartWT ho hn).symm
  apply NativeRustcVm.disjoint_cons_iff.mpr
  refine ⟨?_, disjoint_five (tW (o := 311072) (n := 205824) (by omega) (by omega))
    (tW (o := 779040) (n := 22528) (by omega) (by omega))
    (tW (o := 125096) (n := 97288) (by omega) (by omega))
    (tW (o := 222384) (n := 1608) (by omega) (by omega))
    (g.apartW (o := 311072) (n := 205824) (o' := 779040) (n' := 22528) (by omega) (by omega) (by omega))
    (g.apartW (o := 311072) (n := 205824) (o' := 125096) (n' := 97288) (by omega) (by omega) (by omega))
    (g.apartW (o := 311072) (n := 205824) (o' := 222384) (n' := 1608) (by omega) (by omega) (by omega))
    (g.apartW (o := 779040) (n := 22528) (o' := 125096) (n' := 97288) (by omega) (by omega) (by omega))
    (g.apartW (o := 779040) (n := 22528) (o' := 222384) (n' := 1608) (by omega) (by omega) (by omega))
    (g.apartW (o := 125096) (n := 97288) (o' := 222384) (n' := 1608) (by omega) (by omega) (by omega))⟩
  intro r hr
  simp only [keccakWritten, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact (h.tstateOk g hN).1.symm
  · exact wSt (o := 311072) (n := 205824) (by omega) (by omega)
  · exact wSt (o := 779040) (n := 22528) (by omega) (by omega)
  · exact wSt (o := 125096) (n := 97288) (by omega) (by omega)
  · exact wSt (o := 222384) (n := 1608) (by omega) (by omega)

private theorem apartKeccakReads {x : BitVec 64} {n : Nat}
    (ha : Ap x n a.addr a.size) (he : Ap x n (off m0.regs.X4.toBitVec 113288) 11808)
    (hc : Ap x n rcAddr 192) (hp : Ap x n projectAddr 128) (hr : Ap x n rhoAddr 100) :
    ∀ r ∈ keccakRead a m0, Ap x n r.addr r.size := by
  intro r hm
  simp only [keccakRead, List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact ha
  · exact he
  · exact hc
  · exact hp
  · exact hr

private theorem keccakWorkReadApart (g : Geo a m0) {o n : Nat}
    (ho : o < 801568) (hn : o + n ≤ 801568) (he : o + n ≤ 113288 ∨ 125096 ≤ o) :
    ∀ r ∈ keccakRead a m0, Ap (off m0.regs.X4.toBitVec o) n r.addr r.size := by
  obtain ⟨hrc, hproject, hrho⟩ := itemApart (g.rodataApart ho hn)
  exact apartKeccakReads (g.apartWA ho hn) (g.apartW ho (by omega) he) hrc hproject hrho

private theorem keccakReadApart (h : At m0 st) (g : Geo a m0) {s : TState}
    (hts : TStateAt st.dmem m0.regs.X0.toBitVec a s) {N : Nat} (hN : N ≤ 18304) :
    ∀ x ∈ stackRegion st N :: keccakWritten m0, ∀ r ∈ keccakRead a m0,
      Ap x.addr x.size r.addr r.size := by
  intro x hx
  simp only [keccakWritten, List.mem_cons, List.mem_nil_iff, or_false, stackRegion] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨s1, s2, s3⟩ := itemStack (h.rodataAt g hN)
    exact apartKeccakReads (h.tstateOk g hN).2.1.symm
      (h.offStack g (o := 113288) (n := 11808) (by omega) (by omega) hN).symm
      s1.symm s2.symm s3.symm
  · obtain ⟨t1, t2, t3⟩ := itemApart g.rt
    exact apartKeccakReads hts.footprint.2.2
      (g.apartWT (o := 113288) (n := 11808) (by omega) (by omega)).symm t1 t2 t3
  · exact keccakWorkReadApart g (o := 311072) (n := 205824) (by omega) (by omega) (by omega)
  · exact keccakWorkReadApart g (o := 779040) (n := 22528) (by omega) (by omega) (by omega)
  · exact keccakWorkReadApart g (o := 125096) (n := 97288) (by omega) (by omega) (by omega)
  · exact keccakWorkReadApart g (o := 222384) (n := 1608) (by omega) (by omega) (by omega)

/-- The two scratch areas, claims and Keccak output are distinct outputs, separated from
the proof, evaluations and constants. -/
theorem At.keccakAreas (h : At m0 st) (g : Geo a m0) {s : TState}
    (hts : TStateAt st.dmem m0.regs.X0.toBitVec a s) {N : Nat} (hN : N ≤ 18304) :
    NativeRustcVmArm.Areas st N
      [⟨m0.regs.X0.toBitVec, tstateBytes⟩,
        ⟨off m0.regs.X4.toBitVec 311072, NativeRustcVm.KeccakGkr.scratchBytes⟩,
        ⟨off m0.regs.X4.toBitVec 779040, NativeRustcVm.Field.scaledBytes⟩,
        ⟨off m0.regs.X4.toBitVec 125096, NativeRustcVm.Layout.claimsBytes⟩,
        ⟨off m0.regs.X4.toBitVec 222384, NativeRustcVm.KeccakGkr.outBytes⟩]
      [a, ⟨off m0.regs.X4.toBitVec 113288, NativeRustcVm.Tables.tableEvalsBytes⟩,
        rcRegion, projectRegion, rhoRegion] :=
  ⟨keccakMapped h g hts hN, keccakWriteApart h g hN, keccakReadApart h g hts hN⟩

end

end NativeRustcVmArm.Top.VerifyExecution
