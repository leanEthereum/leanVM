module

public import NativeRustcVmArm.Top.VerifyExecution.Keep

/-!
# `verify_execution`: `keccak_phase`'s areas

The transcript, scratch areas and Keccak output are pairwise apart and apart from the stack and
inputs. The inputs are the proof, table evaluations and the read-only Keccak data.
-/

namespace NativeRustcVmArm.Top.VerifyExecution

open NativeRustcArm NativeRustcArm.Sym
open NativeRustcVm.Transcript
open NativeRustcVm (Region)
open NativeRustcVm.Data (Item)
open NativeVm.Model (TState)
local notation "Ap" => NativeRustcVm.Apart

public section

variable [Labels] {a : Region} {m0 st : MachineData}

/-- A working-area range apart from the proof area. -/
theorem Geo.apartWA (g : Geo a m0) {o n : Nat} (ho : o < 801568) (hn : o + n ≤ 801568) :
    Ap (m0.regs.X4.toBitVec + BitVec.ofNat 64 o) n a.addr a.size := by
  have := g.aw
  show _ ∨ _
  rw [g.wAddr ho]
  omega

private def itemRegion (t : Item) : Region := ⟨rodataAddr t, t.bytes.length⟩

private def keccakItems : List Item :=
  [.keccakRC, .rmfeProject, .keccakRho, .keccakOutputWindows, .keccakInputWindows]

private abbrev keccakRead (a : Region) (m : MachineData) : List Region :=
  [a, ⟨off m.regs.X4.toBitVec 111704, 15264⟩] ++ keccakItems.map itemRegion

private abbrev keccakWritten (m : MachineData) : List Region :=
  let w := m.regs.X4.toBitVec
  [⟨m.regs.X0.toBitVec, 688⟩, ⟨off w 312944, 144384⟩, ⟨off w 719472, 22528⟩,
    ⟨off w 224256, 1608⟩]

private theorem keccakMapped (h : At m0 st) (g : Geo a m0) {s : TState}
    (hts : TStateAt st.dmem m0.regs.X0.toBitVec a s) {N : Nat} (hN : N ≤ 18288) :
    ∀ r ∈ keccakWritten m0 ++ keccakRead a m0, Region.Ok st.dmem r := by
  have hR := h.rodataAt g hN
  intro r hr
  simp only [keccakWritten, keccakRead, List.mem_append, List.mem_cons,
    List.mem_nil_iff, or_false] at hr
  rcases hr with (rfl | rfl | rfl | rfl) | ((rfl | rfl) | hr)
  · exact hts.footprint.1
  · exact h.readable g (o := 312944) (n := 144384) (by omega) (by omega)
  · exact h.readable g (o := 719472) (n := 22528) (by omega) (by omega)
  · exact h.readable g (o := 224256) (n := 1608) (by omega) (by omega)
  · exact hts.footprint.2.1
  · exact h.readable g (o := 111704) (n := 15264) (by omega) (by omega)
  · obtain ⟨it, -, rfl⟩ := List.mem_map.mp hr
    exact ⟨(hR.bytesAt it).mapped, hR.noWrap it⟩

private theorem keccakWriteApart (h : At m0 st) (g : Geo a m0) {N : Nat} (hN : N ≤ 18288) :
    NativeRustcVm.Disjoint (stackRegion st N :: keccakWritten m0) := by
  let w := m0.regs.X4.toBitVec
  let t := m0.regs.X0.toBitVec
  have wSt : ∀ {o n : Nat}, o < 801568 → o + n ≤ 801568 →
      Ap (stackBelow st N) N (off w o) n := fun ho hn ↦ (h.offStack g ho hn hN).symm
  have tW : ∀ {o n : Nat}, o < 801568 → o + n ≤ 801568 →
      Ap t 688 (off w o) n := fun ho hn ↦ (g.apartWT ho hn).symm
  apply NativeRustcVm.disjoint_cons_iff.mpr
  refine ⟨?_, disjoint_four (tW (o := 312944) (n := 144384) (by omega) (by omega))
    (tW (o := 719472) (n := 22528) (by omega) (by omega))
    (tW (o := 224256) (n := 1608) (by omega) (by omega))
    (g.apartW (o := 312944) (n := 144384) (o' := 719472) (n' := 22528) (by omega) (by omega) (by omega))
    (g.apartW (o := 312944) (n := 144384) (o' := 224256) (n' := 1608) (by omega) (by omega) (by omega))
    (g.apartW (o := 719472) (n := 22528) (o' := 224256) (n' := 1608) (by omega) (by omega) (by omega))⟩
  intro r hr
  simp only [keccakWritten, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact (h.tstateOk g hN).1.symm
  · exact wSt (o := 312944) (n := 144384) (by omega) (by omega)
  · exact wSt (o := 719472) (n := 22528) (by omega) (by omega)
  · exact wSt (o := 224256) (n := 1608) (by omega) (by omega)

private theorem apartKeccakReads {x : BitVec 64} {n : Nat}
    (ha : Ap x n a.addr a.size) (he : Ap x n (off m0.regs.X4.toBitVec 111704) 15264)
    (hc : RodataApart x n) : ∀ r ∈ keccakRead a m0, Ap x n r.addr r.size := by
  intro r hm
  simp only [keccakRead, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with (rfl | rfl) | hm
  · exact ha
  · exact he
  · obtain ⟨it, -, rfl⟩ := List.mem_map.mp hm
    exact hc it

private theorem keccakWorkReadApart (g : Geo a m0) {o n : Nat}
    (ho : o < 801568) (hn : o + n ≤ 801568) (he : o + n ≤ 111704 ∨ 126968 ≤ o) :
    ∀ r ∈ keccakRead a m0, Ap (off m0.regs.X4.toBitVec o) n r.addr r.size :=
  apartKeccakReads (g.apartWA ho hn) (g.apartW ho (by omega) he) (g.rodataApart ho hn)

private theorem keccakReadApart (h : At m0 st) (g : Geo a m0) {s : TState}
    (hts : TStateAt st.dmem m0.regs.X0.toBitVec a s) {N : Nat} (hN : N ≤ 18288) :
    ∀ x ∈ stackRegion st N :: keccakWritten m0, ∀ r ∈ keccakRead a m0,
      Ap x.addr x.size r.addr r.size := by
  intro x hx
  simp only [keccakWritten, List.mem_cons, List.mem_nil_iff, or_false, stackRegion] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact apartKeccakReads (h.tstateOk g hN).2.1.symm
      (h.offStack g (o := 111704) (n := 15264) (by omega) (by omega) hN).symm
      (fun it ↦ ((h.rodataAt g hN).apart it).symm)
  · exact apartKeccakReads hts.footprint.2.2
      (g.apartWT (o := 111704) (n := 15264) (by omega) (by omega)).symm g.rt
  · exact keccakWorkReadApart g (o := 312944) (n := 144384) (by omega) (by omega) (by omega)
  · exact keccakWorkReadApart g (o := 719472) (n := 22528) (by omega) (by omega) (by omega)
  · exact keccakWorkReadApart g (o := 224256) (n := 1608) (by omega) (by omega) (by omega)

/-- The two scratch areas and the Keccak output are distinct outputs, separated from
the proof, evaluations and constants. -/
theorem At.keccakAreas (h : At m0 st) (g : Geo a m0) {s : TState}
    (hts : TStateAt st.dmem m0.regs.X0.toBitVec a s) {N : Nat} (hN : N ≤ 18288) :
    NativeRustcVmArm.Areas st N
      [⟨m0.regs.X0.toBitVec, tstateBytes⟩,
        ⟨off m0.regs.X4.toBitVec 312944, NativeRustcVm.KeccakGkr.scratchBytes⟩,
        ⟨off m0.regs.X4.toBitVec 719472, NativeRustcVm.Field.scaledBytes⟩,
        ⟨off m0.regs.X4.toBitVec 224256, NativeRustcVm.KeccakGkr.outBytes⟩]
      [a, ⟨off m0.regs.X4.toBitVec 111704, NativeRustcVm.Tables.tableEvalsBytes⟩,
        rcRegion, projectRegion, rhoRegion, outputWindowsRegion, inputWindowsRegion] :=
  ⟨keccakMapped h g hts hN, keccakWriteApart h g hN, keccakReadApart h g hts hN⟩

end

end NativeRustcVmArm.Top.VerifyExecution
