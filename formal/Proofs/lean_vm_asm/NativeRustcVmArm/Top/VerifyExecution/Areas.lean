module

public import NativeRustcVmArm.Top.VerifyExecution.Keep
public import NativeRustcVmArm.Spec.KeccakGkr
import NativeRustcVm.Top.Work

/-!
# `verify_execution`: `keccak_phase`'s areas

The transcript, scratch area and Keccak output are pairwise apart and apart from the stack and
inputs. The inputs are the proof, table evaluations and the read-only Keccak data.
-/

namespace NativeRustcVmArm.Top.VerifyExecution

open NativeRustcArm NativeRustcArm.Sym
open NativeRustcVm.Transcript
open NativeRustcVm (Region)
open NativeRustcVm.Data (Item)
open NativeVm.Model (TState rmfeProjectW)
open NativeRustcVm.KeccakGkr (outBytes scratchBytes)
open NativeRustcVm.Tables (tableEvalsBytes tableEvalsBytes_eq)
open NativeRustcVm.Top (workAreaBytes workClaimsOff workEvalsOff workKeccakOff workScratchOff)
local notation "Ap" => NativeRustcVm.Apart

public section

variable [Labels] {a : Region} {m0 st : MachineData}

/-- A working-area range apart from the proof area. -/
theorem Geo.apartWA (g : Geo a m0) {o n : Nat} (ho : o < lit% workAreaBytes) (hn : o + n ≤ lit% workAreaBytes) :
    Ap (m0.regs.X4.toBitVec + BitVec.ofNat 64 o) n a.addr a.size := by
  have := g.aw
  show _ ∨ _
  rw [g.wAddr ho]
  omega

private def itemRegion (t : Item) : Region := ⟨rodataAddr t, t.bytes.length⟩

private def keccakItems : List Item :=
  [.keccakRC, .rmfeProject, .keccakRho, .rmfeEmbed, .yInv, .keccakOutputWindows, .keccakInputWindows]

private abbrev keccakRead (a : Region) (m : MachineData) : List Region :=
  [a, ⟨off m.regs.X4.toBitVec lit% workEvalsOff, lit% tableEvalsBytes⟩] ++ keccakItems.map itemRegion

private abbrev keccakWritten (m : MachineData) : List Region :=
  let w := m.regs.X4.toBitVec
  [⟨m.regs.X0.toBitVec, 728⟩, ⟨off w lit% workScratchOff, lit% scratchBytes⟩, ⟨off w lit% workKeccakOff, lit% outBytes⟩]

private theorem keccakRead_eq (a : Region) (m : MachineData) :
    keccakRead a m =
      [a, ⟨off m.regs.X4.toBitVec lit% workEvalsOff, NativeRustcVm.Tables.tableEvalsBytes⟩,
        rcRegion, projectRegion, rhoRegion, embedRegion, yInvRegion,
        outputWindowsRegion, inputWindowsRegion] := by
  have hRC : itemRegion .keccakRC = rcRegion := by
    unfold itemRegion rcRegion
    rw [keccakRC_length, rcAddr_eq]
  have hProj : itemRegion .rmfeProject = projectRegion := by
    have hlen : (Item.bytes .rmfeProject).length = 128 := by
      rw [Item.bytes, NativeRustcVm.length_wordsBytes, NativeRustcVm.Data.rmfeProject, List.length_map]
      rfl
    unfold itemRegion projectRegion projectAddr
    rw [hlen]
  have hRho : itemRegion .keccakRho = rhoRegion := by
    have h4 : ∀ x, (NativeRustcVm.Data.u32Bytes x).length = 4 := fun x ↦ by
      simp [NativeRustcVm.Data.u32Bytes, NativeRustcVm.length_wordBytes]
    have hlen : (Item.bytes .keccakRho).length = 100 := by
      rw [Item.bytes, NativeRustcVm.length_flatMap_const h4]
      rfl
    unfold itemRegion rhoRegion rhoAddr
    rw [hlen]
  have hEmbed : itemRegion .rmfeEmbed = embedRegion := rfl
  have hYInv : itemRegion .yInv = yInvRegion := rfl
  have hOut : itemRegion .keccakOutputWindows = outputWindowsRegion := rfl
  have hIn : itemRegion .keccakInputWindows = inputWindowsRegion := rfl
  simp only [keccakRead, keccakItems, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    hRC, hProj, hRho, tableEvalsBytes_eq, hEmbed, hYInv, hOut, hIn]

private theorem keccakMapped (h : At m0 st) (g : Geo a m0) {s : TState}
    (hts : TStateAt st.dmem m0.regs.X0.toBitVec a s) {N : Nat} (hN : N ≤ 17984) :
    ∀ r ∈ keccakWritten m0 ++ keccakRead a m0, Region.Ok st.dmem r := by
  have hR := h.rodataAt g hN
  intro r hr
  simp only [keccakWritten, keccakRead, List.mem_append, List.mem_cons,
    List.mem_nil_iff, or_false] at hr
  rcases hr with (rfl | rfl | rfl) | ((rfl | rfl) | hr)
  · exact hts.footprint.1
  · exact h.readable g (o := lit% workScratchOff) (n := lit% scratchBytes) (by omega) (by omega)
  · exact h.readable g (o := lit% workKeccakOff) (n := lit% outBytes) (by omega) (by omega)
  · exact hts.footprint.2.1
  · exact h.readable g (o := lit% workEvalsOff) (n := lit% tableEvalsBytes) (by omega) (by omega)
  · obtain ⟨it, -, rfl⟩ := List.mem_map.mp hr
    exact ⟨(hR.bytesAt it).mapped, hR.noWrap it⟩

private theorem keccakWriteApart (h : At m0 st) (g : Geo a m0) {N : Nat} (hN : N ≤ 17984) :
    NativeRustcVm.Disjoint (stackRegion st N :: keccakWritten m0) := by
  simp only [keccakWritten, NativeRustcVm.disjoint_cons_iff, List.mem_cons,
    List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, NativeRustcVm.disjoint_nil,
    false_implies, implies_true, and_true]
  exact ⟨⟨(h.tstateOk g hN).1.symm, (h.offStack g (by decide) (by decide) hN).symm,
    (h.offStack g (by decide) (by decide) hN).symm⟩,
    ⟨(g.apartWT (by decide) (by decide)).symm, (g.apartWT (by decide) (by decide)).symm⟩,
    g.apartW (by decide) (by decide) (by decide)⟩

private theorem apartKeccakReads {x : BitVec 64} {n : Nat}
    (ha : Ap x n a.addr a.size) (he : Ap x n (off m0.regs.X4.toBitVec lit% workEvalsOff) lit% tableEvalsBytes)
    (hc : RodataApart x n) : ∀ r ∈ keccakRead a m0, Ap x n r.addr r.size := by
  intro r hm
  simp only [keccakRead, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hm
  rcases hm with (rfl | rfl) | hm
  · exact ha
  · exact he
  · obtain ⟨it, -, rfl⟩ := List.mem_map.mp hm
    exact hc it

private theorem keccakWorkReadApart (g : Geo a m0) {o n : Nat}
    (ho : o < lit% workAreaBytes) (hn : o + n ≤ lit% workAreaBytes) (he : o + n ≤ lit% workEvalsOff ∨
      lit% workClaimsOff ≤ o) :
    ∀ r ∈ keccakRead a m0, Ap (off m0.regs.X4.toBitVec o) n r.addr r.size :=
  apartKeccakReads (g.apartWA ho hn) (g.apartW ho (by omega) he) (g.rodataApart ho hn)

private theorem keccakReadApart (h : At m0 st) (g : Geo a m0) {s : TState}
    (hts : TStateAt st.dmem m0.regs.X0.toBitVec a s) {N : Nat} (hN : N ≤ 17984) :
    ∀ x ∈ stackRegion st N :: keccakWritten m0, ∀ r ∈ keccakRead a m0,
      Ap x.addr x.size r.addr r.size := by
  intro x hx
  simp only [keccakWritten, List.mem_cons, List.mem_nil_iff, or_false, stackRegion] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact apartKeccakReads (h.tstateOk g hN).2.1.symm
      (h.offStack g (o := lit% workEvalsOff) (n := lit% tableEvalsBytes) (by omega) (by omega) hN).symm
      (fun it ↦ ((h.rodataAt g hN).apart it).symm)
  · exact apartKeccakReads hts.footprint.2.2
      (g.apartWT (o := lit% workEvalsOff) (n := lit% tableEvalsBytes) (by omega) (by omega)).symm g.rt
  · exact keccakWorkReadApart g (o := lit% workScratchOff) (n := lit% scratchBytes) (by omega) (by omega) (by omega)
  · exact keccakWorkReadApart g (o := lit% workKeccakOff) (n := lit% outBytes) (by omega) (by omega) (by omega)

/-- The scratch area and Keccak output are distinct outputs, separated from
the proof, evaluations and constants. -/
theorem At.keccakAreas (h : At m0 st) (g : Geo a m0) {s : TState}
    (hts : TStateAt st.dmem m0.regs.X0.toBitVec a s) {N : Nat} (hN : N ≤ 17984) :
    NativeRustcVmArm.Areas st N
      [⟨m0.regs.X0.toBitVec, tstateBytes⟩,
        ⟨off m0.regs.X4.toBitVec lit% workScratchOff, NativeRustcVm.KeccakGkr.scratchBytes⟩,
        ⟨off m0.regs.X4.toBitVec lit% workKeccakOff, NativeRustcVm.KeccakGkr.outBytes⟩]
      [a, ⟨off m0.regs.X4.toBitVec lit% workEvalsOff, NativeRustcVm.Tables.tableEvalsBytes⟩,
        rcRegion, projectRegion, rhoRegion, embedRegion, yInvRegion,
        outputWindowsRegion, inputWindowsRegion] := by
  rw [← keccakRead_eq a m0]
  exact ⟨keccakMapped h g hts hN, keccakWriteApart h g hN, keccakReadApart h g hts hN⟩

/-- **`RMFE_PROJECT`** at its label, from the read-only data. -/
theorem projectAt_of {m : MachineData} {n : Nat} (h : RodataAt m n) : ProjectAt m := by
  have := h.bytesAt .rmfeProject
  have e : rmfeProjectW.toList = NativeRustcVm.Data.rmfeProject := by
    simp [rmfeProjectW, NativeRustcVm.Data.rmfeProject]
  unfold ProjectAt
  rw [e]
  exact this

/-- **`KECCAK_RHO`** at its label, from the read-only data. -/
theorem rhoAt_of {m : MachineData} {n : Nat} (h : RodataAt m n) : RhoAt m :=
  h.bytesAt .keccakRho

end

end NativeRustcVmArm.Top.VerifyExecution
