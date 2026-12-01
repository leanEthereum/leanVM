module

public import X86.Pilot.ADLow4

/-!
# `aggregate_deferred_claims`'s low weights: `axpy`'s precondition, blocks not data memory at the entry
-/

namespace X86.Pilot.ADLow

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind
open X86.Pilot.SampleVecModel

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **`axpy` of 1024 elements** at RDI and R8, both outside the window and not data memory at the entry. -/
theorem ax_pre (hpre : Pre K Kc m) {d : MachineData} (h : Env0 K m d) (hsp : rspOf d = R0 m)
    (hsi : reg d .rsi = BitVec.ofNat 64 1024) (h9 : reg d .r9 = BitVec.ofNat 64 1024)
    (hyM : Mapped d.dmem (reg d .rdi) 16384) (hyN : NoWrap (reg d .rdi) 16384)
    (hxM : Mapped d.dmem (reg d .r8) 16384) (hxN : NoWrap (reg d .r8) 16384)
    (hyx : Apart (reg d .rdi) 16384 (reg d .r8) 16384)
    (hyW : (reg d .rdi).toNat + 16384 ≤ (W K m).toNat ∨ (rspOf m).toNat + 8 ≤ (reg d .rdi).toNat)
    (hxW : (reg d .r8).toNat + 16384 ≤ (W K m).toNat ∨ (rspOf m).toNat + 8 ≤ (reg d .r8).toNat)
    (hy0 : ∀ j < 16384, m.dmem.get? (reg d .rdi + BitVec.ofNat 64 j) = none)
    (hx0 : ∀ j < 16384, m.dmem.get? (reg d .r8 + BitVec.ofNat 64 j) = none) : FieldAxpy.Pre d := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  have hn : FieldAxpy.n d = 1024 := by unfold FieldAxpy.n; rw [hsi]; rfl
  have hF : (FieldAxpy.F d).toNat = (R0 m).toNat - 64 := by
    unfold FieldAxpy.F; rw [hsp, toNat_below (by omega)]
  have e1 : (W K m).toNat ≤ (FieldAxpy.F d).toNat := by omega
  have e2 : (FieldAxpy.F d).toNat + 72 ≤ (rspOf m).toNat + 8 := by omega
  have mT : (FieldMul.tableAddr, 16) ∈ roL m := by simp [roL]
  have hTm : Mapped m.dmem FieldMul.tableAddr 16 := (hpre.roMap _ mT).1
  have hyN' := hyN
  have hxN' := hxN
  unfold NoWrap at hyN' hxN'
  refine ⟨h9.trans hsi.symm, ?_, ?_, ?_, ?_, ?_, ?_, h.map hpre mT, ro_nw hpre mT, by simpa using hpre.tAl,
    by rw [hsp]; omega, (win_part hpre h.win e1 e2).1, (win_part hpre h.win e1 e2).2, ?_, ?_,
    ro_apart hpre mT (by simp) e1 e2, ?_, ?_⟩ <;> simp -failIfUnchanged only [hn, FieldAxpy.y, FieldAxpy.x]
  · decide
  · exact hyM
  · exact hyN
  · exact hxM
  · exact hxN
  · exact hyx
  · unfold Apart; omega
  · unfold Apart; omega
  · exact (apart_fresh hy0 hyN hTm (by decide) (by decide)).symm
  · exact (apart_fresh hx0 hxN hTm (by decide) (by decide)).symm

/-- **A block of a vector after `sums` was not data memory at the entry.** -/
theorem hd_none (hpre : Pre K Kc m) {d : DataMem} {hs : List (BitVec 64)} {ex : List (BitVec 64 × Nat)}
    (hH : Heap K m d (sv m :: hs) ex) (hsm : SumsAt m d) {v : BitVec 64} (hv : v ∈ hs)
    (hvn : NoWrap (blkR d v 16).1 (blkR d v 16).2) {i : Nat} (hi : i < (blkR d v 16).2) :
    m.dmem.get? ((blkR d v 16).1 + BitVec.ofNat 64 i) = none := by
  refine hH.new _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_cons_of_mem _ hv))) i hi fun hin => ?_
  have h0 : (sBlk m).2 ≠ 0 := fun e => by unfold InRange at hin; rw [e] at hin; omega
  have hsep : (blkR d (sv m) 16).2 ≠ 0 → (blkR d v 16).2 ≠ 0 →
      Apart (blkR d (sv m) 16).1 (blkR d (sv m) 16).2 (blkR d v 16).1 (blkR d v 16).2 :=
    (List.pairwise_cons.mp (List.pairwise_append.mp (List.pairwise_append.mp hH.sep).1).1).1
      (blkR d v 16) (List.mem_map_of_mem hv)
  rw [sums_blk hpre hsm] at hsep
  exact not_inRange_of_apart (hsep h0 (by omega)).symm hvn (wr_nw hpre (sBlk m) (by simp [wrL])) hi hin

omit [XHostV] in
/-- A vector's block apart from an extra block. -/
theorem hs_ex {d : DataMem} {hs : List (BitVec 64)} {ex : List (BitVec 64 × Nat)} (hH : Heap K m d hs ex)
    {v : BitVec 64} (hv : v ∈ hs) {x : BitVec 64 × Nat} (hx : x ∈ ex) :
    (blkR d v 16).2 ≠ 0 → x.2 ≠ 0 → Apart (blkR d v 16).1 (blkR d v 16).2 x.1 x.2 :=
  (List.pairwise_append.mp (List.pairwise_append.mp hH.sep).1).2.2 _ (List.mem_map_of_mem hv) x hx

end

end

end X86.Pilot.ADLow
