module

public import NativeRustcVmX64.KeccakGkr.KeccakPhase.Exec
public import NativeRustcVmX64.KeccakGkr.Common
public import NativeRustcVm.Layout.RepLemmas
import all NativeRustcVm.Rodata

/-! `keccak_phase` forwards two subregions of its table evaluations and puts the scratch
and output pointers in its own frame, above the callee's return address. -/

namespace NativeRustcVmX64.KeccakGkr.KeccakPhase

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript
open NativeRustcVm.Transcript NativeRustcVmX64.KeccakGkr NativeVm.Model
open NativeRustcVm (Region InAny)
open NativeRustcVm.Layout (Same)
open LeanVM.Protocol.Verifier (opKeccak)

@[expose] public section

abbrev evalRegion (m : MachineData) : Region := ⟨reg m .rdx, 24144⟩
abbrev frameR (m : MachineData) : Region := ⟨stackBelow m 48, 48⟩
abbrev writes (m : MachineData) : List Region :=
  keccakWrites (reg m .rdi) (reg m .rcx) (reg m .r8)

end

public section

theorem tableEvalsBytes_eq : NativeRustcVm.Tables.tableEvalsBytes = 24144 := by
  native_decide

variable {m d : MachineData} {a : Region}

private abbrev fits (r p : Region) : Prop :=
  p.addr.toNat ≤ r.addr.toNat ∧ r.addr.toNat + r.size ≤ p.addr.toNat + p.size

private theorem fits_refl (r : Region) : fits r r := ⟨le_rfl, le_rfl⟩

private theorem fits_offset {b : BitVec 64} {n o k : Nat}
    (hn : NativeRustcVm.NoWrap b n) (ho : o < n) (hk : o + k ≤ n) :
    fits ⟨off b o, k⟩ ⟨b, n⟩ := by
  have h : (off b o).toNat = b.toNat + o := toNat_off (by unfold NativeRustcVm.NoWrap at hn; omega)
  exact ⟨by dsimp only; omega, by dsimp only; omega⟩

private theorem ok_of_fits {r p : Region} (h : fits r p) (hp : p.Ok d.dmem) : r.Ok d.dmem := by
  obtain ⟨hlo, hhi⟩ := h
  have he : r.addr = off p.addr (r.addr.toNat - p.addr.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_off (by have := r.addr.isLt; omega)]
    omega
  refine ⟨?_, by have := hp.2; unfold NativeRustcVm.NoWrap at *; omega⟩
  rw [he]
  exact mapped_off hp.1 (by omega)

private theorem ok_kept {r : Region} (h : r.Ok m.dmem) (hk : Kept m.dmem d.dmem) : r.Ok d.dmem :=
  ⟨Mapped.keeps h.1 hk, h.2⟩

/-- The prologue's frame is safe and disjoint from all other areas of the phase. -/
theorem apart_frame_of (hS : StackOk m keccakPhaseStack) {r : Region}
    (h : NativeRustcVm.Apart r.addr r.size (stackBelow m keccakPhaseStack) (keccakPhaseStack + 8)) :
    NativeRustcVm.Apart r.addr r.size (frameR m).addr (frameR m).size :=
  Apart.sub (apart_frame h hS.1 (show 48 ≤ keccakPhaseStack by simp [keccakPhaseStack]))
    le_rfl (Nat.add_le_add_left (show 48 ≤ 56 by native_decide) _)

/-- Any area outside the frame has its bytes unchanged by the prologue. -/
theorem frame_same (hS : StackOk m keccakPhaseStack)
    (hSame : NativeRustcVm.SameOutside m.dmem d.dmem ((frameR m).Holds)) {r : Region}
    (hN : NativeRustcVm.NoWrap r.addr r.size)
    (ha : NativeRustcVm.Apart r.addr r.size (stackBelow m keccakPhaseStack) (keccakPhaseStack + 8)) :
    Same m.dmem d.dmem r.addr r.size := by
  refine Same.of_sameOutside hSame fun i hi ↦ ?_
  exact (apart_frame_of hS ha).not_inRange_add hN
    ((frame_noWrap hS (show 48 ≤ keccakPhaseStack by simp [keccakPhaseStack])).mono
      (show 48 ≤ 56 by native_decide)) hi

variable [Labels]

private theorem read_origin {inst values : Array EW} (he : (evalRegion m).Ok m.dmem)
    (hi : inst.size ≤ 30) (hv : values.size ≤ 137) {r : Region}
    (hr : r ∈ [a, ewsRegion (off (reg m .rdx) 20128) inst.size,
      ewsRegion (off (reg m .rdx) 20856) values.size] ++ keccakTables) :
    ∃ p ∈ [a, evalRegion m] ++ keccakTables, fits r p := by
  simp only [List.cons_append, List.nil_append, List.mem_cons] at hr
  rcases hr with rfl | rfl | rfl | hr
  · exact ⟨r, by simp, fits_refl _⟩
  · exact ⟨evalRegion m, by simp, fits_offset he.2 (by native_decide)
      (by omega)⟩
  · exact ⟨evalRegion m, by simp, fits_offset he.2 (by native_decide)
      (by omega)⟩
  · exact ⟨r, by simp [hr], fits_refl _⟩

/-- The callee has the same writes as the phase, and reads only the two slices, the original
read-only data and its argument words. Its GOT slot is kept by the prologue. -/
theorem call_areas {inst values : Array EW} (hS : StackOk m keccakPhaseStack)
    (hA : Areas m keccakPhaseStack (writes m) ([a, evalRegion m] ++ keccakTables))
    (hgot : GotAt m keccakPhaseStack
      ((writes m ++ [a, evalRegion m] ++ keccakTables).map fun r ↦ (r.addr, r.size)) ["memcpy", "memset"])
    (hk : Kept m.dmem d.dmem) (hsp : rspOf d = stackBelow m 48)
    (hSame : NativeRustcVm.SameOutside m.dmem d.dmem ((frameR m).Holds))
    (hi : inst.size ≤ 30) (hv : values.size ≤ 137) :
    let rs := [a, ewsRegion (off (reg m .rdx) 20128) inst.size,
      ewsRegion (off (reg m .rdx) 20856) values.size] ++ keccakTables ++ [argsRegion d 2]
    ArgsOk d 2 ∧ Areas d verifyKeccakStack (writes m) rs ∧
      GotAt d verifyKeccakStack ((writes m ++ rs).map fun r ↦ (r.addr, r.size)) ["memcpy", "memset"] := by
  let rs0 := [a, ewsRegion (off (reg m .rdx) 20128) inst.size,
    ewsRegion (off (reg m .rdx) 20856) values.size] ++ keccakTables
  let rs := rs0 ++ [argsRegion d 2]
  change ArgsOk d 2 ∧ Areas d verifyKeccakStack (writes m) rs ∧ _
  have he := Areas.ok hA (r := evalRegion m) (by simp)
  have hOr {r : Region} (hr : r ∈ rs0) :=
    read_origin (a := a) he hi hv hr
  have hb : (rspOf d).toNat = (rspOf m).toNat - 48 := by
    rw [hsp, stackBelow_toNat (by have := hS.1; simp [keccakPhaseStack] at this; omega)]
  have hTop := hS.2.1
  have hBelow : 48 + verifyKeccakStack ≤ keccakPhaseStack := le_rfl
  have hBelow' : 48 ≤ keccakPhaseStack := by simp [keccakPhaseStack]
  have hN := hS.1
  have hArg : argsRegion d 2 = ⟨off (rspOf d) 8, 16⟩ := rfl
  have hF := frame_noWrap hS hBelow'
  have hArgOk : ArgsOk d 2 := by
    refine ⟨?_, by omega⟩
    rw [hsp]
    exact mapped_off (Mapped.keeps (frame_mapped hS hBelow') hk) (by native_decide)
  have hArgF : fits (argsRegion d 2) (frameR m) := by
    rw [hArg, hsp]
    exact fits_offset (hF.mono (by native_decide)) (by native_decide) (by native_decide)
  have hArgAp : ∀ w ∈ writes m, NativeRustcVm.Apart w.addr w.size
      (argsRegion d 2).addr (argsRegion d 2).size :=
    fun w hw ↦ Apart.sub (apart_frame_of hS (Areas.apart_stack hA hw)) hArgF.1 hArgF.2
  have hArgStack : NativeRustcVm.Apart (stackBelow d verifyKeccakStack) (verifyKeccakStack + 8)
      (argsRegion d 2).addr (argsRegion d 2).size := by
    unfold NativeRustcVm.Apart
    left
    have hb' : (rspOf d + 8#64).toNat = (rspOf d).toNat + 8 := toNat_off (by omega)
    change (stackBelow d verifyKeccakStack).toNat + (verifyKeccakStack + 8) ≤ (rspOf d + 8#64).toNat
    rw [hb', stackBelow_toNat (by omega)]
    omega
  have hCommon : ∀ w ∈ stackRegion m keccakPhaseStack :: writes m, ∀ r ∈ rs0,
      NativeRustcVm.Apart w.addr w.size r.addr r.size := by
    intro w hw r hr
    obtain ⟨p, hp, hs⟩ := hOr hr
    exact Apart.sub (hA.2.2 w hw p hp) hs.1 hs.2
  refine ⟨hArgOk, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro r hr
    rw [List.mem_append] at hr
    rcases hr with hw | hr
    · exact ok_kept (Areas.ok hA (List.mem_append.mpr (.inl hw))) hk
    · rw [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · obtain ⟨p, hp, hs⟩ := hOr hr
        exact ok_of_fits hs (ok_kept (Areas.ok hA (List.mem_append.mpr (.inr hp))) hk)
      · exact ⟨hArgOk.1, by
          change (rspOf d + 8#64).toNat + 16 ≤ 2 ^ 64
          rw [show (rspOf d + 8#64).toNat = (rspOf d).toNat + 8 from toNat_off (by omega)]
          omega⟩
  · exact List.Pairwise.cons (fun w hw ↦
      Apart.symm' (apart_callee (Areas.apart_stack hA hw) hsp hN hBelow))
      (List.Pairwise.of_cons hA.2.1)
  · intro w hw r hr
    rw [List.mem_cons] at hw
    rw [List.mem_append, List.mem_singleton] at hr
    rcases hw with rfl | hw <;> rcases hr with hr | rfl
    · exact Apart.symm' (apart_callee (Apart.symm' (hCommon _ List.mem_cons_self _ hr)) hsp hN hBelow)
    · exact hArgStack
    · exact hCommon w (List.mem_cons_of_mem _ hw) _ hr
    · exact hArgAp w hw
  · refine got_callee hgot ?_ hsp hN hBelow ?_
    · intro l hl
      exact frame_same hS hSame (r := ⟨gotAddr l, 8⟩) (hgot.1 l hl).2.1 (hgot.1 l hl).2.2.1
    · intro l hl p hp
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
      have hg := (hgot.1 l hl).2.2.2
      rw [List.mem_append] at hr
      rcases hr with hw | hr
      · exact hg _ (List.mem_map.mpr ⟨r, by simp [hw], rfl⟩)
      · rw [List.mem_append, List.mem_singleton] at hr
        rcases hr with hr | rfl
        · obtain ⟨p, hp, hs⟩ := hOr hr
          have hmem : p ∈ writes m ++ [a, evalRegion m] ++ keccakTables := by
            rw [List.append_assoc]
            exact List.mem_append.mpr (.inr hp)
          exact Apart.sub (hg _ (List.mem_map.mpr ⟨p, hmem, rfl⟩)) hs.1 hs.2
        · exact Apart.sub (apart_frame_of hS (r := ⟨gotAddr l, 8⟩) (hgot.1 l hl).2.2.1)
            hArgF.1 hArgF.2

end

end NativeRustcVmX64.KeccakGkr.KeccakPhase
