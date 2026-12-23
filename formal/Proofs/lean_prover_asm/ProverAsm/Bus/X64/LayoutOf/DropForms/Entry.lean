module

public import ProverAsm.Bus.X64.LayoutOf.DropForms.Kit

/-!
# `drop_glue::<[Form]>`: the entry

The entry cut (`Cut2.entryGot`: the frame, `free`'s GOT slot) from `DropFormsPre` (`entry_at`), the
memory with every tree block live (`mem_entry`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.DropForms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Model.Layout.Verifier (FormRs)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {fs : List FormRs}
  {ns : List (Option Node)} {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 80 (gotLabs ["free"])

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions = [(rspOf m0 - BitVec.ofNat 64 80, 88), (gotAddr "free", 8)] := by
  show [(g0 m0 17, 88), (g0 m0 18, 8)] = _
  have h17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 80 := by rw [g0, entryG_low (by decide)]; rfl
  have h18 : g0 m0 18 = gotAddr "free" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]; rfl
  rw [h17, h18]

/-- **The entry's environment is well formed.** -/
theorem entry_wf (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  have hC := ctx hpre hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  obtain ⟨hrt, -⟩ := pre_parts hpre
  have hm : ("free" : Label) ∈ runtimeSyms := by simp [runtimeSyms]
  have hgs := hrt.2.2.2.2.1.1 _ hm
  have hlo := rsp_sub (x := rspOf m0) (n := 80) (by omega)
  have hfr : NoWrap (rspOf m0 - BitVec.ofNat 64 80) 88 := by unfold NoWrap; rw [hlo]; omega
  have hmapF : Mapped m0.dmem (rspOf m0 - BitVec.ofNat 64 80) 88 := fun i hi =>
    (frame_ok hC (frame_in hC hi).1 (frame_in hC hi).2).1
  have hFG : Apart (rspOf m0 - BitVec.ofNat 64 80) 88 (gotAddr "free") 8 :=
    apart_of_pt (by decide) (by decide) fun i hi j hj he => frame_not_got hC hi hm hj he
  unfold Apart at hFG
  refine ⟨fun r b sz hb => ?_, fun r b sz hb => ?_, fun r r' b b' sz sz' hro hne hb hb' => ?_⟩
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact hfr
    | 1, hb => cases hb; exact hgs.2.1
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact hmapF
    | 1, hb => cases hb; exact hgs.1.1
  · have hro' : r ∉ [1] := hro
    rw [entry_regions] at hb hb'
    match r, r', hb, hb' with
    | 0, 1, hb, hb' => cases hb; cases hb'; exact hFG
    | 0, 0, _, _ => exact absurd rfl hne
    | 1, _, _, _ => simp at hro'

/-- **At the entry**, every tree block live. -/
theorem entry_at (hpre : DropFormsPre rt S σ0 fs ns m0) (hS : 80 ≤ S) :
    At2 k m0 80 (Out 80 (treeBlocks ns) σ0 S m0) (Hp σ0 m0) entry
      (fun _ d => Mem rt σ0 m0 ns (treeBlocks ns) [] d) (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  have hC := ctx hpre hS
  obtain ⟨hrt, -⟩ := pre_parts hpre
  refine At2.entry2 (entry_wf hpre hS) (entryGot_words fun l hl i hi =>
    GotSlots.byte hrt.2.2.2.2.1 (by simp at hl; simp [hl, runtimeSyms]) hi)
    (fun r b sz hr i hi => ?_) (mem_entry hpre)
  have hr' : (entry.envAt k (g0 m0) m0).regions[r]? = some (b, sz) := hr
  rw [entry_regions] at hr'
  match r, hr' with
  | 0, hr => cases hr; exact (frame_ok hC (frame_in hC hi).1 (frame_in hC hi).2).2.2
  | 1, hr => cases hr; exact (got_mine hpre hi).not_out hC

end

end

end ProverAsm.Bus.X64.LayoutOf.DropForms
