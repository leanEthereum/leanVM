module

public import ProverAsm.Bus.X64.LayoutTables.FormAdd.Inv
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutTables.FormAdd.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.AddAdd

/-!
# `add`: the entry

The entry cut from `FormAddPre` (`entry_at`); a leaf that writes only the frame keeps every byte off the stack
(`leaf_off`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.FormAdd

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Statement.TranscriptTier (BlocksLive NotOwned stackRegion)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (inRange_nat inRange_off apart_symm)
open ProverX64V3Clmul.Verifier.AddAdd

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {f g : FormRs} {tf tg : Option Node}
  {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 128 (gotLabs ["free"])

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 128, 136), (reg m0 .rdx, 24), (gotAddr "free", 8)] := by
  show [(g0 m0 17, 136), (g0 m0 3, 24), (g0 m0 18, 8)] = _
  have h17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 128 := by rw [g0, entryG_low (by decide)]; rfl
  have h3 : g0 m0 3 = reg m0 .rdx := by rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 128 .rdx
  have h18 : g0 m0 18 = gotAddr "free" := by
    unfold g0 entryG; rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]; rfl
  rw [h17, h3, h18]

/-- **The entry's environment is well formed**; `other` and the GOT slot read-only. -/
theorem entry_wf (hpre : FormAddPre rt S σ0 f g tf tg m0) (hS : 128 ≤ S) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  have hC := ctx hpre hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hgs := hpre.1.2.2.2.2.1
  have hgo := hpre.1.2.2.2.2.2
  have hfree : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  have hnwG := (hgs.1 _ hfree).2.1
  have hapG : Apart (gotAddr "free") 8 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) :=
    apart_of_pt (by decide) (by omega) fun i hi j hj he => hgo _ hfree i hi (by
      rw [he]; unfold scratchRet InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; exact hj)
  have o3 := objs_offStack hpre rdx_objs
  have hlo := rsp_sub (x := rspOf m0) (n := 128) (by omega)
  have hfr : NoWrap (rspOf m0 - BitVec.ofNat 64 128) 136 := by unfold NoWrap; rw [hlo]; omega
  have hmapF : Mapped m0.dmem (rspOf m0 - BitVec.ofNat 64 128) 136 := fun i hi =>
    (frame_ok hC (frame_in hC (j := i) (by omega)).1 (frame_in hC (by omega)).2).1
  have f3 := apart_frame hC o3.2
  have fG := apart_frame hC hapG
  refine ⟨fun r b n hb => ?_, fun r b n hb => ?_, fun r r' b b' n n' hro hne hb hb' => ?_⟩
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact hfr
    | 1, hb => cases hb; exact o3.1
    | 2, hb => cases hb; exact hnwG
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact hmapF
    | 1, hb => cases hb; exact ((pre_parts hpre).2.2.2.2.2.2.1 (reg m0 .rdx, 24) (by simp)).1
    | 2, hb => cases hb; exact (hgs.1 _ hfree).1.1
  · have hro' : r ∉ [1, 2] := hro
    rw [entry_regions] at hb hb'
    unfold Apart at f3 fG
    dsimp only at f3 fG
    match r, r', hb, hb' with
    | 0, 1, hb, hb' => cases hb; cases hb'; omega
    | 0, 2, hb, hb' => cases hb; cases hb'; omega
    | 0, 0, _, _ => exact absurd rfl hne
    | 1, _, _, _ => simp at hro'
    | 2, _, _, _ => simp at hro'

/-- **At the entry.** -/
theorem entry_at (hpre : FormAddPre rt S σ0 f g tf tg m0) (hS : 128 ≤ S) :
    At2 k m0 128 (OutA σ0 S tf tg m0) (HpA σ0 tf tg m0) entry (fun _ d => d = m0) (g0 m0)
      ⟨m0, Host.addrOf k⟩ := by
  have hC := ctx hpre hS
  refine At2.entry2 (entry_wf hpre hS) (fun wr hw i hi => ?_) (fun r b n hr i hi => ?_) rfl
  · simp only [gotWords, List.mapIdx_cons, List.mapIdx_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    simp only at hi ⊢
    have hb : ((Cut2.entry 128 [(3, 24)] (gotLabs ["free"]) (gotWords 1 ["free"]) 11 [1, 2]).envAt k
        (entryG m0 128 (gotLabs ["free"])) m0).base (1 + 1 + 0) = gotAddr "free" :=
      entry_label_base (j := 0) (by decide)
    rw [hb, Nat.zero_add]
    exact GotSlots.byte hpre.1.2.2.2.2.1 (by simp [runtimeSyms]) hi
  · have hr' : (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) := hr
    rw [entry_regions] at hr'
    match r, hr' with
    | 0, hr => cases hr; exact (frame_ok hC (frame_in hC hi).1 (frame_in hC hi).2).2.2
    | 1, hr => cases hr; exact (other_mine hpre hS hi).not_out hC
    | 2, hr => cases hr; exact (got_mine hpre hi).not_out hC

/-- **A leaf that writes only the frame** (region 0, of `136` bytes at the frame's base) keeps every byte off the
stack. -/
theorem leaf_off (hpre : FormAddPre rt S σ0 f g tf tg m0) (hS : 128 ≤ S) {c : Cut2} {gh : Nat → BitVec 64}
    {d : MachineData} {Sy : SState} {d' : MachineData} (hm : Match (c.envAt k gh d) Sy d')
    (hwf : (c.envAt k gh d).WFRo)
    (h0 : (c.envAt k gh d).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 128, 136))
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hl : lim.all (fun q => q.1 == 0 &&
      decide (q.2.2 ≤ 136)) = true) {a : BitVec 64} (ha : ¬scratchRet m0 S a) :
    d'.dmem.get? a = d.dmem.get? a := by
  have hC := ctx hpre hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  refine hm.sameOutside_within hwf hw a fun ⟨q, hq, b, sz, hb, h1, h2⟩ => ha ?_
  have hq' := List.all_eq_true.mp hl q hq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hq'
  rw [hq'.1, h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hlo := rsp_sub (x := rspOf m0) (n := 128) (by omega)
  rw [hlo] at h1 h2
  exact frame_stack hC (by omega) (by omega)

end

end

end ProverAsm.Bus.X64.LayoutTables.FormAdd
