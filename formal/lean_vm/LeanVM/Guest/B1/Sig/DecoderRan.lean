/-
  LeanVM.Guest.B1.Sig.DecoderRan

  The decoder's obligations for the signature checks (`End.DecoderObligations.xmss`, `.sphincs`):
  the hinted values the decoder reads off the rows fit the checks' rows.
-/

module

public import LeanVM.Guest.B1.Sig.SlotPaths
public import LeanVM.Guest.EndFinal
import LeanVM.Guest.Fast.XmssTablesCheck
import LeanVM.Guest.Fast.SphincsTablesCheck
import LeanVM.Guest.B1.Main.LoopsC
import LeanVM.Guest.B1.Main.Loops2
import LeanVM.Guest.B1.Sig.SphincsLinksAll
import LeanVM.Guest.Located.ReplayUnfolds
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Sig.XmssLinks5

/-!
# The signature checks' obligations

`LocatedRan`: on a valid execution, at every call of the located relation, the callee's `KECCAK`
atoms on the path its frame takes ran at their positions, at the frame the replay entered, whose
cells hold the frame's words (`RanAt`, `FrameAt`); what the frame link gives. `XPcsAll`, `SpPcsAll`:
the decoder's positions at every slot and arm are their paths' `KECCAK`s, which the walk follows;
what the generated tables give.

`xmss_obligation`, `sphincs_obligation`: from those, the decoder's hinted values fit the leanXMSS
and leanSPHINCS checks' rows (`B1.Main.XFitsV`, `B1.Main.SFitsV`), the two obligations
`End.DecoderObligations` takes of the schemes.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

@[expose] public section

/-- **The located calls' `KECCAK`s ran**: at every call of the located relation of a valid
execution, the callee's atoms ran at the frame the replay entered, which holds the frame's words. -/
def LocatedRan : Prop :=
  ∀ input (t : Execution guestProgram), ValidExecution guestProgram input t →
    ∀ f args rets, Located.RLg t.memory t.keccakRows f args rets →
      RanAt guestProgram t.memory f (Located.replayFrameV t.memory f args rets)
          (End.replayFp t.memory f args rets) ∧
        FrameAt t.memory f (Located.replayFrameV t.memory f args rets) (End.replayFp t.memory f args rets)

/-! ## leanXMSS -/

/-- **The leanXMSS check's hinted values fit its rows**: the decoder's obligation. -/
theorem xmss_obligation (hR : LocatedRan) (hX : XPcsAll Fast.xmssPcs) :
    ∀ input (t : Execution guestProgram), ValidExecution guestProgram input t →
      B1.Main.XFitsV (End.xvalsOf End.decoderPcs t.keccakRows (End.replayFp t.memory))
        (Located.RLg t.memory t.keccakRows) (Check.rdG t.memory t.keccakRows) (Located.replayFrameV t.memory) := by
  intro input t hv args hC
  have hV := Located.unfoldsV_replay (End.b2SoundL End.endPending_proved) hv
  obtain ⟨-, hb⟩ := B1.Main.body_ofV hV B1.Main.find_loop2 hC
  have hpre : Stmt.noRetList B1.Main.l2Pre = true := by
    unfold B1.Main.l2Pre; decide +kernel
  rw [B1.Main.loop2_split, holdsList_append, holdsList_noRet _ hpre] at hb
  obtain ⟨hran, hfr⟩ := hR input t hv _ _ _ hC
  show Sig.XFits _ _ (Fast.xValsA Fast.xmssTabs Fast.xmssPcs t.keccakRows
    (End.replayFp t.memory fn_idx% «main_loop2» args []) (Located.replayFrameV t.memory fn_idx% «main_loop2» args []))
  exact Fast.xValsA_fits x_distinct Fast.xmssOwn_xMap _
    (x_rows_ran (KeccakTable.ofValid hv) hb.2 hran hfr (xPcsAt_of hX _))

/-! ## leanSPHINCS -/

theorem find_sp_layer : coreProgram.find? fn_idx% «sp_layer» = some fn% «sp_layer» :=
  coreProgram_find?_at (j := idx% «sp_layer») rfl

/-- **Layer `l`'s call**, from the check's commands. -/
theorem sphincs_layer_call {C : CallRel} {rd : Reader} {ρ : SphName → E} (hs : Cmd.SatListC C rd ρ sphincsRef)
    {l : ℕ} (hl : l < Sphincs.layerCount) :
    C fn_idx% «sp_layer» ((spLayerArgs l).map (Tm.eval ρ)) [ρ (.t l), ρ (.b l)] := by
  have he : sphincsRef = (spPrologue ++ unroll 0 spTrees spForsTree ++ spForsKey) ++
      (spLayers ++ (spTop ++ spDigest)) := by simp only [sphincsRef, List.append_assoc]
  rw [he] at hs
  have h := ((Cmd.satListC_append _ _).mp ((Cmd.satListC_append _ _).mp hs).2).1
  simp only [spLayers, Cmd.satListC_cons, Cmd.SatC] at h
  have hl : l < 3 := hl
  obtain _ | _ | _ | l := l
  · exact h.1
  · exact h.2.2.1
  · exact h.2.2.2.2.2.1
  · omega

/-- **The leanSPHINCS check's hinted values fit its rows**: the decoder's obligation. -/
theorem sphincs_obligation (hR : LocatedRan) (hS : SpPcsAll Fast.sphincsPcs) :
    ∀ input (t : Execution guestProgram), ValidExecution guestProgram input t →
      B1.Main.SFitsV (End.svalsOf End.decoderPcs t.keccakRows (End.replayFp t.memory))
        (Located.RLg t.memory t.keccakRows) (Check.rdG t.memory t.keccakRows) (Located.replayFrameV t.memory) := by
  intro input t hv args hC
  have hV := Located.unfoldsV_replay (End.b2SoundL End.endPending_proved) hv
  set V := Located.replayFrameV t.memory
  set σ := V fn_idx% «main_loop3» args []
  have hb := (B1.Main.l3_holds_split (B1.Main.body_ofV hV B1.Main.find_loop3 hC).2).2
  obtain ⟨-, hsat, -⟩ := sphincs_fwd hb
  obtain ⟨hran, hfr⟩ := hR input t hv _ _ _ hC
  have hd := Fast.sphincs_maps_distinct
  have hT := Fast.sphincsOwn_maps
  have hA : ∀ l < Sphincs.layerCount, Fast.spLayerArgsA Fast.spTabs σ l = (spLayerArgs l).map (Tm.eval (sphMap.rho σ)) ∧
      Fast.spLayerRetsA Fast.spTabs σ l = [sphMap.rho σ (.t l), sphMap.rho σ (.b l)] := fun l hl =>
    ⟨Fast.spLayerArgsA_eq hd.1 hT σ hl, Fast.spLayerRetsA_eq hd.1 hT σ hl⟩
  have hcall : ∀ l < Sphincs.layerCount, Located.RLg t.memory t.keccakRows fn_idx% «sp_layer»
      (Fast.spLayerArgsA Fast.spTabs σ l) (Fast.spLayerRetsA Fast.spTabs σ l) := fun l hl => by
    rw [(hA l hl).1, (hA l hl).2]
    exact sphincs_layer_call hsat hl
  show Sig.SpFits _ _ (Fast.spValsA Fast.spTabs Fast.sphincsPcs t.keccakRows
    (End.replayFp t.memory fn_idx% «main_loop3» args [])
    (fun l => End.replayFp t.memory fn_idx% «sp_layer» (Fast.spLayerArgsA Fast.spTabs σ l) (Fast.spLayerRetsA Fast.spTabs σ l))
    σ (fun l => V fn_idx% «sp_layer» (Fast.spLayerArgsA Fast.spTabs σ l) (Fast.spLayerRetsA Fast.spTabs σ l)))
  refine Fast.spValsA_fits hd.1 hd.2 hT σ _ (fun l hl => ?_) (sp_rows_ran (KeccakTable.ofValid hv) hb hran hfr
    (fun l hl => (B1.Main.body_ofV hV find_sp_layer (hcall l hl)).2)
    (fun l hl => (hR input t hv _ _ _ (hcall l hl)).1) (fun l hl => (hR input t hv _ _ _ (hcall l hl)).2)
    (spPcsAt_of hS _ _))
  rw [(hA l hl).1, (hA l hl).2]
  exact Fast.spLayerAt_frame find_sp_layer hV hsat hl

end
end LeanVM.Guest.B1.Sig
