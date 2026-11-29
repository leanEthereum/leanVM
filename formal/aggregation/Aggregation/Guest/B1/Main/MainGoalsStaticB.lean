/-
  Aggregation.Guest.B1.Main.MainGoalsStaticB

  `main`'s statically bounded callees on an honest run, within their words: the goals of
  `MainGoalsF` and `MainGoalsG` (same proofs) with the bounded lifts of `MainStaticB`.
-/

module

public import Aggregation.Guest.B1.Main.MainGoalsF
public import Aggregation.Guest.B1.Main.MainGoalsG
public import Aggregation.Guest.B1.Main.MainStaticB
public import Aggregation.Guest.AcceptableChild
public import Aggregation.Guest.Data.NameStrings

/-!
# `main`'s static callees on an honest run, bounded

`MainGoalL1B` … `MainGoalStB`: `main_loop0`, `main_loop1`, `main_loop2`, `main_loop3` and
`statement_digest` complete (`CompleteAtDTB`) at the words `main` passes them, within the static
bounds (`SB`, `SK`, the loops' counts); `mainGoalL1B` … `mainGoalStB` prove them.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.B1.Digest
open LeanVM.Guest.Hints (claimCells cellsOfBytes cellOfBytes)
open LeanVM.Guest.Coverage (coveragePlan)
open LeanVM.Guest.B1 (CompleteAtD CompleteAtDTB Returns bufL completeAt_of_rel_pureBat)
open LeanVM.Guest.B1.Da (reads_of_memL exists_of_length_succ wLog)

@[expose] public section

/-! ## The goals, bounded -/

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ) (fp : ℕ) (seed : Digest) (s : NodeStatement)
  (w : NodeWitness) (SB SK : FnId → ℕ)

def MainGoalL1B : Prop :=
  (hm fs fp seed s w).nxd ≠ 0 →
    CompleteAtDTB fs cert 20 fn_idx% «main_loop0» (hLmain fs fp seed s w)
      [1, gen ^ (hm fs fp seed s w).nxd, (hm fs fp seed s w).a77,
          gen ^ (hm fs fp seed s w).nlx] (Returns []) (fun _ => True) ((hm fs fp seed s w).nxd *
          iterK fs SK fn_idx% «main_loop0» + fs fn_idx% «main_loop0»)

def MainGoalL2B : Prop :=
  (hm fs fp seed s w).nsd ≠ 0 →
    CompleteAtDTB fs cert 20 fn_idx% «main_loop1» (hLmain fs fp seed s w)
      [1, gen ^ (hm fs fp seed s w).nsd, (hm fs fp seed s w).a80,
          gen ^ (hm fs fp seed s w).nls] (Returns []) (fun _ => True) ((hm fs fp seed s w).nsd *
          iterK fs SK fn_idx% «main_loop1» + fs fn_idx% «main_loop1»)

def MainGoalL3B : Prop :=
  (hm fs fp seed s w).nrx ≠ 0 →
    CompleteAtDTB fs cert 23 fn_idx% «main_loop2» (hLmain fs fp seed s w)
      ([1, gen ^ (hm fs fp seed s w).nrx, gen ^ ((hm fs fp seed s w).nlx + (hm fs fp seed s w).nxd), (hm fs fp seed s w).a117, (hm fs fp seed s w).a77] ++ lxTagWords) (Returns []) (fun _ => True)
      ((hm fs fp seed s w).nrx * iterK fs SK fn_idx% «main_loop2» + fs fn_idx% «main_loop2»)

def MainGoalL4B : Prop :=
  (hm fs fp seed s w).nrs ≠ 0 →
    CompleteAtDTB fs cert 23 fn_idx% «main_loop3» (hLmain fs fp seed s w)
      [1, gen ^ (hm fs fp seed s w).nrs, gen ^ ((hm fs fp seed s w).nls + (hm fs fp seed s w).nsd),
        (hm fs fp seed s w).a117 * gen ^ ((hm fs fp seed s w).nlx + (hm fs fp seed s w).nxd),
        gen ^ (hm fs fp seed s w).nrx, (hm fs fp seed s w).a80, (hm fs fp seed s w).a119] (Returns [])
      (fun _ => True) ((hm fs fp seed s w).nrs * iterK fs SK fn_idx% «main_loop3» + fs
          fn_idx% «main_loop3»)

def MainGoalStB : Prop :=
  CompleteAtDTB fs cert 20 fn_idx% «statement_digest» (hLmain fs fp seed s w)
    [(digestHalves (hm fs fp seed s w).seed).1, (digestHalves (hm fs fp seed s w).seed).2,
      (digestHalves (hm fs fp seed s w).xd).1, (digestHalves (hm fs fp seed s w).xd).2,
      (digestHalves (hm fs fp seed s w).sd).1, (digestHalves (hm fs fp seed s w).sd).2,
      (digestHalves (hm fs fp seed s w).dap).1, (digestHalves (hm fs fp seed s w).dap).2,
      (hm fs fp seed s w).a417] (Returns (B1.Digest.digestCells (hm fs fp seed s w).sdg)) (fun _ => True)
    (SB fn_idx% «statement_digest»)

variable {fs cert fp seed s w SB SK} {bytecode : List K}

/-- **`main_loop0`, `main_loop1` within their static bounds.** -/
theorem mainGoalL1B (hT : TotalLeOn coreProgram fs fn_idx% «main_loop0» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop0» + fs fn_idx% «main_loop0»))
    (hl : (hm fs fp seed s w).nxd < 2 ^ 64 - 1) : MainGoalL1B fs cert fp seed s w SK := fun hne =>
  (completeAt_of_rel_pureBat mfLoop_pure (by simp [mfLoopSet]) (fun rd _ => mfL1_rel rd _ _ hne) 20
    fun rd t hn hv hb => by
      have := hT rd t _ _ hn (loopPre_gen (Nat.pos_of_ne_zero hne) hl _) hv hb
      simpa [logG_gen_pow hl] using this).toDTB

theorem mainGoalL2B (hT : TotalLeOn coreProgram fs fn_idx% «main_loop1» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop1» + fs fn_idx% «main_loop1»))
    (hl : (hm fs fp seed s w).nsd < 2 ^ 64 - 1) : MainGoalL2B fs cert fp seed s w SK := fun hne =>
  (completeAt_of_rel_pureBat mfLoop_pure (by simp [mfLoopSet]) (fun rd _ => mfL2_rel rd _ _ hne) 20
    fun rd t hn hv hb => by
      have := hT rd t _ _ hn (loopPre_gen (Nat.pos_of_ne_zero hne) hl _) hv hb
      simpa [logG_gen_pow hl] using this).toDTB

/-- **`statement_digest` on the claim lists' digests and the deferred claim**, a bytecode of
`2^23` words making the deferred claim `24` cells. -/
theorem mainGoalStB {bytecode : List K} (hR : NodeRelation bytecode seed s w)
    (hbl : bytecode.length = 2 ^ bytecodeVars) {SB : FnId → ℕ}
    (hT : TotalLe coreProgram fs fn_idx% «statement_digest» (fun _ => SB fn_idx% «statement_digest»)) :
    MainGoalStB fs cert fp seed s w SB := by
  have hlen : s.deferredClaim.cells.length = 24 := by
    have h1 : s.deferredClaim.bytecodePoint.length = Nat.log2 bytecode.length := hR.hasBytecodeShape
    rw [hbl, Nat.log2_two_pow] at h1
    simp [DeferredBytecodeClaim.cells, h1, bytecodeVars]
  refine statement_completeAtB fs cert _ hT fun rd h => ?_
  have h9 := mf_reads fs fp seed s w h (i := 9) (by omega)
  exact ⟨s.deferredClaim.cells, hlen, h9, congrArg digestCells (statementDigest_of_parts
    (digestBytes_eq_cells _) (digestBytes_eq_cells _) (digestBytes_eq_cells _)
    (digestBytes_eq_cells _) rfl)⟩

/-- **`main_loop2` on an honest run.** -/
theorem mainGoalL3B (hn : NodeRelation bytecode seed s w) (hl : GuestLimits s w)
    (hc : Sig.verify_lean_xmss_complete_Spec) {SK : FnId → ℕ}
    (hT : TotalLeOn coreProgram fs fn_idx% «main_loop2» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop2» + fs fn_idx% «main_loop2»)) :
    MainGoalL3B fs cert fp seed s w SK := by
  intro h0
  have hpos : 0 < (hRawX s w).length := Nat.pos_of_ne_zero h0
  have hb := regions_lt hl
  have hnl : (hRawX s w).length ≤ rX s w := xRaw_le hl.signatureClaimsHeld
  have hX : s.claims.xmss.length ≤ rX s w := Nat.le_add_right _ _
  have h := rawX_completeAtB fs cert hc (rawXD fs fp hn (hRawX s w)[0]) (by omega) (by omega) hT 0 hpos
  rw [pow_zero] at h
  exact h

/-- **`main_loop3` on an honest run.** -/
theorem mainGoalL4B (hn : NodeRelation bytecode seed s w) (hl : GuestLimits s w)
    (hc : Sig.SphincsCompleteSpecs) {SK : FnId → ℕ}
    (hT : TotalLeOn coreProgram fs fn_idx% «main_loop3» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop3» + fs fn_idx% «main_loop3»)) :
    MainGoalL4B fs cert fp seed s w SK := by
  intro h0
  have hpos : 0 < (hRawS s w).length := Nat.pos_of_ne_zero h0
  have hb := regions_lt hl
  have hnl : (hRawS s w).length ≤ rY s w := sRaw_le hl.signatureClaimsHeld
  have hY : s.claims.sphincs.length ≤ rY s w := Nat.le_add_right _ _
  have h := rawS_completeAtB fs cert hc (rawSD fs fp hn (hRawS s w)[0]) (by omega) (by omega) hT 0 hpos
  rw [pow_zero, pow_add (a := gen) (hPos seed s w fs fp 2)] at h
  exact h

end
end LeanVM.Guest.B1.Main
