/-
  Guest.Functions.Main.MainHonestB

  `main` placed on a node's honest run within its words, before any memory: from its callees
  within their bounds, `main`'s size at most `mainB` of their bounds.
-/

module

public import Guest.Functions.Main.MainHonestT
public import Guest.AcceptableChild
public import Guest.Data.NameStrings
public import Guest.Functions.Main.MainGoalsF
public import Guest.Functions.Main.MainGoalsG
public import Guest.Functions.Main.KidCoverAtB
public import Guest.Functions.Main.RawAt
public import Guest.CompletenessBounds.Bounded
public import Guest.Memory.LoopPre
public import Guest.Functions.Main.IterK

/-!
# `main`'s static callees, bounded

The static bounds' convention: `SB g` bounds every valid tree of a statically bounded callee `g`
(`TotalLe coreProgram fs g (fun _ => SB g)`), `SK g` an iteration of a statically bounded loop
helper `g` (`TotalLeOn coreProgram fs g LoopPre (fun a => logG (a.getD 1 0) * SK g)`), the phantom
frame `fs g` its run leaves once (its last iteration's untaken tail call) charged to each iteration;
a call site charges it once, `iterK fs SK g` words per iteration and `fs g` for the run.
`rawX_completeAtB`, `rawS_completeAtB`: the raw signatures' loops within those bounds
(`statement_completeAtB` is in `KidCoverAtB`).
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open Common.Parameters
open Common.Parameters (gen)
open LeanVM.Guest.Functions.Digest LeanVM.Guest.Functions.ForwardEval
open LeanVM.Guest.Functions.Da (relAtIn_atoms RunIn SlOk slEvs_holds regionL_of_mem limb0_gen_pow_mul)
open LeanVM.Guest.Functions (CompleteAtD CompleteAtDTB Returns DisjL Within disj_append within_append LowDef
  completeAt_of_rel_pureD completeAt_of_rel_pureBat completeAtDTB_of_relIn)

@[expose] public section

/-- A loop helper's call from `g^i` to `g^e`, `i < e < 2^64 - 1`, satisfies `LoopPre`. -/
theorem loopPre_pow {i e : ℕ} (hie : i < e) (he : e < 2 ^ 64 - 1) (rest : List E) :
    LoopPre (gen ^ i :: gen ^ e :: rest) :=
  ⟨i, e, by simp [gen_pow_eq_ofK], by simp [gen_pow_eq_ofK], hie, he⟩

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ)

/-- **`main_loop2` within its static bound**, from every counter below the count. -/
theorem rawX_completeAtB (hc : Sig.verify_lean_xmss_complete_Spec) {nrx X cv tb : ℕ} {Lin : Layout}
    (D : RawXData nrx X cv tb Lin) (hX : X ≤ 2 ^ 23) (hnrx : nrx < 2 ^ 34) {SK : FnId → ℕ}
    (hT : TotalLeOn coreProgram fs fn_idx% «main_loop2» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop2» + fs fn_idx% «main_loop2»)) :
    ∀ i < nrx, CompleteAtDTB fs cert 23 fn_idx% «main_loop2» Lin
      ([gen ^ i, gen ^ nrx, gen ^ X, gen ^ cv, gen ^ tb] ++ lxTagWords) (Returns []) (fun _ => True)
      (nrx * iterK fs SK fn_idx% «main_loop2» + fs fn_idx% «main_loop2») := fun i hi =>
  completeAtDTB_of_relIn raw3_pure (by simp)
    (fun rd t rets' hn hv hb => by
      have := hT rd t _ rets' hn (loopPre_pow hi (by omega) _) hv hb
      simpa [logG_gen_pow (show nrx < 2 ^ 64 - 1 by omega)] using this)
    fun rd hl hL => rawX_relIn hc D hX hnrx hl hL i hi

/-- **`main_loop3` within its static bound**, from every counter below the count. -/
theorem rawS_completeAtB (hc : Sig.SphincsCompleteSpecs)
    {nrs Y X nrx cv tb bb : ℕ} {Lin : Layout} (D : RawSData nrs Y X nrx cv tb bb Lin)
    (hY : Y ≤ 2 ^ 23) (hnrs : nrs < 2 ^ 34) {SK : FnId → ℕ}
    (hT : TotalLeOn coreProgram fs fn_idx% «main_loop3» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop3» + fs fn_idx% «main_loop3»)) :
    ∀ j < nrs, CompleteAtDTB fs cert 23 fn_idx% «main_loop3» Lin
      [gen ^ j, gen ^ nrs, gen ^ Y, gen ^ (cv + X), gen ^ nrx, gen ^ tb, gen ^ bb] (Returns [])
      (fun _ => True) (nrs * iterK fs SK fn_idx% «main_loop3» + fs fn_idx% «main_loop3») := fun j hj =>
  completeAtDTB_of_relIn raw4_pure (by simp)
    (fun rd t rets' hn hv hb => by
      have := hT rd t _ rets' hn (loopPre_pow hj (by omega) _) hv hb
      simpa [logG_gen_pow (show nrs < 2 ^ 64 - 1 by omega)] using this)
    fun rd hl hL => rawS_relIn hc D hY hnrs hl hL j hj

end
end LeanVM.Guest.Functions.Main
/-!
# `main`'s static callees on an honest run, bounded

`MainGoalL1B` … `MainGoalStB`: `main_loop0`, `main_loop1`, `main_loop2`, `main_loop3` and
`statement_digest` complete (`CompleteAtDTB`) at the words `main` passes them, within the static
bounds (`SB`, `SK`, the loops' counts); `mainGoalL1B` … `mainGoalStB` prove them.
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
  LeanVM.Guest.Value.Keccak Common.Parameters
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node Common
  Common.KeccakHash Common.Parameters
open LeanVM.Guest.Functions.Digest
open LeanVM.Guest.Hints (claimCells cellsOfBytes cellOfBytes)
open LeanVM.Guest.Coverage (coveragePlan)
open LeanVM.Guest.Functions (CompleteAtD CompleteAtDTB Returns bufL completeAt_of_rel_pureBat)
open LeanVM.Guest.Functions.Da (reads_of_memL exists_of_length_succ wLog)

@[expose] public section

/-! ## The goals, bounded -/

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ) (fp : ℕ) (iv : Digest256) (s : NodeStatement)
  (w : NodeWitness) (SB SK : FnId → ℕ)

def MainGoalL1B : Prop :=
  (hm fs fp iv s w).nxd ≠ 0 →
    CompleteAtDTB fs cert 20 fn_idx% «main_loop0» (hLmain fs fp iv s w)
      [1, gen ^ (hm fs fp iv s w).nxd, (hm fs fp iv s w).a77,
          gen ^ (hm fs fp iv s w).nlx] (Returns []) (fun _ => True) ((hm fs fp iv s w).nxd *
          iterK fs SK fn_idx% «main_loop0» + fs fn_idx% «main_loop0»)

def MainGoalL2B : Prop :=
  (hm fs fp iv s w).nsd ≠ 0 →
    CompleteAtDTB fs cert 20 fn_idx% «main_loop1» (hLmain fs fp iv s w)
      [1, gen ^ (hm fs fp iv s w).nsd, (hm fs fp iv s w).a80,
          gen ^ (hm fs fp iv s w).nls] (Returns []) (fun _ => True) ((hm fs fp iv s w).nsd *
          iterK fs SK fn_idx% «main_loop1» + fs fn_idx% «main_loop1»)

def MainGoalL3B : Prop :=
  (hm fs fp iv s w).nrx ≠ 0 →
    CompleteAtDTB fs cert 23 fn_idx% «main_loop2» (hLmain fs fp iv s w)
      ([1, gen ^ (hm fs fp iv s w).nrx, gen ^ ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd), (hm fs fp iv s w).a117, (hm fs fp iv s w).a77] ++ lxTagWords) (Returns []) (fun _ => True)
      ((hm fs fp iv s w).nrx * iterK fs SK fn_idx% «main_loop2» + fs fn_idx% «main_loop2»)

def MainGoalL4B : Prop :=
  (hm fs fp iv s w).nrs ≠ 0 →
    CompleteAtDTB fs cert 23 fn_idx% «main_loop3» (hLmain fs fp iv s w)
      [1, gen ^ (hm fs fp iv s w).nrs, gen ^ ((hm fs fp iv s w).nls + (hm fs fp iv s w).nsd),
        (hm fs fp iv s w).a117 * gen ^ ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd),
        gen ^ (hm fs fp iv s w).nrx, (hm fs fp iv s w).a80, (hm fs fp iv s w).a119] (Returns [])
      (fun _ => True) ((hm fs fp iv s w).nrs * iterK fs SK fn_idx% «main_loop3» + fs
          fn_idx% «main_loop3»)

def MainGoalStB : Prop :=
  CompleteAtDTB fs cert 20 fn_idx% «statement_digest» (hLmain fs fp iv s w)
    [(digestHalves (hm fs fp iv s w).iv).1, (digestHalves (hm fs fp iv s w).iv).2,
      (digestHalves (hm fs fp iv s w).xd).1, (digestHalves (hm fs fp iv s w).xd).2,
      (digestHalves (hm fs fp iv s w).sd).1, (digestHalves (hm fs fp iv s w).sd).2,
      (digestHalves (hm fs fp iv s w).dap).1, (digestHalves (hm fs fp iv s w).dap).2,
      (hm fs fp iv s w).a417] (Returns (digestCells (hm fs fp iv s w).sdg)) (fun _ => True)
    (SB fn_idx% «statement_digest»)

variable {fs cert fp iv s w SB SK} {bytecode : List K}

/-- **`main_loop0`, `main_loop1` within their static bounds.** -/
theorem mainGoalL1B (hT : TotalLeOn coreProgram fs fn_idx% «main_loop0» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop0» + fs fn_idx% «main_loop0»))
    (hl : (hm fs fp iv s w).nxd < 2 ^ 64 - 1) : MainGoalL1B fs cert fp iv s w SK := fun hne =>
  (completeAt_of_rel_pureBat mfLoop_pure (by simp [mfLoopSet]) (fun rd _ => mfL1_rel rd _ _ hne) 20
    fun rd t hn hv hb => by
      have := hT rd t _ _ hn (loopPre_gen (Nat.pos_of_ne_zero hne) hl _) hv hb
      simpa [logG_gen_pow hl] using this).toDTB

theorem mainGoalL2B (hT : TotalLeOn coreProgram fs fn_idx% «main_loop1» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop1» + fs fn_idx% «main_loop1»))
    (hl : (hm fs fp iv s w).nsd < 2 ^ 64 - 1) : MainGoalL2B fs cert fp iv s w SK := fun hne =>
  (completeAt_of_rel_pureBat mfLoop_pure (by simp [mfLoopSet]) (fun rd _ => mfL2_rel rd _ _ hne) 20
    fun rd t hn hv hb => by
      have := hT rd t _ _ hn (loopPre_gen (Nat.pos_of_ne_zero hne) hl _) hv hb
      simpa [logG_gen_pow hl] using this).toDTB

/-- **`statement_digest` on the claim lists' digests and the deferred claim**, a bytecode of
`2^23` words making the deferred claim `24` cells. -/
theorem mainGoalStB {bytecode : List K} (hR : NodeRelation bytecode iv s w)
    (hbl : bytecode.length = 2 ^ bytecodeVars) {SB : FnId → ℕ}
    (hT : TotalLe coreProgram fs fn_idx% «statement_digest» (fun _ => SB fn_idx% «statement_digest»)) :
    MainGoalStB fs cert fp iv s w SB := by
  have hlen : s.deferredClaim.toWords.length = 24 := by
    have h1 : s.deferredClaim.bytecodePoint.length = Nat.log2 bytecode.length := hR.hasBytecodeShape
    rw [hbl, Nat.log2_two_pow] at h1
    simp [BytecodeClaim.toWords, h1, bytecodeVars]
  refine statement_completeAtB fs cert _ hT fun rd h => ?_
  have h9 := mf_reads fs fp iv s w h (i := 9) (by omega)
  exact ⟨s.deferredClaim.toWords, hlen, h9, congrArg digestCells (statementDigest_of_parts
    (digestBytes_eq_cells _) (digestBytes_eq_cells _) (digestBytes_eq_cells _)
    (digestBytes_eq_cells _) rfl)⟩

/-- **`main_loop2` on an honest run.** -/
theorem mainGoalL3B (hn : NodeRelation bytecode iv s w) (hl : GuestLimits s w)
    (hc : Sig.verify_lean_xmss_complete_Spec) {SK : FnId → ℕ}
    (hT : TotalLeOn coreProgram fs fn_idx% «main_loop2» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop2» + fs fn_idx% «main_loop2»)) :
    MainGoalL3B fs cert fp iv s w SK := by
  intro h0
  have hpos : 0 < (hRawX s w).length := Nat.pos_of_ne_zero h0
  have hb := regions_lt hl
  have hnl : (hRawX s w).length ≤ rX s w := xRaw_le hl.signatureClaimsHeld
  have hX : s.claims.xmss.length ≤ rX s w := Nat.le_add_right _ _
  have h := rawX_completeAtB fs cert hc (rawXD fs fp hn (hRawX s w)[0]) (by omega) (by omega) hT 0 hpos
  rw [pow_zero] at h
  exact h

/-- **`main_loop3` on an honest run.** -/
theorem mainGoalL4B (hn : NodeRelation bytecode iv s w) (hl : GuestLimits s w)
    (hc : Sig.SphincsCompleteSpecs) {SK : FnId → ℕ}
    (hT : TotalLeOn coreProgram fs fn_idx% «main_loop3» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop3» + fs fn_idx% «main_loop3»)) :
    MainGoalL4B fs cert fp iv s w SK := by
  intro h0
  have hpos : 0 < (hRawS s w).length := Nat.pos_of_ne_zero h0
  have hb := regions_lt hl
  have hnl : (hRawS s w).length ≤ rY s w := sRaw_le hl.signatureClaimsHeld
  have hY : s.claims.sphincs.length ≤ rY s w := Nat.le_add_right _ _
  have h := rawS_completeAtB fs cert hc (rawSD fs fp hn (hRawS s w)[0]) (by omega) (by omega) hT 0 hpos
  rw [pow_zero, pow_add (a := gen) (hPos iv s w fs fp 2)] at h
  exact h

end
end LeanVM.Guest.Functions.Main
/-!
# `main` on an honest run, within its words

`MainBs`: the bounds of `main`'s non-static callees (its claim lists' digests, `da_verify`,
`aggregate_claims`, the children's loop). `mBs`: every callee's bound, aligned with `mKids`: the
static ones' (`SB`, the loops' counts times `SK`), then `MainBs`'.
`MainStaticGoalsB`: the static callees within those bounds (`mainStaticGoalsB_of`).
`MainPreds.withTotal`: each non-static callee's predicate with its tree's words within its bound.
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node Common
open LeanVM.Guest.Functions (LowDef DisjL Within Kid CompleteAtD CompleteAtDT CompleteAtDTB KidsDTB Returns
  kidsBoundL)

@[expose] public section

/-- **The bounds of `main`'s non-static callees.** -/
structure MainBs where
  Bx : ℕ
  Bs : ℕ
  Bd : ℕ
  Ba : ℕ
  B5 : ℕ

/-- **Every callee's bound**, aligned with `mKids`. -/
def mBs (fs SB SK : FnId → ℕ) (m : MainIn) (b : MainBs) : List ℕ :=
  [b.Bx, b.Bs, m.nxd * iterK fs SK fn_idx% «main_loop0» + fs fn_idx% «main_loop0»,
      m.nsd * iterK fs SK fn_idx% «main_loop1» + fs fn_idx% «main_loop1»,
    m.nrx * iterK fs SK fn_idx% «main_loop2» + fs fn_idx% «main_loop2»,
        m.nrs * iterK fs SK fn_idx% «main_loop3» + fs fn_idx% «main_loop3»] ++ (if m.nd = 1 then [b.Bd]
        else []) ++ [b.B5] ++
    (if m.nc = 0 then [] else [b.Ba]) ++ [SB fn_idx% «statement_digest»]

/-- **`main`'s words**, its callees within `mBs`. -/
def mainBH (fs : FnId → ℕ) (SB SK : FnId → ℕ) (d : MainData) (m : MainIn) (Lin : Layout)
    (b : MainBs) : ℕ :=
  mainB fs d (mKids m Lin) (mBs fs SB SK m b)

/-- Each non-static callee's predicate, its tree's words within its bound. -/
def MainPreds.withTotal (p : MainPreds) (fs : FnId → ℕ) (b : MainBs) : MainPreds :=
  ⟨fun t => p.Px t ∧ t.total fs ≤ b.Bx, fun t => p.Ps t ∧ t.total fs ≤ b.Bs,
    fun t => p.Pd t ∧ t.total fs ≤ b.Bd, fun t => p.Pa t ∧ t.total fs ≤ b.Ba,
    fun t => p.T5 t ∧ t.total fs ≤ b.B5⟩

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ) (fp : ℕ) (iv : Digest256) (s : NodeStatement)
  (w : NodeWitness)

/-- **`main`'s static callees within their bounds.** -/
structure MainStaticGoalsB (SB SK : FnId → ℕ) : Prop where
  l1 : MainGoalL1B fs cert fp iv s w SK
  l2 : MainGoalL2B fs cert fp iv s w SK
  l3 : MainGoalL3B fs cert fp iv s w SK
  l4 : MainGoalL4B fs cert fp iv s w SK
  st : MainGoalStB fs cert fp iv s w SB

variable {fs cert fp iv s w} {bytecode : List K}

/-- **The static bounds of `main`'s own static callees** (G7-cnt's certificates). -/
structure MainStaticsMain (fs : FnId → ℕ) (SB SK : FnId → ℕ) : Prop where
  l1 : TotalLeOn coreProgram fs fn_idx% «main_loop0» LoopPre
    (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop0» + fs fn_idx% «main_loop0»)
  l2 : TotalLeOn coreProgram fs fn_idx% «main_loop1» LoopPre
    (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop1» + fs fn_idx% «main_loop1»)
  l3 : TotalLeOn coreProgram fs fn_idx% «main_loop2» LoopPre
    (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop2» + fs fn_idx% «main_loop2»)
  l4 : TotalLeOn coreProgram fs fn_idx% «main_loop3» LoopPre
    (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop3» + fs fn_idx% «main_loop3»)
  st : TotalLe coreProgram fs fn_idx% «statement_digest» (fun _ => SB fn_idx% «statement_digest»)

/-- **`main`'s static callees on the honest run, within their bounds.** -/
theorem mainStaticGoalsB_of {SB SK : FnId → ℕ} (hbl : bytecode.length = 2 ^ 23)
    (hr : NodeRelation bytecode iv s w) (hl : GuestLimits s w)
    (hxc : Sig.verify_lean_xmss_complete_Spec)
    (hsc : Sig.SphincsCompleteSpecs) (hS : MainStaticsMain fs SB SK) :
    MainStaticGoalsB fs cert fp iv s w SB SK := by
  have hb : MainBounds (2 ^ 23) (hm fs fp iv s w) := hData_bounds hl fs fp
  exact ⟨mainGoalL1B hS.l1 (by have := hb.xd; omega), mainGoalL2B hS.l2 (by have := hb.sd; omega),
    mainGoalL3B hr hl hxc hS.l3, mainGoalL4B hr hl hsc hS.l4, mainGoalStB hr hbl hS.st⟩

end
end LeanVM.Guest.Functions.Main
