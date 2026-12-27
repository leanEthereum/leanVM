/-
  LeanVM.Guest.B1.Main.MainHonestB

  `main` placed on a node's honest run within its words, before any memory: from its callees
  within their bounds, `main`'s size at most `mainB` of their bounds.
-/

module

public import LeanVM.Guest.B1.Main.MainHonestT
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Main.MainGoalsF
import LeanVM.Guest.B1.Main.MainGoalsG
import LeanVM.Guest.B1.Main.LeanPcsPinAt
import LeanVM.Guest.B1.Main.KidCoverAtB
import LeanVM.Guest.B1.Main.DigestCells
public import LeanVM.Guest.B1.Main.RawAt
public import LeanVM.Guest.B1.Main.RawAtSP
public import LeanVM.Guest.Budget.Bounded
public import LeanVM.Core.Memory.LoopPre
public import LeanVM.Guest.B1.Main.IterK
public import LeanVM.Guest.B1.Main.MainAt
public import LeanVM.Core.Memory.Size
import LeanVM.Guest.B1.Main.KidCoverAt
import LeanVM.Guest.B1.Main.Basic
import LeanVM.Core.Value.Bits
import LeanVM.Guest.Batch.Node
import LeanVM.Guest.B1.Da.Witness

/-!
# `main`'s static callees, bounded

The static bounds' convention: `SB g` bounds every valid tree of a statically bounded callee `g`
(`TotalLe coreProgram fs g (fun _ => SB g)`), `SK g` an iteration of a statically bounded loop
helper `g` (`TotalLeOn coreProgram fs g LoopPre (fun a => logG (a.getD 1 0) * SK g)`), the phantom
frame `fs g` its run leaves once (its last iteration's untaken tail call) charged to each iteration;
a call site charges it once, `iterK fs SK g` words per iteration and `fs g` for the run.
`rawX_completeAtB`: `main_loop3` within those bounds (`main_loop4`'s is `RawAtSP`'s
`rawS_completeAtB`) (`statement_completeAtB` is in `KidCoverAtB`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1.Digest LeanVM.Guest.B1.Fwd
open LeanVM.Guest.B1.Da (relAtIn_atoms RunIn SlOk slEvs_holds regionL_of_mem limb0_gen_pow_mul)
open LeanVM.Guest.B1 (CompleteAtDTB Returns DisjL Within disj_append within_append LowDef
  completeAt_of_rel_pureBat completeAtDTB_of_relIn)

@[expose] public section

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ)

/-- **`main_loop3` within its static bound**, from every counter below the count. -/
theorem rawX_completeAtB {nrx X tb : ℕ} {Lin : Layout}
    (D : RawXData nrx X tb Lin) (hX : B1.Digest.slotCells * X ≤ 2 ^ 23) (hnrx : nrx < 2 ^ 34) {SK : FnId → ℕ}
    (hT : TotalLeOn coreProgram fs fn_idx% «main_loop3» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop3» + fs fn_idx% «main_loop3»)) :
    ∀ i < nrx, CompleteAtDTB fs cert 23 fn_idx% «main_loop3» Lin
      ([gen ^ i, gen ^ nrx, gen ^ (B1.Digest.slotCells * (X - 1)), gen ^ tb]) (Returns []) (fun _ => True)
      (nrx * iterK fs SK fn_idx% «main_loop3» + fs fn_idx% «main_loop3») := fun i hi =>
  completeAtDTB_of_relIn rawX_pure (by simp)
    (fun rd t rets' hn hv hb => by
      have := hT rd t _ rets' hn (loopPre_pow hi (by omega) _) hv hb
      simpa [logG_gen_pow (show nrx < 2 ^ 64 - 1 by omega)] using this)
    fun rd hl hL => rawX_relIn D hX hnrx hl hL i hi

end
end LeanVM.Guest.B1.Main

/-!
# `main`'s static callees on an honest run, bounded

`MainGoalDupXB` … `MainGoalStB`: `main_loop0`, `main_loop1`, `main_loop2`, `main_loop3`,
`main_loop4`, `main_loop6` and `statement_digest` complete (`CompleteAtDTB`) at the words `main`
passes them, within the static bounds (`SB`, `SK`, the loops' counts); `mainGoalDupXB` …
`mainGoalStB` prove them.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Core.Value.Keccak LeanVM.Guest.Value.Keccak
open LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.B1.Digest
open LeanVM.Guest.Hints (cellsOfBytes cellOfBytes)
open LeanVM.Guest.Coverage (coveragePlan)
open LeanVM.Guest.B1 (CompleteAtDTB Returns bufL completeAt_of_rel_pureBat)
open LeanVM.Guest.B1.Da (reads_of_memL exists_of_length_succ wLog)

@[expose] public section

/-! ## The goals, bounded -/

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ) (fp : ℕ) (iv : Digest256) (s : NodeStatement)
  (w : NodeWitness) (SB SK : FnId → ℕ)

def MainGoalDupXB : Prop :=
  (hm fs fp iv s w).nxd ≠ 0 →
    CompleteAtDTB fs cert 20 fn_idx% «main_loop0» (hLmain fs fp iv s w)
      [1, gen ^ (hm fs fp iv s w).nxd, (hm fs fp iv s w).a77,
          gen ^ (hm fs fp iv s w).nlx] (Returns []) (fun _ => True) ((hm fs fp iv s w).nxd *
          iterK fs SK fn_idx% «main_loop0» + fs fn_idx% «main_loop0»)

def MainGoalDupSB : Prop :=
  (hm fs fp iv s w).nsd ≠ 0 →
    CompleteAtDTB fs cert 20 fn_idx% «main_loop1» (hLmain fs fp iv s w)
      [1, gen ^ (hm fs fp iv s w).nsd, (hm fs fp iv s w).a80,
          gen ^ (hm fs fp iv s w).nls] (Returns []) (fun _ => True) ((hm fs fp iv s w).nsd *
          iterK fs SK fn_idx% «main_loop1» + fs fn_idx% «main_loop1»)

def MainGoalDupPB : Prop :=
  (hm fs fp iv s w).npd ≠ 0 →
    CompleteAtDTB fs cert 20 fn_idx% «main_loop2» (hLmain fs fp iv s w)
      [1, gen ^ (hm fs fp iv s w).npd, (hm fs fp iv s w).aPc,
          gen ^ (hm fs fp iv s w).npc] (Returns []) (fun _ => True) ((hm fs fp iv s w).npd *
          iterK fs SK fn_idx% «main_loop2» + fs fn_idx% «main_loop2»)

def MainGoalRawXB : Prop :=
  (hm fs fp iv s w).nrx ≠ 0 →
    CompleteAtDTB fs cert 23 fn_idx% «main_loop3» (hLmain fs fp iv s w)
      ([1, gen ^ (hm fs fp iv s w).nrx, lastG ((hm fs fp iv s w).nlx + (hm fs fp iv s w).nxd), (hm fs fp iv s w).a77]) (Returns []) (fun _ => True)
      ((hm fs fp iv s w).nrx * iterK fs SK fn_idx% «main_loop3» + fs fn_idx% «main_loop3»)

def MainGoalRawSB : Prop :=
  (hm fs fp iv s w).nrs ≠ 0 →
    CompleteAtDTB fs cert 23 fn_idx% «main_loop4» (hLmain fs fp iv s w)
      [1, gen ^ (hm fs fp iv s w).nrs, lastG ((hm fs fp iv s w).nls + (hm fs fp iv s w).nsd),
        B1.Digest.markE * gen ^ (hm fs fp iv s w).nrx, (hm fs fp iv s w).a80, (hm fs fp iv s w).tabsW] (Returns [])
      (fun _ => True) ((hm fs fp iv s w).nrs * iterK fs SK fn_idx% «main_loop4» + fs
          fn_idx% «main_loop4»)

/-- The loop that pins the leanPCS table's padding, on every slot of the table. -/
def MainGoalLeanPcsPinB : Prop :=
  (hm fs fp iv s w).npc + (hm fs fp iv s w).npd ≠ 0 →
    CompleteAtDTB fs cert 23 fn_idx% «main_loop6» (hLmain fs fp iv s w)
      [1, gen ^ ((hm fs fp iv s w).npc + (hm fs fp iv s w).npd), (hm fs fp iv s w).aPc] (Returns [])
      (fun _ => True) (((hm fs fp iv s w).npc + (hm fs fp iv s w).npd) * iterK fs SK fn_idx% «main_loop6» +
        fs fn_idx% «main_loop6»)

def MainGoalStB : Prop :=
  CompleteAtDTB fs cert 20 fn_idx% «statement_digest» (hLmain fs fp iv s w)
    [(digestHalves (hm fs fp iv s w).iv).1, (digestHalves (hm fs fp iv s w).iv).2,
      (digestHalves (hm fs fp iv s w).xd).1, (digestHalves (hm fs fp iv s w).xd).2,
      (digestHalves (hm fs fp iv s w).sd).1, (digestHalves (hm fs fp iv s w).sd).2,
      (digestHalves (hm fs fp iv s w).pd).1, (digestHalves (hm fs fp iv s w).pd).2,
      (digestHalves (hm fs fp iv s w).dap).1, (digestHalves (hm fs fp iv s w).dap).2,
      (hm fs fp iv s w).a417] (Returns (digestCells (hm fs fp iv s w).sdg)) (fun _ => True)
    (SB fn_idx% «statement_digest»)

variable {fs cert fp iv s w SB SK} {bytecode : List K}

/-- **`main_loop0`, `main_loop1` within their static bounds.** -/
theorem mainGoalDupXB (hT : TotalLeOn coreProgram fs fn_idx% «main_loop0» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop0» + fs fn_idx% «main_loop0»))
    (hl : (hm fs fp iv s w).nxd < 2 ^ 64 - 1) : MainGoalDupXB fs cert fp iv s w SK := fun hne =>
  (completeAt_of_rel_pureBat mfLoop_pure (by simp [mfLoopSet]) (fun rd _ => mfDupX_rel rd _ _ hne) 20
    fun rd t hn hv hb => by
      have := hT rd t _ _ hn (loopPre_gen (Nat.pos_of_ne_zero hne) hl _) hv hb
      simpa [logG_gen_pow hl] using this).toDTB

theorem mainGoalDupSB (hT : TotalLeOn coreProgram fs fn_idx% «main_loop1» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop1» + fs fn_idx% «main_loop1»))
    (hl : (hm fs fp iv s w).nsd < 2 ^ 64 - 1) : MainGoalDupSB fs cert fp iv s w SK := fun hne =>
  (completeAt_of_rel_pureBat mfLoop_pure (by simp [mfLoopSet]) (fun rd _ => mfDupS_rel rd _ _ hne) 20
    fun rd t hn hv hb => by
      have := hT rd t _ _ hn (loopPre_gen (Nat.pos_of_ne_zero hne) hl _) hv hb
      simpa [logG_gen_pow hl] using this).toDTB

/-- **`main_loop2` within its static bound.** -/
theorem mainGoalDupPB (hT : TotalLeOn coreProgram fs fn_idx% «main_loop2» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop2» + fs fn_idx% «main_loop2»))
    (hl : (hm fs fp iv s w).npd < 2 ^ 64 - 1) : MainGoalDupPB fs cert fp iv s w SK := fun hne =>
  (completeAt_of_rel_pureBat mfLoop_pure (by simp [mfLoopSet]) (fun rd _ => mfDupP_rel rd _ _ hne) 20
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
  have h9 := mf_reads fs fp iv s w h (i := 8) (by omega)
  refine ⟨s.deferredClaim.toWords, hlen, h9, fun c hc => ?_, congrArg digestCells (statementDigest_of_parts
    (digestBytes_eq_cells _) (digestBytes_eq_cells _) (digestBytes_eq_cells _) (digestBytes_eq_cells _)
    (digestBytes_eq_cells _) rfl)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **`main_loop3` on an honest run.** -/
theorem mainGoalRawXB (hn : NodeRelation bytecode iv s w) (hl : GuestLimits s w) {SK : FnId → ℕ}
    (hT : TotalLeOn coreProgram fs fn_idx% «main_loop3» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop3» + fs fn_idx% «main_loop3»)) :
    MainGoalRawXB fs cert fp iv s w SK := by
  intro h0
  have hpos : 0 < (hRawX s w).length := Nat.pos_of_ne_zero h0
  have hb := regions_lt hl
  have hnl : (hRawX s w).length ≤ rX s w := xRaw_le hl.signatureClaimsHeld
  have hX : s.claims.xmss.length ≤ rX s w := Nat.le_add_right _ _
  have h := rawX_completeAtB fs cert (rawXD fs fp hn (hRawX s w)[0]) (by simp only [B1.Digest.slotCells]; omega) (by omega) hT 0 hpos
  rw [pow_zero, ← lastG_eq (by omega)] at h
  exact h

/-- **`main_loop4` on an honest run.** -/
theorem mainGoalRawSB (hn : NodeRelation bytecode iv s w) (hl : GuestLimits s w) {SK : FnId → ℕ}
    (hT : TotalLeOn coreProgram fs fn_idx% «main_loop4» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop4» + fs fn_idx% «main_loop4»)) :
    MainGoalRawSB fs cert fp iv s w SK := by
  intro h0
  have hpos : 0 < (hRawS s w).length := Nat.pos_of_ne_zero h0
  have hb := regions_lt hl
  have hnl : (hRawS s w).length ≤ rY s w := sRaw_le hl.signatureClaimsHeld
  have hY : s.claims.sphincs.length ≤ rY s w := Nat.le_add_right _ _
  have h := rawS_completeAtB fs cert (rawSD fs fp hn (hRawS s w)[0]) (by simp only [B1.Digest.slotCells]; omega) (by omega) hT 0 hpos
  rw [rawSArgsAt, pow_zero, ← lastG_eq (by omega)] at h
  rw [hm_tabsW]
  exact h

/-- **`main_loop6` on an honest run**: every slot of the leanPCS table holds a statement's cells. -/
theorem mainGoalLeanPcsPinB (hl : GuestLimits s w) {SK : FnId → ℕ}
    (hT : TotalLeOn coreProgram fs fn_idx% «main_loop6» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop6» + fs fn_idx% «main_loop6»)) :
    MainGoalLeanPcsPinB fs cert fp iv s w SK := by
  intro h0
  have hb := regions_lt hl
  have h := leanPcsPin_completeAtB fs cert (P := rP s w) (tb := hPos iv s w fs fp 2) (by omega)
    (fun rd hL t ht => ⟨_, tableP_claim hL (List.getElem?_eq_getElem (by rw [List.length_append]; exact ht))⟩)
    (fun t ht k hk => tableP_region ht (hk.trans (by decide))) hT 0 (Nat.pos_of_ne_zero h0)
  rw [pow_zero] at h
  exact h

end
end LeanVM.Guest.B1.Main

/-!
# `main` on an honest run, within its words

`mainBH`: `main`'s words, its callees within `mBs`. `MainStaticGoalsB`: the static callees within
their bounds (`mainStaticGoalsB_of`), from the static bounds `MainStaticsMain`.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.B1 (LowDef DisjL Within Kid CompleteAtDTB KidsDTB Returns kidsBoundL)

@[expose] public section

/-- **`main`'s words**, its callees within `mBs`. -/
noncomputable def mainBH (fs : FnId → ℕ) (SB SK : FnId → ℕ) (d : MainData) (m : MainIn) (Lin : Layout)
    (b : MainBs) : ℕ :=
  mainB fs d (mKids m Lin) (mBs fs SB SK m b)

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ) (fp : ℕ) (iv : Digest256) (s : NodeStatement)
  (w : NodeWitness)

/-- **`main`'s static callees within their bounds.** -/
structure MainStaticGoalsB (SB SK : FnId → ℕ) : Prop where
  dupX : MainGoalDupXB fs cert fp iv s w SK
  dupS : MainGoalDupSB fs cert fp iv s w SK
  dupP : MainGoalDupPB fs cert fp iv s w SK
  rawX : MainGoalRawXB fs cert fp iv s w SK
  rawS : MainGoalRawSB fs cert fp iv s w SK
  leanPcsPin : MainGoalLeanPcsPinB fs cert fp iv s w SK
  st : MainGoalStB fs cert fp iv s w SB

variable {fs cert fp iv s w} {bytecode : List K}

/-- **The static bounds of `main`'s own static callees** (G7-cnt's certificates). -/
structure MainStaticsMain (fs : FnId → ℕ) (SB SK : FnId → ℕ) : Prop where
  dupX : TotalLeOn coreProgram fs fn_idx% «main_loop0» LoopPre
    (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop0» + fs fn_idx% «main_loop0»)
  dupS : TotalLeOn coreProgram fs fn_idx% «main_loop1» LoopPre
    (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop1» + fs fn_idx% «main_loop1»)
  dupP : TotalLeOn coreProgram fs fn_idx% «main_loop2» LoopPre
    (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop2» + fs fn_idx% «main_loop2»)
  rawX : TotalLeOn coreProgram fs fn_idx% «main_loop3» LoopPre
    (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop3» + fs fn_idx% «main_loop3»)
  rawS : TotalLeOn coreProgram fs fn_idx% «main_loop4» LoopPre
    (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop4» + fs fn_idx% «main_loop4»)
  leanPcsPin : TotalLeOn coreProgram fs fn_idx% «main_loop6» LoopPre
    (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «main_loop6» + fs fn_idx% «main_loop6»)
  st : TotalLe coreProgram fs fn_idx% «statement_digest» (fun _ => SB fn_idx% «statement_digest»)

/-- **`main`'s static callees on the honest run, within their bounds.** -/
theorem mainStaticGoalsB_of {SB SK : FnId → ℕ} (hbl : bytecode.length = 2 ^ 23)
    (hr : NodeRelation bytecode iv s w) (hl : GuestLimits s w) (hS : MainStaticsMain fs SB SK) :
    MainStaticGoalsB fs cert fp iv s w SB SK := by
  have hb : MainBounds (2 ^ 23) (hm fs fp iv s w) := hData_bounds hl fs fp
  exact ⟨mainGoalDupXB hS.dupX (by have := hb.xd; omega), mainGoalDupSB hS.dupS (by have := hb.sd; omega),
    mainGoalDupPB hS.dupP (by have := hb.pd; omega), mainGoalRawXB hr hl hS.rawX, mainGoalRawSB hr hl hS.rawS,
    mainGoalLeanPcsPinB hl hS.leanPcsPin, mainGoalStB hr hbl hS.st⟩

end
end LeanVM.Guest.B1.Main
