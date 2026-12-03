/-
  LeanVM.Guest.B1.Main.MainHonestBudgetB

  `main`'s words on a node's honest run (G7's budget), `Bmain`: an explicit function of the statement, the witness,
  the static bounds and `verify_sub`'s bound.
-/

module

public import LeanVM.Guest.B1.Main.MainHonestB
public import LeanVM.Guest.B1.Main.MainHonestBudget
public import LeanVM.Guest.B1.Main.MainGoalsHClTBP
public import LeanVM.Guest.B1.Main.MainGoalsDvT
public import LeanVM.Guest.B1.Main.MainCoverLemmas
public import LeanVM.Guest.B1.Da.DvBound
public import LeanVM.Guest.B1.Main.MainGoalsHAgTB
public import LeanVM.Guest.B1.Main.L5R
public import LeanVM.Guest.AcceptableChild
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Main.MainGoalsClT
public import LeanVM.Guest.B1.Digest.ClaimListAtTB

/-!
# `main`'s claim lists, within bounds

`MainGoalClXTB … SB SK`, `MainGoalClSTB`: the leanXMSS and leanSPHINCS lists' digests complete by
trees of shape `clHonest` (`CompleteAtDTB`), within `clB fs SB SK` of the declared lists' lengths.
`mainGoalClXTB`, `mainGoalClSTB`.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.B1.Digest
open LeanVM.Guest.B1 (CompleteAtDT CompleteAtDTB Returns)
open LeanVM.Guest.Hints (claimCells)
open LeanVM.Guest.Budget (NodeHonest)

@[expose] public section

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ) (fp : ℕ) (iv : Digest256) (s : NodeStatement)
  (w : NodeWitness)

/-- **The leanXMSS list's digest**, within `clB` of its declared length. -/
def MainGoalClXTB (SB SK : FnId → ℕ) : Prop :=
  CompleteAtDTB fs cert 23 fn_idx% «claim_list_digest» (hLmain fs fp iv s w)
    [(hm fs fp iv s w).a77, gen ^ (hm fs fp iv s w).nlx]
    (Returns (digestCells (hm fs fp iv s w).xd)) (clHonest (hm fs fp iv s w).nlx)
    (clB fs SB SK (hm fs fp iv s w).nlx)

/-- **The leanSPHINCS list's digest**, within `clB` of its declared length. -/
def MainGoalClSTB (SB SK : FnId → ℕ) : Prop :=
  CompleteAtDTB fs cert 23 fn_idx% «claim_list_digest» (hLmain fs fp iv s w)
    [(hm fs fp iv s w).a80, gen ^ (hm fs fp iv s w).nls]
    (Returns (digestCells (hm fs fp iv s w).sd)) (clHonest (hm fs fp iv s w).nls)
    (clB fs SB SK (hm fs fp iv s w).nls)

/-- **`claim_list_digest` on the leanXMSS table's declared claims, by a tree of honest shape, within
`clB`.** -/
theorem mainGoalClXTB (hL : GuestLimits s w) {SB SK : FnId → ℕ}
    (hLS : TotalLe coreProgram fs fn_idx% «list_split» (fun _ => SB fn_idx% «list_split»))
    (hL15 : TotalLeOn coreProgram fs fn_idx% «claim_list_chain_loop0» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «claim_list_chain_loop0» + fs
          fn_idx% «claim_list_chain_loop0»))
    (hL16 : TotalLeOn coreProgram fs fn_idx% «claim_list_chain_loop1» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «claim_list_chain_loop1» + fs
          fn_idx% «claim_list_chain_loop1»))
    (hCL : TotalLe coreProgram fs fn_idx% «claim_list_tail» (fun _ => SB fn_idx% «claim_list_tail»)) :
    MainGoalClXTB fs cert fp iv s w SB SK := by
  have hn : s.claims.xmss.length < 2 ^ 23 := by
    have := hL.planSlotsBelow2Pow23
    simp only [Coverage.planSlots] at this
    omega
  have e : (hOwn iv s w).getD 0 [] =
      s.claims.xmss.flatMap (fun c => claimCells c.1.root c.1.parameter c.2) ++
        (xPlan s w).duplicates.flatMap (fun c => claimCells c.1.root c.1.parameter c.2) := by
    rw [← List.flatMap_append]; rfl
  have hl := mf_length_flatMap (fun c : LeanXmssClaim => claimCells c.1.root c.1.parameter c.2)
    (fun c => mf_claimCells_length c.1.root c.1.parameter c.2) s.claims.xmss
  have key := claim_list_digest_completeAtTB fs cert (Lin := hLmain fs fp iv s w)
    (eP := mfB fs fp iv s w 0) hn hl
    (fun rd h => by
      have h1 := mf_reads fs fp iv s w h (i := 0) (by omega)
      rw [e] at h1
      exact (readsAt_append'.mp h1).1)
    hLS hL15 hL16 hCL
  have ha : (hm fs fp iv s w).a77 = gen ^ mfB fs fp iv s w 0 := rfl
  have hn' : (hm fs fp iv s w).nlx = s.claims.xmss.length := rfl
  have hd : (hm fs fp iv s w).xd = claimListDigest HashSig.PublicKey.toBytes s.claims.xmss := rfl
  unfold MainGoalClXTB clHonest
  rw [ha, hn', hd, mf_xmss_digest]
  exact key.lowMono (by norm_num)

/-- **`claim_list_digest` on the leanSPHINCS table's declared claims, by a tree of honest shape,
within `clB`.** -/
theorem mainGoalClSTB (hL : GuestLimits s w) {SB SK : FnId → ℕ}
    (hLS : TotalLe coreProgram fs fn_idx% «list_split» (fun _ => SB fn_idx% «list_split»))
    (hL15 : TotalLeOn coreProgram fs fn_idx% «claim_list_chain_loop0» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «claim_list_chain_loop0» + fs
          fn_idx% «claim_list_chain_loop0»))
    (hL16 : TotalLeOn coreProgram fs fn_idx% «claim_list_chain_loop1» LoopPre
      (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «claim_list_chain_loop1» + fs
          fn_idx% «claim_list_chain_loop1»))
    (hCL : TotalLe coreProgram fs fn_idx% «claim_list_tail» (fun _ => SB fn_idx% «claim_list_tail»)) :
    MainGoalClSTB fs cert fp iv s w SB SK := by
  have hn : s.claims.sphincs.length < 2 ^ 23 := by
    have := hL.planSlotsBelow2Pow23
    simp only [Coverage.planSlots] at this
    omega
  have e : (hOwn iv s w).getD 1 [] =
      s.claims.sphincs.flatMap (fun c => claimCells c.1.publicSeed c.1.root c.2) ++
        (sPlan s w).duplicates.flatMap (fun c => claimCells c.1.publicSeed c.1.root c.2) := by
    rw [← List.flatMap_append]; rfl
  have hl := mf_length_flatMap (fun c : LeanSphincsClaim => claimCells c.1.publicSeed c.1.root c.2)
    (fun c => mf_claimCells_length c.1.publicSeed c.1.root c.2) s.claims.sphincs
  have key := claim_list_digest_completeAtTB fs cert (Lin := hLmain fs fp iv s w)
    (eP := mfB fs fp iv s w 1) hn hl
    (fun rd h => by
      have h1 := mf_reads fs fp iv s w h (i := 1) (by omega)
      rw [e] at h1
      exact (readsAt_append'.mp h1).1)
    hLS hL15 hL16 hCL
  have ha : (hm fs fp iv s w).a80 = gen ^ mfB fs fp iv s w 1 := rfl
  have hn' : (hm fs fp iv s w).nls = s.claims.sphincs.length := rfl
  have hd : (hm fs fp iv s w).sd = claimListDigest Sphincs.PublicKey.toBytes s.claims.sphincs := rfl
  unfold MainGoalClSTB clHonest
  rw [ha, hn', hd, mf_sphincs_digest]
  exact key.lowMono (by norm_num)

end
end LeanVM.Guest.B1.Main

/-!
# `main` on an honest run, within its words

`MainStatics fs SB SK`: the static bounds every statically bounded callee in `main`'s tree takes
(G7-cnt's certificates): `SB g` bounds every valid tree of a static callee `g`
(`TotalLe`), a static loop helper `g`'s run `iterK fs SK g` words per iteration and its phantom
frame `fs g` once (`TotalLeOn … LoopPre`).
`hDvB`: `da_verify`'s bound at the directly held DA claim's witness. `mainBsH`: the non-static callees' bounds
(`clB`, `hDvB`, `aggB`, `l5B` with `ccBM`), `Bmain`: `main`'s, `mainBH` at those.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Node
open LeanVM.Guest.B1 (LowDef DisjL Within CompleteAtDTB Returns)

@[expose] public section

/-- **The static bounds of `main`'s tree** (G7-cnt's certificates at `fs`). -/
structure MainStatics (fs : FnId → ℕ) (SB SK : FnId → ℕ) : Prop where
  main : MainStaticsMain fs SB SK
  dv : Da.DvStaticB fs SB SK
  ls : TotalLe coreProgram fs fn_idx% «list_split» (fun _ => SB fn_idx% «list_split»)
  l15 : TotalLeOn coreProgram fs fn_idx% «claim_list_chain_loop0» LoopPre
    (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «claim_list_chain_loop0» + fs
        fn_idx% «claim_list_chain_loop0»)
  l16 : TotalLeOn coreProgram fs fn_idx% «claim_list_chain_loop1» LoopPre
    (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «claim_list_chain_loop1» + fs
        fn_idx% «claim_list_chain_loop1»)
  cl : TotalLe coreProgram fs fn_idx% «claim_list_tail» (fun _ => SB fn_idx% «claim_list_tail»)
  l25 : TotalLeOn coreProgram fs fn_idx% «aggregate_claims_loop0» LoopPre
    (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «aggregate_claims_loop0» + fs
        fn_idx% «aggregate_claims_loop0»)
  l26 : TotalLeOn coreProgram fs fn_idx% «aggregate_claims_loop1» LoopPre
    (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «aggregate_claims_loop1» + fs
        fn_idx% «aggregate_claims_loop1»)
  l27 : TotalLeOn coreProgram fs fn_idx% «aggregate_claims_loop2» LoopPre
    (fun a => logG (a.getD 1 0) * iterK fs SK fn_idx% «aggregate_claims_loop2» + fs
        fn_idx% «aggregate_claims_loop2»)
  bs : TotalLe coreProgram fs fn_idx% «batch_sumcheck__L23» (fun _ => SB fn_idx% «batch_sumcheck__L23»)

/-- **`da_verify`'s words bound on the checked DA claim's witness.** -/
def hDvB (fs : FnId → ℕ) (SB SK : FnId → ℕ) (w : NodeWitness) : ℕ :=
  (w.daMatrix.map fun p => Da.dvB fs SB SK p.2.rows.length (Da.wLog p.2)).getD 0

/-- **The bounds of `main`'s non-static callees** on the honest run: its claim lists' digests
(`clB`), `da_verify` (`hDvB`), `aggregate_claims` (`aggB`), the children's loop (`l5B`, each
child's claim lists' digests within `ccBM`, child `c`'s `verify_sub` within `Bv c`). -/
def mainBsH (fs : FnId → ℕ) (SB SK : FnId → ℕ) (Bv : ℕ → ℕ) (s : NodeStatement) (w : NodeWitness) :
    MainBs :=
  ⟨B1.Digest.clB fs SB SK s.claims.xmss.length, B1.Digest.clB fs SB SK s.claims.sphincs.length,
    hDvB fs SB SK w, aggB fs SB SK w.children.length,
    l5B fs SB (fun c => B1.Digest.ccBM fs SB (hMonoX s w c) (hKid s w c).ex)
      (fun c => B1.Digest.ccBM fs SB (hMonoS s w c) (hKid s w c).es) Bv w⟩

/-- **`main`'s words on the honest run** at `fp`: its frame and buffers, `exponent_tables`', every
other callee's bound (`mBs`, `kidsBoundL` over `mKids`). -/
def Bmain (fs : FnId → ℕ) (SB SK : FnId → ℕ) (Bv : ℕ → ℕ) (fp : ℕ) (iv : Digest256) (s : NodeStatement)
    (w : NodeWitness) : ℕ :=
  mainBH fs SB SK (hData iv s w) (hm fs fp iv s w) (hLmain fs fp iv s w) (mainBsH fs SB SK Bv s w)

end
end LeanVM.Guest.B1.Main
