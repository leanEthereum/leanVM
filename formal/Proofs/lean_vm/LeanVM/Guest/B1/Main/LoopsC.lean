/-
  LeanVM.Guest.B1.Main.LoopsC

  `main`'s loops under a call relation that unfolds: the iterations' facts with the witness
  carrying calls (the signature checks, the child proof's check) in that relation.
-/

module

public import LeanVM.Guest.B1.Main.Loops2
public import LeanVM.Guest.B1.Main.Loop4
public import LeanVM.Guest.B1.Main.Loop5
public import LeanVM.Guest.B1.Main.LoopPcs
public import LeanVM.Guest.B1.Main.Unfolds
public import LeanVM.Guest.B1.Main.Frames
public import LeanVM.Guest.B1.Sig.XmssSig
public import LeanVM.Guest.B1.Sig.SphincsSig
public import LeanVM.Guest.B1.Sig.SpLayerRef
public import LeanVM.Guest.B1.Main.Decoders
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.B1.Digest.Loops
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop3
import LeanVM.Guest.Data.ValNames.main_loop4
import LeanVM.Guest.Data.ValNames.main_loop5
import LeanVM.Guest.Data.ValNames.main_loop6
import LeanVM.Guest.Data.ValNames.main_loop7
import LeanVM.Guest.B1.Common.Find
public import LeanVM.Guest.B1.Main.Interface
public import LeanVM.Guest.B1.Da.Interface
public import LeanVM.Guest.Batch.Def
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Guest.Value.Bits

/-!
# `main`'s loops, under a call relation

G6's knowledge statement names the witnesses as functions of the execution's frames, so `main`'s
soundness is stated for any call relation `C` that **unfolds** (`Unfolds`: a call holds only when
the callee's body does at some valuation, its calls in `C`; `Check.RL` by `relL_iff`,
`coreProgram.Rel` by `rel_iff`) and lies below `coreProgram.Rel` (the deterministic callees'
statements then apply). The loops under `C` are `Main.Unfolds`'; `RawXStepC`, `RawSStepC`,
`RawPStepC`, `KidStepC` keep the signature checks, the raw leanPCS statement's check and the child
proof's check in `C`, the other calls in `coreProgram.Rel`. A child's facts come from two loops: `main_loop6` builds its statement and stores
its digest (`KidDigC`), `main_loop7` checks its proof against the digest it reads back (`KidSubC`);
the memory holds one value a cell, so they are one child's (`KidDigC.step`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Node

@[expose] public section

/-! ## The callees' contracts -/

theorem find_loop2 : coreProgram.find? fn_idx% «main_loop3» = some fn% «main_loop3» :=
  find% «main_loop3»

theorem find_loop3 : coreProgram.find? fn_idx% «main_loop4» = some fn% «main_loop4» :=
  find% «main_loop4»

/-- **`main_loop3`'s run gives `Loop2Out`**, from the check's statement (`seg` its statements,
`l2Seg`): its body is the prelude, the check, the epilogue; the prelude's atoms hold first, the check
hands the epilogue on, with its claim `clOf σ` and its signature `sigOf σ`. -/
theorem loop2Out_of_body {C : CallRel} {rd : Reader} {clOf : Val → LeanXmssClaim}
    {sigOf : Val → LeanXmss.Signature}
    (hx : Sig.verify_lean_xmss_sound_Spec l2Seg (.n (val% «main_loop3» "s3#3")) clOf sigOf)
    {σ : Val} {args : List E} (hp : (fn% «main_loop3»).params.map σ = args)
    (hb : Stmt.HoldsList C rd σ (fn% «main_loop3»).body False (fun rs => rs = [])) :
    Loop2Out C rd args (clOf σ) (sigOf σ) := by
  have hpre : Stmt.noRetList l2Pre = true := by
    unfold l2Pre; decide +kernel
  rw [loop2_split, holdsList_append, holdsList_noRet _ hpre] at hb
  obtain ⟨h1, h2, h3⟩ := hx C rd σ l2Post False _ hb.2
  refine ⟨σ, hp, ?_, h2, h3⟩
  rw [l2Fn, holdsList_append, holdsList_noRet _ hpre]
  exact ⟨hb.1, h1⟩

-- `l3Post` drops 539 statements, over the default depth 512.
set_option maxRecDepth 2000 in
/-- **`main_loop4`'s run gives `Loop3Out`**, from the check's statement (`l3Seg`), with
`sp_layer`'s calls in its relation: the check hands the epilogue on, with the claim of the five
words at its signer read back (`ofCells`) and its signature `sigOf σ ρl` at layer valuations `ρl`
the check's statements give (`Layers`). -/
theorem loop3Out_of_body {C : CallRel} {rd : Reader}
    {Layers : Reader → Val → (ℕ → Sig.LName → E) → Prop}
    {sigOf : Val → (ℕ → Sig.LName → E) → Sphincs.Signature}
    (hs : Sig.verify_lean_sphincs_sound_Spec l3Seg (.n (val% «main_loop4» "s3#3")) (.n 6) fn_idx% «sp_layer»
      Sig.spLayerR Layers sigOf)
    (hlay : ∀ args rets, C fn_idx% «sp_layer» args rets → Sig.spLayerR rd args rets)
    {σ : Val} {args : List E} (hp : (fn% «main_loop4»).params.map σ = args)
    (hb : Stmt.HoldsList C rd σ (fn% «main_loop4»).body False (fun rs => rs = []))
    {ρl : ℕ → Sig.LName → E}
    (hL : ∀ rest next kret, Stmt.HoldsList C rd σ (l3Seg ++ rest) next kret → Layers rd σ ρl) :
    Loop3Out C rd args (LeanSphincsClaim.ofCells (readCells rd (σ (.n (val% «main_loop4» "s3#3"))) 5))
      (sigOf σ ρl) := by
  obtain ⟨h0, hs'⟩ := l3_holds_split hb
  obtain ⟨h1, pk, m, hc, hv⟩ := hs C rd hlay σ l3Post False _ hs'
  have e := ofCells_readCells_sphincs (c := (pk, m)) hc
  refine ⟨σ, hp, l3Fn_holds h0 h1, ?_⟩
  rw [e]
  exact ⟨hc, fun hi hb => hv hi hb ρl (hL _ _ _ hs')⟩

/-- **The callees' contracts with witness functions**, on the calls of `C`. -/
structure CalleesWC (bytecode : List K) (C : CallRel) (rd : Reader) (bb0 : E)
    (wX : List E → LeanXmssClaim × LeanXmss.Signature)
    (wS : List E → LeanSphincsClaim × Sphincs.Signature)
    (wP : List E → List E → List (Bytes × Proof))
    (wD : List E → List E → LeanVM.Da.MatrixWitness)
    (wV : List E → Proof) (wA : List E → BatchingHints) : Prop where
  /-- A raw leanXMSS iteration (`main_loop3`, the leanXMSS check inline): its body around the
  check, and the cells and the signature `wX args` of the check (`Loop2Out`). -/
  xmss : ∀ args, C fn_idx% «main_loop3» args [] →
    Loop2Out C rd args (wX args).1 (wX args).2
  /-- A raw leanSPHINCS iteration (`main_loop4`, the leanSPHINCS check inline), likewise
  (`Loop3Out`). -/
  sphincs : ∀ args, C fn_idx% «main_loop4» args [] → Loop3Out C rd args (wS args).1 (wS args).2
  /-- A raw leanPCS statement's check with the window table `bb0`, the tables at it
  (`Pcs.PcsPre`): it returns `Pcs.pcsRets` of the claims and openings `wP [slot, bb0] rets`, the
  three cells at `slot` hold their statement and every opening is accepted
  (`Pcs.PcsStatementOut`). -/
  pcs : ∀ slot rets, C fn_idx% «verify_lean_pcs_statement» [slot, bb0] rets →
    Pcs.PcsPre rd [slot, bb0] →
    rets = Pcs.pcsRets (wP [slot, bb0] rets) ∧ Pcs.PcsStatementOut rd slot (wP [slot, bb0] rets)
  /-- The DA check with the count table `bb0` (`main`'s byte table): the matrix `wD [bb0] rets`
  opens the returned claim, the root's cells and the challenge. -/
  da : ∀ rets, C fn_idx% «da_verify» [bb0] rets → Da.CountWords rd bb0 →
    ∃ (root : Digest256) (z : E), (wD [bb0] rets).Opens root z ∧ rets = digestCells root ++ [z]
  /-- A child proof's check with the exponent table: the proof `wV args`. -/
  sub : ∀ pi0 pi1 s0 s1 gsq out,
    C fn_idx% «verify_sub» [pi0, pi1, s0, s1, gsq, out] [] →
    ExpTables rd gsq ∧ ExpWinTab rd gsq ∧ ExpSplitTab rd gsq →
    VerifySubOut bytecode rd [pi0, pi1, s0, s1, gsq, out] (wV [pi0, pi1, s0, s1, gsq, out])
  /-- The batching, for `n_children_g = g^m`, `1 ≤ m ≤ 32`, with the hints `wA args`. -/
  agg : ∀ ncg cpi cfresh ccarried dst, C fn_idx% «aggregate_claims»
    [ncg, cpi, cfresh, ccarried, dst] [] → ∀ m, 1 ≤ m → m ≤ 32 → ncg = gen ^ m →
      ∃ out : BytecodeClaim, out.bytecodePoint.length = bytecodeVars ∧ ReadsAt rd dst out.toWords ∧
        ∀ cs : List ChildClaims, cs.length = m →
          (∀ c (hc : c < cs.length), ChildWordsAt rd cpi cfresh ccarried c cs[c]) →
          Batch.batchCore cs (wA [ncg, cpi, cfresh, ccarried, dst]) = some out

/-! ## The iterations -/

/-- **A raw leanXMSS signature** at the counter `x` of `main_loop3` on `x :: ps`: a slot `s` below
the region's bound holding the mark `x`, and the check wrote the claim `cl` at slot `s` (`claimCells`
cells a slot), `sig` verifying it. -/
def RawXStepC (rd : Reader) (lxs cover lxt : E) (x : E) (cl : LeanXmssClaim)
    (sig : LeanXmss.Signature) : Prop :=
  ∃ s, BelowLog lxs s ∧ LoadHolds rd cover s x ∧ Sig.XmssOut rd (lxt * gen ^ (claimCells * s)) cl sig

theorem l2Fn_params : l2Fn.params = (List.range 5).map V.n := by
  have hs := l3_ok
  simp only [l3Ok, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨hsh, hlen⟩, -⟩, -⟩, -⟩, -⟩ := hs
  simp only [loopShapeF, Bool.and_eq_true, decide_eq_true_eq] at hsh
  rw [hsh.1.2, hlen]

/-- **A run of `main_loop3` read as its meaning gives the raw leanXMSS signature's facts.** -/
theorem rawX_of_out {rd : Reader} {C : CallRel} (hm : MemOk rd) {x : E} {ps : List E}
    {cl : LeanXmssClaim} {sig : LeanXmss.Signature}
    (hout : Loop2Out C rd (x :: ps) cl sig) :
    ∀ N lxs cover lxt, ps = [N, lxs, cover, lxt] → RawXStepC rd lxs cover lxt x cl sig := by
  have hok := l3_ok
  simp only [l3Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hshape, -⟩, hrc⟩, hm11⟩, hl⟩, hm14⟩ := hok
  obtain ⟨σ, hp, hb, hout⟩ := hout
  obtain ⟨hx, hps, hall, -⟩ := loop_of_body (fn := l2Fn) hshape hp hb
  intro N lxs cover lxt hN
  have hat := atoms_of_flat hall
  have hps' := hps
  rw [l2Fn_params, hN] at hps'
  simp only [List.range_succ_eq_map, List.map_cons, List.map_map, List.tail_cons,
    List.cons.injEq] at hps'
  obtain ⟨-, hlxs, hcover, hlxt, -⟩ := hps'
  obtain ⟨s, hs, hbl⟩ := rcBound_sound hm hrc hat
  refine ⟨s, by rwa [← hlxs], ?_, ?_⟩
  · have := load_sound hl hat
    rw [isMul_sound hm11 hat, hs, hcover, hx] at this
    simpa using (loadHolds_mul_gen_pow rd _ s 0 _).mp this
  · have h65 : σ (.n (val% «main_loop3» "s3#3")) = lxt * gen ^ (claimCells * s) := by
      rw [monoIs_sound hm14 hat, hs, hlxt, ← pow_mul, mul_comm s claimCells]
    rw [← h65]
    exact hout

/-- `main_loop3`'s iteration at `x`: its run and, while `x·g ≠ N`, the run at `x·g`. -/
theorem l3_stepC {rd : Reader} {C : CallRel}
    (hX : ∀ args, C fn_idx% «main_loop3» args [] → ∃ cl sig, Loop2Out C rd args cl sig) {x : E}
    {ps : List E} (h : C fn_idx% «main_loop3» (x :: ps) []) :
    C fn_idx% «main_loop3» (x :: ps) [] ∧
      (x * gen + ps.headD 0 ≠ 0 → C fn_idx% «main_loop3» (x * gen :: ps) []) := by
  have hok := l3_ok
  simp only [l3Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨cl, sig, σ, hp, hb, -⟩ := hX _ h
  exact ⟨h, (loop_of_body (fn := l2Fn) hok.1.1.1.1.1 hp hb).2.2.2⟩

/-- **A raw leanSPHINCS signature** at the counter `x`: a slot `s` below the region's bound
holding the mark `n_raw_x · x` (at `cover · lx_slots · g^s`), and the check wrote the claim `cl` at
slot `s`, `sig` verifying it. -/
def RawSStepC (rd : Reader) (lss cover lxs nrx lst bb x : E) (cl : LeanSphincsClaim)
    (sig : Sphincs.Signature) : Prop :=
  ∃ s, BelowLog lss s ∧ LoadHolds rd (cover * (lxs * gen ^ s)) 0 (nrx * x) ∧
    Sig.SphincsOut rd (lst * gen ^ (claimCells * s)) bb cl.1 cl.2 sig

theorem l3Fn_params : l3Fn.params = (List.range 7).map V.n := by
  have hs := l4_ok
  simp only [l4Ok, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨hsh, hlen⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hs
  simp only [loopShapeF, Bool.and_eq_true, decide_eq_true_eq] at hsh
  rw [hsh.1.2, hlen]

/-- **A run of `main_loop4` read as its meaning gives the raw leanSPHINCS signature's facts**, its
region `sp_cover = cover · lx_slots`. -/
theorem rawS_of_out {rd : Reader} {C : CallRel} (hm : MemOk rd) {x : E} {cl : LeanSphincsClaim}
    {sig : Sphincs.Signature} {N lss cover lxs nrx lst bb : E}
    (hout : Loop3Out C rd (x :: [N, lss, cover * lxs, nrx, lst, bb]) cl sig) :
    RawSStepC rd lss cover lxs nrx lst bb x cl sig := by
  have hok := l4_ok
  simp only [l4Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hshape, -⟩, hrc⟩, hm13⟩, hm14⟩, hl⟩, hm17⟩ := hok
  obtain ⟨σ, hp, hb, hout⟩ := hout
  obtain ⟨hx, hps, hall, -⟩ := loop_of_body (fn := l3Fn) hshape hp hb
  have hat := atoms_of_flat hall
  have hps' := hps
  rw [l3Fn_params] at hps'
  simp only [List.range_succ_eq_map, List.map_cons, List.map_map, List.tail_cons,
    List.cons.injEq] at hps'
  obtain ⟨-, hlss, hspc, hnrx, hlst, hbb, -⟩ := hps'
  obtain ⟨s, hs, hbl⟩ := rcBound_sound hm hrc hat
  refine ⟨s, by rwa [← hlss], ?_, ?_⟩
  · have := load_sound hl hat
    rw [isMul_sound hm14 hat, isMul_sound hm13 hat, hs, hspc, hnrx, hx, mul_assoc] at this
    exact this
  · have h65 : σ (.n (val% «main_loop4» "s3#3")) = lst * gen ^ (claimCells * s) := by
      rw [monoIs_sound hm17 hat, hs, hlst, ← pow_mul, mul_comm s claimCells]
    rw [← h65, ← hbb]
    exact hout

/-- `main_loop4`'s iteration at `x`: its run and, while `x·g ≠ N`, the run at `x·g`. -/
theorem l4_stepC {rd : Reader} {C : CallRel}
    (hS : ∀ args, C fn_idx% «main_loop4» args [] → ∃ cl sig, Loop3Out C rd args cl sig) {x : E}
    {N lss spc nrx lst bb : E} (h : C fn_idx% «main_loop4» (x :: [N, lss, spc, nrx, lst, bb]) []) :
    C fn_idx% «main_loop4» (x :: [N, lss, spc, nrx, lst, bb]) [] ∧
      (x * gen + N ≠ 0 → C fn_idx% «main_loop4» (x * gen :: [N, lss, spc, nrx, lst, bb]) []) := by
  have hok := l4_ok
  simp only [l4Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨cl, sig, σ, hp, hb, -⟩ := hS _ h
  exact ⟨h, (loop_of_body (fn := l3Fn) hok.1.1.1.1.1.1 hp hb).2.2.2⟩

/-- **A raw leanPCS statement** at the counter `x` of `main_loop5`: a slot `s` below the region's
bound holding the mark `n_raw_x · n_raw_s · x` (at `pc_cover · g^s`), its check's call (in `C`) at
slot `s` of the table (`pcsCells` cells a slot) returning `nc`, and the chain's cells at
`pcs_opened · x`: `base`, then `base · nc`. -/
def RawPStepC (C : CallRel) (rd : Reader) (pcs pcc nrx nrs pct tabs opened x : E) : Prop :=
  ∃ (s : ℕ) (nc base : E), BelowLog pcs s ∧ LoadHolds rd (pcc * gen ^ s) 0 (nrx * nrs * x) ∧
    C fn_idx% «verify_lean_pcs_statement» [pct * gen ^ (pcsCells * s), tabs] [nc] ∧
    LoadHolds rd (opened * x) 0 base ∧ LoadHolds rd (opened * x) 1 (base * nc)

/-- `main_loop5`'s iteration at `x`: the raw leanPCS statement's facts and, while `x·g ≠ N`, the
run at `x·g`. -/
theorem lp_stepC {rd : Reader} {C : CallRel} (hC : Unfolds rd C) (hm : MemOk rd) {x : E}
    {ps : List E} (h : C fn_idx% «main_loop5» (x :: ps) []) :
    (∀ N pcs pcc nrx nrs pct tabs opened, ps = [N, pcs, pcc, nrx, nrs, pct, tabs, opened] →
      RawPStepC C rd pcs pcc nrx nrs pct tabs opened x) ∧
      (x * gen + ps.headD 0 ≠ 0 → C fn_idx% «main_loop5» (x * gen :: ps) []) := by
  have hok := lp_ok
  simp only [lpOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hok
  obtain ⟨hshape, hlen, hrc, hmk0, hmk, hmc, hlc, hsl, hcall, hmo, hlo, hmn, hmo1, hln⟩ := hok
  obtain ⟨σ, hx, hps, hall, hnext⟩ := loop_stepC hC lp_idx hshape h
  refine ⟨fun N pcs pcc nrx nrs pct tabs opened hN => ?_, hnext⟩
  have hat := atoms_of_flat hall
  have hpar : (coreProgram.getD idx% «main_loop5» default).params = (List.range 9).map V.n := by
    have hs := hshape
    simp only [loopShapeF, Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [hs.1.2, hlen]
  rw [hpar, hN] at hps
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, List.tail_cons, List.cons.injEq, and_true] at hps
  obtain ⟨-, hpcs, hpcc, hnrx, hnrs, hpct, htabs, hopened⟩ := hps
  obtain ⟨s, hs, hbl⟩ := rcBound_sound hm hrc hat
  refine ⟨s, σ (.n (val% «main_loop5» "n_claims")), σ (.n (val% «main_loop5» "s4#1")), by rwa [← hpcs],
    ?_, ?_, ?_, ?_⟩
  · have := load_sound hlc hat
    rwa [isMul_sound hmc hat, isMul_sound hmk hat, isMul_sound hmk0 hat, hs, hpcc, hnrx, hnrs, hx]
      at this
  · have := call_of_flat hall hcall
    simpa [monoIs_sound hsl hat, hs, hpct, htabs, ← pow_mul, mul_comm s pcsCells] using this
  · have := load_sound hlo hat
    rwa [isMul_sound hmo hat, hopened, hx] at this
  · have := load_sound hln hat
    rwa [isMul_sound hmo1 hat, isMul_sound hmn hat, hopened, hx] at this

/-- **Child `x`'s statement** (`main_loop6`'s iteration): its base `written[x]`, its counts `g^ex`,
`g^es`, `g^ep`, its three rebuilt lists' digests (the leanXMSS list in the region `cover` below
`lxs`, the leanSPHINCS list in the region `spc` below `lss`, the leanPCS list in the region `pcc`
below `pcs`), its DA digest's cells at `da_digests · x^2`, its statement's digest `(p0, p1)` at
`child_pi · x^2`, and `written[x · g] = base · g^(ex + es + ep)`. -/
def KidDigC (rd : Reader) (written lxt cover lxs lst spc lss pct pcc pcs carried dadig s0 s1 cpi x
    p0 p1 : E) : Prop :=
  ∃ (base cx0 cx1 cs0 cs1 cp0 cp1 d0 d1 : E) (ex es ep : ℕ),
    LoadHolds rd (written * x) 0 base ∧ ex < 2 ^ 32 ∧ es < 2 ^ 32 ∧ ep < 2 ^ 32 ∧
    coreProgram.Rel rd listFns5.childDigest [lxt, cover, base, lxs, gen ^ ex] [cx0, cx1] ∧
    coreProgram.Rel rd listFns5.childDigest [lst, spc, base * gen ^ ex, lss, gen ^ es] [cs0, cs1] ∧
    coreProgram.Rel rd listFns3.childDigest [pct, pcc, base * gen ^ ex * gen ^ es, pcs, gen ^ ep]
      [cp0, cp1] ∧
    LoadHolds rd (dadig * x ^ 2) 0 d0 ∧ LoadHolds rd (dadig * x ^ 2) 1 d1 ∧
    coreProgram.Rel rd fn_idx% «statement_digest»
      [s0, s1, cx0, cx1, cs0, cs1, cp0, cp1, d0, d1, carried * x ^ 24] [p0, p1] ∧
    LoadHolds rd (cpi * x ^ 2) 0 p0 ∧ LoadHolds rd (cpi * x ^ 2) 1 p1 ∧
    LoadHolds rd (written * x) 1 (base * (gen ^ ex * gen ^ es * gen ^ ep))

/-- **Child `x`'s proof** (`main_loop7`'s iteration): its check (in `C`) against the digest
`(p0, p1)` at `child_pi · x^2`, its fresh claim at `child_fresh · x^24`. -/
def KidSubC (C : CallRel) (rd : Reader) (s0 s1 cpi gsq cfresh x p0 p1 : E) : Prop :=
  LoadHolds rd (cpi * x ^ 2) 0 p0 ∧ LoadHolds rd (cpi * x ^ 2) 1 p1 ∧
    C fn_idx% «verify_sub» [p0, p1, s0, s1, gsq, cfresh * x ^ 24] []

/-- **Child `x`'s facts**: its statement (`KidDigC`) and its proof's check (in `C`) against that
statement's digest. -/
def KidStepC (C : CallRel) (rd : Reader) (written lxt cover lxs lst spc lss pct pcc pcs carried
    dadig s0 s1 cpi gsq cfresh x : E) : Prop :=
  ∃ p0 p1 : E, KidDigC rd written lxt cover lxs lst spc lss pct pcc pcs carried dadig s0 s1 cpi x
      p0 p1 ∧
    C fn_idx% «verify_sub» [p0, p1, s0, s1, gsq, cfresh * x ^ 24] []

/-- A child's statement's digest is at `child_pi · x^2`. -/
theorem KidDigC.pi {rd : Reader} {written lxt cover lxs lst spc lss pct pcc pcs carried dadig s0
    s1 cpi x p0 p1 : E}
    (hd : KidDigC rd written lxt cover lxs lst spc lss pct pcc pcs carried dadig s0 s1 cpi x p0
      p1) :
    LoadHolds rd (cpi * x ^ 2) 0 p0 ∧ LoadHolds rd (cpi * x ^ 2) 1 p1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, h0, h1, -⟩ := hd
  exact ⟨h0, h1⟩

/-- **A child's statement and its proof's check, each from its own loop, are the child's
facts**: the check read the digest the statement's loop stored. -/
theorem KidDigC.step {C : CallRel} {rd : Reader} {written lxt cover lxs lst spc lss pct pcc pcs
    carried dadig s0 s1 cpi gsq cfresh x p0 p1 q0 q1 : E}
    (hd : KidDigC rd written lxt cover lxs lst spc lss pct pcc pcs carried dadig s0 s1 cpi x p0
      p1)
    (hs : KidSubC C rd s0 s1 cpi gsq cfresh x q0 q1) :
    KidStepC C rd written lxt cover lxs lst spc lss pct pcc pcs carried dadig s0 s1 cpi gsq cfresh
      x := by
  obtain ⟨l0, l1, hsub⟩ := hs
  rw [loadHolds_unique l0 hd.pi.1, loadHolds_unique l1 hd.pi.2] at hsub
  exact ⟨p0, p1, hd, hsub⟩

theorem l5_stepC {rd : Reader} {C : CallRel} (hC : Unfolds rd C)
    (hle : CallRel.Le C (coreProgram.Rel rd)) (hm : MemOk rd) {x : E} {ps : List E}
    (h : C fn_idx% «main_loop6» (x :: ps) []) :
    (∀ N written lxt cover lxs lst spc lss pct pcc pcs carried dadig s0 s1 cpi,
      ps = [N, written, lxt, cover, lxs, lst, spc, lss, pct, pcc, pcs, carried, dadig, s0, s1, cpi] →
      ∃ p0 p1, KidDigC rd written lxt cover lxs lst spc lss pct pcc pcs carried dadig s0 s1 cpi x
        p0 p1) ∧
      (x * gen + ps.headD 0 ≠ 0 → C fn_idx% «main_loop6» (x * gen :: ps) []) := by
  have hf := l5_idx
  have hok := l5_ok
  simp only [l5Ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hok
  obtain ⟨hshape, hlen, hmb, hlb, hg0, hg1, hg2, hmn0, hmn, hcx, hms, hcs, hmp0, hmp, hcp, hmcar,
    hmda, hld0, hld1, hsd, hmpi0, hlpi0, hmpi1, hlpi1, hmw, hmw1, hlw⟩ := hok
  obtain ⟨σ, hx, hps, hall, hnext⟩ := loop_stepC hC hf hshape h
  refine ⟨fun N written lxt cover lxs lst spc lss pct pcc pcs carried dadig s0 s1 cpi hN => ?_,
    hnext⟩
  have hat := atoms_of_flat hall
  have hpar : (coreProgram.getD idx% «main_loop6» default).params = (List.range 17).map V.n := by
    have hs := hshape
    simp only [loopShapeF, Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [hs.1.2, hlen]
  rw [hpar, hN] at hps
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, List.tail_cons, List.cons.injEq, and_true] at hps
  obtain ⟨-, hwr, hlxt, hcov, hlxs, hlst, hspc, hlss, hpct, hpcc, hpcs, hcar, hdad, hs0, hs1,
    hcpi⟩ := hps
  obtain ⟨ex, hex, hnx⟩ := load_gpow hm (touch_sound hg0 hat)
  obtain ⟨es, hes, hns⟩ := load_gpow hm (touch_sound hg1 hat)
  obtain ⟨ep, hep, hnp⟩ := load_gpow hm (touch_sound hg2 hat)
  have hb0 : σ (.n (val% «main_loop6» "base~0")) = written * x := by rw [isMul_sound hmb hat, hwr, hx]
  have hn : σ (.n (val% «main_loop6» "nsub_g")) = gen ^ ex * gen ^ es * gen ^ ep := by
    rw [isMul_sound hmn hat, isMul_sound hmn0 hat, hnx, hns, hnp]
  refine ⟨σ (.n (val% «main_loop6» "pi_0")), σ (.n (val% «main_loop6» "pi_1")),
    σ (.n (val% «main_loop6» "base")), σ (.n (val% «main_loop6» "cx_0")), σ (.n (val% «main_loop6» "cx_1")),
    σ (.n (val% «main_loop6» "cs_0")), σ (.n (val% «main_loop6» "cs_1")), σ (.n (val% «main_loop6» "cp_0")),
    σ (.n (val% «main_loop6» "cp_1")), σ (.n (val% «main_loop6» "pi_0~2")), σ (.n (val% «main_loop6» "pi_0~3")),
    ex, es, ep, ?_, hex, hes, hep, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := load_sound hlb hat; rwa [hb0] at this
  · have := hle _ _ _ (call_of_flat hall hcx)
    simpa [hlxt, hcov, hlxs, hnx] using this
  · have := hle _ _ _ (call_of_flat hall hcs)
    simpa [isMul_sound hms hat, hlst, hspc, hlss, hnx, hns] using this
  · have := hle _ _ _ (call_of_flat hall hcp)
    simpa [isMul_sound hmp hat, isMul_sound hmp0 hat, hpct, hpcc, hpcs, hnx, hns, hnp] using this
  · have := load_sound hld0 hat; rwa [monoIs_sound hmda hat, hdad, hx] at this
  · have := load_sound hld1 hat; rwa [monoIs_sound hmda hat, hdad, hx] at this
  · have := hle _ _ _ (call_of_flat hall hsd)
    simpa [monoIs_sound hmcar hat, hs0, hs1, hcar, hx] using this
  · have := load_sound hlpi0 hat; rwa [monoIs_sound hmpi0 hat, hcpi, hx] at this
  · have := load_sound hlpi1 hat; rwa [monoIs_sound hmpi1 hat, hcpi, hx] at this
  · have := load_sound hlw hat
    rwa [isMul_sound hmw1 hat, isMul_sound hmw hat, hn, hwr, hx] at this

theorem l6_stepC {rd : Reader} {C : CallRel} (hC : Unfolds rd C) {x : E} {ps : List E}
    (h : C fn_idx% «main_loop7» (x :: ps) []) :
    (∀ N cpi s0 s1 gsq cfresh, ps = [N, cpi, s0, s1, gsq, cfresh] →
      ∃ p0 p1, KidSubC C rd s0 s1 cpi gsq cfresh x p0 p1) ∧
      (x * gen + ps.headD 0 ≠ 0 → C fn_idx% «main_loop7» (x * gen :: ps) []) := by
  have hok := l6_ok
  simp only [l6Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hshape, hlen⟩, hm0⟩, hl0⟩, hm1⟩, hl1⟩, hmf⟩, hvs⟩ := hok
  obtain ⟨σ, hx, hps, hall, hnext⟩ := loop_stepC hC l6_idx hshape h
  refine ⟨fun N cpi s0 s1 gsq cfresh hN => ?_, hnext⟩
  have hat := atoms_of_flat hall
  have hpar : (coreProgram.getD idx% «main_loop7» default).params = (List.range 7).map V.n := by
    have hs := hshape
    simp only [loopShapeF, Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [hs.1.2, hlen]
  rw [hpar, hN] at hps
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, List.tail_cons, List.cons.injEq, and_true] at hps
  obtain ⟨-, hcpi, hs0, hs1, hgsq, hcf⟩ := hps
  refine ⟨σ (.n (val% «main_loop7» "s1#1")), σ (.n (val% «main_loop7» "s1#3")), ?_, ?_, ?_⟩
  · have := load_sound hl0 hat; rwa [monoIs_sound hm0 hat, hcpi, hx] at this
  · have := load_sound hl1 hat; rwa [monoIs_sound hm1 hat, hcpi, hx] at this
  · have := call_of_flat hall hvs
    simpa [monoIs_sound hmf hat, hs0, hs1, hgsq, hcf, hx] using this

end
end LeanVM.Guest.B1.Main
