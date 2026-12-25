/-
  LeanVM.Guest.B1.Main.LoopsC

  `main`'s loops under a call relation that unfolds: the iterations' facts with the witness
  carrying calls (the signature checks, the child proof's check) in that relation.
-/

module

public import LeanVM.Guest.B1.Main.Loops2
public import LeanVM.Guest.B1.Main.KidStatements
public import LeanVM.Guest.B1.Main.KidProofs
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
import LeanVM.Guest.Data.ValNames.main_loop7
import LeanVM.Guest.Data.ValNames.main_loop8
public import LeanVM.Guest.B1.Main.Interface
public import LeanVM.Guest.B1.Da.Interface
public import LeanVM.Guest.Batch.Def
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Core.Value.Bits

/-!
# `main`'s loops, under a call relation

G6's knowledge statement names the witnesses as functions of the execution's frames, so `main`'s
soundness is stated for any call relation `C` that **unfolds** (`Unfolds`: a call holds only when
the callee's body does at some valuation, its calls in `C`; `coreProgram.Rel` by `rel_iff`) and lies below `coreProgram.Rel` (the deterministic callees'
statements then apply). The loops under `C` are `Main.Unfolds`'; `RawXStepC`, `RawSStepC`,
`RawPStepC`, `KidStepC` keep the signature checks, the raw leanPCS statement's check and the child
proof's check in `C`, the other calls in `coreProgram.Rel`. A child's facts come from two loops: `main_loop7` builds its statement and stores
its digest (`KidDigC`), `main_loop8` checks its proof against the digest it reads back (`KidSubC`);
the memory holds one value a cell, so they are one child's (`KidDigC.step`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Node

@[expose] public section

/-! ## The callees' contracts -/

/-- **`main_loop3`'s run gives `RawXOut`**, from the check's statement (`seg` its statements,
`rawXSeg`): its body is the prelude, the check, the epilogue; the prelude's atoms hold first, the check
hands the epilogue on, with its claim `clOf σ` and its signature `sigOf σ`. -/
theorem rawXOut_of_body {C : CallRel} {rd : Reader} {clOf : Val → LeanXmssClaim}
    {sigOf : Val → LeanXmss.Signature}
    (hx : Sig.verify_lean_xmss_sound_Spec rawXSeg (.n (val% «main_loop3» "slot")) clOf sigOf)
    {σ : Val} {args : List E} (hp : (fn% «main_loop3»).params.map σ = args)
    (hb : Stmt.HoldsList C rd σ (fn% «main_loop3»).body False (fun rs => rs = [])) :
    RawXOut C rd args (clOf σ) (sigOf σ) := by
  have hpre : Stmt.noRetList rawXPre = true := by
    unfold rawXPre; decide +kernel
  rw [rawX_split, holdsList_append, holdsList_noRet _ hpre] at hb
  obtain ⟨h1, h2, h3⟩ := hx C rd σ rawXPost False _ hb.2
  refine ⟨σ, hp, ?_, h2, h3⟩
  rw [rawXFn, holdsList_append, holdsList_noRet _ hpre]
  exact ⟨hb.1, h1⟩

-- `rawSPost` drops 539 statements, over the default depth 512.
set_option maxRecDepth 2000 in
/-- **`main_loop4`'s run gives `RawSOut`**, from the check's statement (`rawSSeg`), with
`sp_layer`'s calls in its relation: the check hands the epilogue on, with the claim of the five
words at its signer read back (`ofCells`) and its signature `sigOf σ ρl` at layer valuations `ρl`
the check's statements give (`Layers`). -/
theorem rawSOut_of_body {C : CallRel} {rd : Reader}
    {Layers : Reader → Val → (ℕ → Sig.LName → E) → Prop}
    {sigOf : Val → (ℕ → Sig.LName → E) → Sphincs.Signature}
    (hs : Sig.verify_lean_sphincs_sound_Spec rawSSeg (.n (val% «main_loop4» "slot")) (.n (val% «main_loop4» "tabs")) fn_idx% «sp_layer»
      Sig.spLayerR Layers sigOf)
    (hlay : ∀ args rets, C fn_idx% «sp_layer» args rets → Sig.spLayerR rd args rets)
    {σ : Val} {args : List E} (hp : (fn% «main_loop4»).params.map σ = args)
    (hb : Stmt.HoldsList C rd σ (fn% «main_loop4»).body False (fun rs => rs = []))
    {ρl : ℕ → Sig.LName → E}
    (hL : ∀ rest next kret, Stmt.HoldsList C rd σ (rawSSeg ++ rest) next kret → Layers rd σ ρl) :
    RawSOut C rd args (LeanSphincsClaim.ofCells (readCells rd (σ (.n (val% «main_loop4» "slot"))) 5))
      (sigOf σ ρl) := by
  obtain ⟨h0, hs'⟩ := rawS_holds_split hb
  obtain ⟨h1, pk, m, hc, hv⟩ := hs C rd hlay σ rawSPost False _ hs'
  have e := ofCells_readCells_sphincs (c := (pk, m)) hc
  refine ⟨σ, hp, rawSFn_holds h0 h1, ?_⟩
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
  check, and the cells and the signature `wX args` of the check (`RawXOut`). -/
  xmss : ∀ args, C fn_idx% «main_loop3» args [] →
    RawXOut C rd args (wX args).1 (wX args).2
  /-- A raw leanSPHINCS iteration (`main_loop4`, the leanSPHINCS check inline), likewise
  (`RawSOut`). -/
  sphincs : ∀ args, C fn_idx% «main_loop4» args [] → RawSOut C rd args (wS args).1 (wS args).2
  /-- A raw leanPCS statement's check with the window table `bb0`, the tables at it
  (`Pcs.PcsPre`): it returns `Pcs.pcsRets` of the claims and openings `wP [slot, bb0] rets`, the
  first three cells at `slot` hold their statement and every opening is accepted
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

/-- **A slot chosen by a raw check**: the offset `s` is at most the region's last slot's, the log of `last`. -/
def AtMostLog (last : E) (s : ℕ) : Prop := ∃ s' < 2 ^ 32, s < 2 ^ 32 ∧ last = gen ^ (s + s')

/-- `x` range-checked against `last` itself. -/
theorem rcMost_sound {rd : Reader} (hm : MemOk rd) {σ : Val} {atoms : List Atom} {x b : V}
    (h : rcOf atoms x = some b) (hat : ∀ a ∈ atoms, a.Holds rd σ) :
    ∃ s, σ x = gen ^ s ∧ AtMostLog (σ b) s := by
  obtain ⟨y, t1, t2, h1, h2, h3⟩ := rcOf_sound h hat
  obtain ⟨e, e', he, he', hx, hk⟩ := rc_sound hm ⟨h1, h2, h3⟩
  exact ⟨e, hx, e', he', he, hk⟩

/-- **A raw leanXMSS signature** at the counter `x` of `main_loop3` on `x :: ps`: an offset `s` at most the
region's last slot's, the mark `MARK · x` in the slot's last cell, and the check wrote the claim `cl` in the
slot, `sig` verifying it. -/
def RawXStepC (rd : Reader) (last lxt : E) (x : E) (cl : LeanXmssClaim)
    (sig : LeanXmss.Signature) : Prop :=
  ∃ s, AtMostLog last s ∧ LoadHolds rd lxt (s + claimCells) (markE * x) ∧
    Sig.XmssOut rd (lxt * gen ^ s) cl sig

theorem rawXFn_params : rawXFn.params = (List.range 4).map V.n := by
  have hs := rawX_ok
  simp only [rawXOk, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨hsh, hlen⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hs
  simp only [loopShapeF, Bool.and_eq_true, decide_eq_true_eq] at hsh
  rw [hsh.1.2, hlen]

/-- **A run of `main_loop3` read as its meaning gives the raw leanXMSS signature's facts.** -/
theorem rawX_of_out {rd : Reader} {C : CallRel} (hm : MemOk rd) {x : E} {ps : List E}
    {cl : LeanXmssClaim} {sig : LeanXmss.Signature}
    (hout : RawXOut C rd (x :: ps) cl sig) :
    ∀ N last lxt, ps = [N, last, lxt] → RawXStepC rd last lxt x cl sig := by
  have hok := rawX_ok
  simp only [rawXOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hshape, -⟩, hrc⟩, hsl⟩, hc⟩, hmk⟩, hl⟩ := hok
  obtain ⟨σ, hp, hb, hout⟩ := hout
  obtain ⟨hx, hps, hall, -⟩ := loop_of_body (fn := rawXFn) hshape hp hb
  intro N last lxt hN
  have hat := atoms_of_flat hall
  have hps' := hps
  rw [rawXFn_params, hN] at hps'
  simp only [List.range_succ_eq_map, List.map_cons, List.map_map, List.tail_cons,
    List.cons.injEq] at hps'
  obtain ⟨-, hlast, hlxt, -⟩ := hps'
  obtain ⟨s, hs, hbl⟩ := rcMost_sound hm hrc hat
  have hslot : σ (.n (val% «main_loop3» "slot")) = lxt * gen ^ s := by rw [isMul_sound hsl hat, hs, hlxt]
  refine ⟨s, by rwa [← hlast], ?_, by rw [← hslot]; exact hout⟩
  have := load_sound hl hat
  have hcm : σ (.n (val% «main_loop3» "mark~0")) = markE := hat _ hc
  rwa [isMul_sound hmk hat, hcm, hx, hslot, loadHolds_mul_gen_pow] at this

/-- `main_loop3`'s iteration at `x`: its run and, while `x·g ≠ N`, the run at `x·g`. -/
theorem rawX_stepC {rd : Reader} {C : CallRel}
    (hX : ∀ args, C fn_idx% «main_loop3» args [] → ∃ cl sig, RawXOut C rd args cl sig) {x : E}
    {ps : List E} (h : C fn_idx% «main_loop3» (x :: ps) []) :
    C fn_idx% «main_loop3» (x :: ps) [] ∧
      (x * gen + ps.headD 0 ≠ 0 → C fn_idx% «main_loop3» (x * gen :: ps) []) := by
  have hok := rawX_ok
  simp only [rawXOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨cl, sig, σ, hp, hb, -⟩ := hX _ h
  exact ⟨h, (loop_of_body (fn := rawXFn) hok.1.1.1.1.1.1 hp hb).2.2.2⟩

/-- **A raw leanSPHINCS signature** at the counter `x`: an offset `s` at most the region's last slot's, the mark
`sp_marks · x` in the slot's last cell, and the check wrote the claim `cl` in the slot, `sig` verifying it. -/
def RawSStepC (rd : Reader) (last marks lst bb x : E) (cl : LeanSphincsClaim)
    (sig : Sphincs.Signature) : Prop :=
  ∃ s, AtMostLog last s ∧ LoadHolds rd lst (s + claimCells) (marks * x) ∧
    Sig.SphincsOut rd (lst * gen ^ s) bb cl.1 cl.2 sig

theorem rawSFn_params : rawSFn.params = (List.range 6).map V.n := by
  have hs := rawS_ok
  simp only [rawSOk, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨hsh, hlen⟩, -⟩, -⟩, -⟩, -⟩ := hs
  simp only [loopShapeF, Bool.and_eq_true, decide_eq_true_eq] at hsh
  rw [hsh.1.2, hlen]

/-- **A run of `main_loop4` read as its meaning gives the raw leanSPHINCS signature's facts.** -/
theorem rawS_of_out {rd : Reader} {C : CallRel} (hm : MemOk rd) {x : E} {cl : LeanSphincsClaim}
    {sig : Sphincs.Signature} {N last marks lst bb : E}
    (hout : RawSOut C rd (x :: [N, last, marks, lst, bb]) cl sig) :
    RawSStepC rd last marks lst bb x cl sig := by
  have hok := rawS_ok
  simp only [rawSOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hshape, -⟩, hrc⟩, hsl⟩, hmk⟩, hl⟩ := hok
  obtain ⟨σ, hp, hb, hout⟩ := hout
  obtain ⟨hx, hps, hall, -⟩ := loop_of_body (fn := rawSFn) hshape hp hb
  have hat := atoms_of_flat hall
  have hps' := hps
  rw [rawSFn_params] at hps'
  simp only [List.range_succ_eq_map, List.map_cons, List.map_map, List.tail_cons,
    List.cons.injEq] at hps'
  obtain ⟨-, hlast, hmarks, hlst, hbb, -⟩ := hps'
  obtain ⟨s, hs, hbl⟩ := rcMost_sound hm hrc hat
  have hslot : σ (.n (val% «main_loop4» "slot")) = lst * gen ^ s := by rw [isMul_sound hsl hat, hs, hlst]
  refine ⟨s, by rwa [← hlast], ?_, by rw [← hslot, ← hbb]; exact hout⟩
  have := load_sound hl hat
  rwa [isMul_sound hmk hat, hmarks, hx, hslot, loadHolds_mul_gen_pow] at this

/-- `main_loop4`'s iteration at `x`: its run and, while `x·g ≠ N`, the run at `x·g`. -/
theorem rawS_stepC {rd : Reader} {C : CallRel}
    (hS : ∀ args, C fn_idx% «main_loop4» args [] → ∃ cl sig, RawSOut C rd args cl sig) {x : E}
    {N last marks lst bb : E} (h : C fn_idx% «main_loop4» (x :: [N, last, marks, lst, bb]) []) :
    C fn_idx% «main_loop4» (x :: [N, last, marks, lst, bb]) [] ∧
      (x * gen + N ≠ 0 → C fn_idx% «main_loop4» (x * gen :: [N, last, marks, lst, bb]) []) := by
  have hok := rawS_ok
  simp only [rawSOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨cl, sig, σ, hp, hb, -⟩ := hS _ h
  exact ⟨h, (loop_of_body (fn := rawSFn) hok.1.1.1.1.1 hp hb).2.2.2⟩

/-- **A raw leanPCS statement** at the counter `x` of `main_loop5`: an offset `s` at most the region's last
slot's, zero in the slot's fourth and fifth cells, the mark `pc_marks · x` in its last cell, its check's call
(in `C`) on the slot returning `nc`, and the chain's cells at `pcs_opened · x`: `base`, then `base · nc`. -/
def RawPStepC (C : CallRel) (rd : Reader) (last marks pct tabs opened x : E) : Prop :=
  ∃ (s : ℕ) (nc base : E), AtMostLog last s ∧ LoadHolds rd pct (s + 3) 0 ∧ LoadHolds rd pct (s + 4) 0 ∧
    LoadHolds rd pct (s + claimCells) (marks * x) ∧
    C fn_idx% «verify_lean_pcs_statement» [pct * gen ^ s, tabs] [nc] ∧
    LoadHolds rd (opened * x) 0 base ∧ LoadHolds rd (opened * x) 1 (base * nc)

/-- `main_loop5`'s iteration at `x`: the raw leanPCS statement's facts and, while `x·g ≠ N`, the
run at `x·g`. -/
theorem lp_stepC {rd : Reader} {C : CallRel} (hC : Unfolds rd C) (hm : MemOk rd) {x : E}
    {ps : List E} (h : C fn_idx% «main_loop5» (x :: ps) []) :
    (∀ N last marks pct tabs opened, ps = [N, last, marks, pct, tabs, opened] →
      RawPStepC C rd last marks pct tabs opened x) ∧
      (x * gen + ps.headD 0 ≠ 0 → C fn_idx% «main_loop5» (x * gen :: ps) []) := by
  have hok := lp_ok
  simp only [lpOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hok
  obtain ⟨hshape, hlen, hrc, hsl, hc3, hl3, hc4, hl4, hmk, hlm, hcall, hmo, hlo, hmn, hmo1, hln⟩ := hok
  obtain ⟨σ, hx, hps, hall, hnext⟩ := loop_stepC hC lp_idx hshape h
  refine ⟨fun N last marks pct tabs opened hN => ?_, hnext⟩
  have hat := atoms_of_flat hall
  have hpar : (fn% «main_loop5»).params = (List.range 7).map V.n := by
    have hs := hshape
    simp only [loopShapeF, Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [hs.1.2, hlen]
  rw [hpar, hN] at hps
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, List.tail_cons, List.cons.injEq, and_true] at hps
  obtain ⟨-, hlast, hmarks, hpct, htabs, hopened⟩ := hps
  obtain ⟨s, hs, hbl⟩ := rcMost_sound hm hrc hat
  have hslot : σ (.n (val% «main_loop5» "slot")) = pct * gen ^ s := by rw [isMul_sound hsl hat, hs, hpct]
  have l3 := load_sound hl3 hat
  have l4 := load_sound hl4 hat
  have lm := load_sound hlm hat
  rw [hslot, loadHolds_mul_gen_pow] at l3 l4 lm
  rw [const_sound hc3 hat, word_zero] at l3
  rw [const_sound hc4 hat, word_zero] at l4
  rw [isMul_sound hmk hat, hmarks, hx] at lm
  refine ⟨s, σ (.n (val% «main_loop5» "n_claims")), σ (.n (val% «main_loop5» "s4#1")), by rwa [← hlast],
    l3, l4, lm, ?_, ?_, ?_⟩
  · have := call_of_flat hall hcall
    simpa [hslot, htabs] using this
  · have := load_sound hlo hat
    rwa [isMul_sound hmo hat, hopened, hx] at this
  · have := load_sound hln hat
    rwa [isMul_sound hmo1 hat, isMul_sound hmn hat, hopened, hx] at this

/-- **Child `x`'s statement** (`main_loop7`'s iteration): its base `written[x]`, its counts `g^ex`,
`g^es`, `g^ep`, its three rebuilt lists' digests (the leanXMSS list in the table of `lxs`'s log slots, the
leanSPHINCS list in that of `lss`'s, the leanPCS list in that of `pcs`'s), its DA digest's cells at
`da_digests · x^2`, its statement's digest `(p0, p1)` at `child_pi · x^2`, and
`written[x · g] = base · g^(ex + es + ep)`. -/
def KidDigC (rd : Reader) (written lxt lxs lst lss pct pcs carried dadig s0 s1 cpi x p0 p1 : E) : Prop :=
  ∃ (base cx0 cx1 cs0 cs1 cp0 cp1 d0 d1 : E) (ex es ep : ℕ),
    LoadHolds rd (written * x) 0 base ∧ ex < 2 ^ 32 ∧ es < 2 ^ 32 ∧ ep < 2 ^ 32 ∧
    coreProgram.Rel rd fn_idx% «child_claim_list_digest» [lxt, base, lxs, gen ^ ex] [cx0, cx1] ∧
    coreProgram.Rel rd fn_idx% «child_claim_list_digest» [lst, base * gen ^ ex, lss, gen ^ es] [cs0, cs1] ∧
    coreProgram.Rel rd fn_idx% «child_claim_list_digest» [pct, base * gen ^ ex * gen ^ es, pcs, gen ^ ep]
      [cp0, cp1] ∧
    LoadHolds rd (dadig * x ^ 2) 0 d0 ∧ LoadHolds rd (dadig * x ^ 2) 1 d1 ∧
    coreProgram.Rel rd fn_idx% «statement_digest»
      [s0, s1, cx0, cx1, cs0, cs1, cp0, cp1, d0, d1, carried * x ^ 24] [p0, p1] ∧
    LoadHolds rd (cpi * x ^ 2) 0 p0 ∧ LoadHolds rd (cpi * x ^ 2) 1 p1 ∧
    LoadHolds rd (written * x) 1 (base * (gen ^ ex * gen ^ es * gen ^ ep))

/-- **Child `x`'s proof** (`main_loop8`'s iteration): its check (in `C`) against the digest
`(p0, p1)` at `child_pi · x^2`, its fresh claim at `child_fresh · x^24`. -/
def KidSubC (C : CallRel) (rd : Reader) (s0 s1 cpi gsq cfresh x p0 p1 : E) : Prop :=
  LoadHolds rd (cpi * x ^ 2) 0 p0 ∧ LoadHolds rd (cpi * x ^ 2) 1 p1 ∧
    C fn_idx% «verify_sub» [p0, p1, s0, s1, gsq, cfresh * x ^ 24] []

/-- **Child `x`'s facts**: its statement (`KidDigC`) and its proof's check (in `C`) against that
statement's digest. -/
def KidStepC (C : CallRel) (rd : Reader) (written lxt lxs lst lss pct pcs carried dadig s0 s1 cpi gsq
    cfresh x : E) : Prop :=
  ∃ p0 p1 : E, KidDigC rd written lxt lxs lst lss pct pcs carried dadig s0 s1 cpi x p0 p1 ∧
    C fn_idx% «verify_sub» [p0, p1, s0, s1, gsq, cfresh * x ^ 24] []

/-- A child's statement's digest is at `child_pi · x^2`. -/
theorem KidDigC.pi {rd : Reader} {written lxt lxs lst lss pct pcs carried dadig s0 s1 cpi x p0 p1 : E}
    (hd : KidDigC rd written lxt lxs lst lss pct pcs carried dadig s0 s1 cpi x p0 p1) :
    LoadHolds rd (cpi * x ^ 2) 0 p0 ∧ LoadHolds rd (cpi * x ^ 2) 1 p1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, h0, h1, -⟩ := hd
  exact ⟨h0, h1⟩

/-- **A child's statement and its proof's check, each from its own loop, are the child's
facts**: the check read the digest the statement's loop stored. -/
theorem KidDigC.step {C : CallRel} {rd : Reader} {written lxt lxs lst lss pct pcs carried dadig s0 s1 cpi
    gsq cfresh x p0 p1 q0 q1 : E}
    (hd : KidDigC rd written lxt lxs lst lss pct pcs carried dadig s0 s1 cpi x p0 p1)
    (hs : KidSubC C rd s0 s1 cpi gsq cfresh x q0 q1) :
    KidStepC C rd written lxt lxs lst lss pct pcs carried dadig s0 s1 cpi gsq cfresh x := by
  obtain ⟨l0, l1, hsub⟩ := hs
  rw [loadHolds_unique l0 hd.pi.1, loadHolds_unique l1 hd.pi.2] at hsub
  exact ⟨p0, p1, hd, hsub⟩

theorem kidSt_stepC {rd : Reader} {C : CallRel} (hC : Unfolds rd C)
    (hle : CallRel.Le C (coreProgram.Rel rd)) (hm : MemOk rd) {x : E} {ps : List E}
    (h : C fn_idx% «main_loop7» (x :: ps) []) :
    (∀ N written lxt lxs lst lss pct pcs carried dadig s0 s1 cpi,
      ps = [N, written, lxt, lxs, lst, lss, pct, pcs, carried, dadig, s0, s1, cpi] →
      ∃ p0 p1, KidDigC rd written lxt lxs lst lss pct pcs carried dadig s0 s1 cpi x p0 p1) ∧
      (x * gen + ps.headD 0 ≠ 0 → C fn_idx% «main_loop7» (x * gen :: ps) []) := by
  have hf := kidSt_idx
  have hok := kidSt_ok
  simp only [kidStOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hok
  obtain ⟨hshape, hlen, hmb, hlb, hg0, hg1, hg2, hmn0, hmn, hcx, hms, hcs, hmp0, hmp, hcp, hmcar,
    hmda, hld0, hld1, hsd, hmpi0, hlpi0, hmpi1, hlpi1, hmw, hmw1, hlw⟩ := hok
  obtain ⟨σ, hx, hps, hall, hnext⟩ := loop_stepC hC hf hshape h
  refine ⟨fun N written lxt lxs lst lss pct pcs carried dadig s0 s1 cpi hN => ?_, hnext⟩
  have hat := atoms_of_flat hall
  have hpar : (fn% «main_loop7»).params = (List.range 14).map V.n := by
    have hs := hshape
    simp only [loopShapeF, Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [hs.1.2, hlen]
  rw [hpar, hN] at hps
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, List.tail_cons, List.cons.injEq, and_true] at hps
  obtain ⟨-, hwr, hlxt, hlxs, hlst, hlss, hpct, hpcs, hcar, hdad, hs0, hs1, hcpi⟩ := hps
  obtain ⟨ex, hex, hnx⟩ := load_gpow hm (touch_sound hg0 hat)
  obtain ⟨es, hes, hns⟩ := load_gpow hm (touch_sound hg1 hat)
  obtain ⟨ep, hep, hnp⟩ := load_gpow hm (touch_sound hg2 hat)
  have hb0 : σ (.n (val% «main_loop7» "base~0")) = written * x := by rw [isMul_sound hmb hat, hwr, hx]
  have hn : σ (.n (val% «main_loop7» "nsub_g")) = gen ^ ex * gen ^ es * gen ^ ep := by
    rw [isMul_sound hmn hat, isMul_sound hmn0 hat, hnx, hns, hnp]
  refine ⟨σ (.n (val% «main_loop7» "pi_0")), σ (.n (val% «main_loop7» "pi_1")),
    σ (.n (val% «main_loop7» "base")), σ (.n (val% «main_loop7» "cx_0")), σ (.n (val% «main_loop7» "cx_1")),
    σ (.n (val% «main_loop7» "cs_0")), σ (.n (val% «main_loop7» "cs_1")), σ (.n (val% «main_loop7» "cp_0")),
    σ (.n (val% «main_loop7» "cp_1")), σ (.n (val% «main_loop7» "pi_0~2")), σ (.n (val% «main_loop7» "pi_0~3")),
    ex, es, ep, ?_, hex, hes, hep, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := load_sound hlb hat; rwa [hb0] at this
  · have := hle _ _ _ (call_of_flat hall hcx)
    simpa [hlxt, hlxs, hnx] using this
  · have := hle _ _ _ (call_of_flat hall hcs)
    simpa [isMul_sound hms hat, hlst, hlss, hnx, hns] using this
  · have := hle _ _ _ (call_of_flat hall hcp)
    simpa [isMul_sound hmp hat, isMul_sound hmp0 hat, hpct, hpcs, hnx, hns, hnp] using this
  · have := load_sound hld0 hat; rwa [monoIs_sound hmda hat, hdad, hx] at this
  · have := load_sound hld1 hat; rwa [monoIs_sound hmda hat, hdad, hx] at this
  · have := hle _ _ _ (call_of_flat hall hsd)
    simpa [monoIs_sound hmcar hat, hs0, hs1, hcar, hx] using this
  · have := load_sound hlpi0 hat; rwa [monoIs_sound hmpi0 hat, hcpi, hx] at this
  · have := load_sound hlpi1 hat; rwa [monoIs_sound hmpi1 hat, hcpi, hx] at this
  · have := load_sound hlw hat
    rwa [isMul_sound hmw1 hat, isMul_sound hmw hat, hn, hwr, hx] at this

theorem kidPf_stepC {rd : Reader} {C : CallRel} (hC : Unfolds rd C) {x : E} {ps : List E}
    (h : C fn_idx% «main_loop8» (x :: ps) []) :
    (∀ N cpi s0 s1 gsq cfresh, ps = [N, cpi, s0, s1, gsq, cfresh] →
      ∃ p0 p1, KidSubC C rd s0 s1 cpi gsq cfresh x p0 p1) ∧
      (x * gen + ps.headD 0 ≠ 0 → C fn_idx% «main_loop8» (x * gen :: ps) []) := by
  have hok := kidPf_ok
  simp only [kidPfOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hshape, hlen⟩, hm0⟩, hl0⟩, hm1⟩, hl1⟩, hmf⟩, hvs⟩ := hok
  obtain ⟨σ, hx, hps, hall, hnext⟩ := loop_stepC hC kidPf_idx hshape h
  refine ⟨fun N cpi s0 s1 gsq cfresh hN => ?_, hnext⟩
  have hat := atoms_of_flat hall
  have hpar : (fn% «main_loop8»).params = (List.range 7).map V.n := by
    have hs := hshape
    simp only [loopShapeF, Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [hs.1.2, hlen]
  rw [hpar, hN] at hps
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, List.tail_cons, List.cons.injEq, and_true] at hps
  obtain ⟨-, hcpi, hs0, hs1, hgsq, hcf⟩ := hps
  refine ⟨σ (.n (val% «main_loop8» "s1#1")), σ (.n (val% «main_loop8» "s1#3")), ?_, ?_, ?_⟩
  · have := load_sound hl0 hat; rwa [monoIs_sound hm0 hat, hcpi, hx] at this
  · have := load_sound hl1 hat; rwa [monoIs_sound hm1 hat, hcpi, hx] at this
  · have := call_of_flat hall hvs
    simpa [monoIs_sound hmf hat, hs0, hs1, hgsq, hcf, hx] using this

end
end LeanVM.Guest.B1.Main
