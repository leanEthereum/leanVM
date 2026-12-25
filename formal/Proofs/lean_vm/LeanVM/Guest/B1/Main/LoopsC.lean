/-
  LeanVM.Guest.B1.Main.LoopsC

  `main`'s loops under a call relation that unfolds: the iterations' facts with the witness
  carrying calls (the signature checks, the child proof's check) in that relation.
-/

module

public import LeanVM.Guest.B1.Main.Loops2
public import LeanVM.Guest.B1.Main.Loop4
public import LeanVM.Guest.B1.Main.Loop5
public import LeanVM.Guest.B1.Main.Unfolds
public import LeanVM.Guest.B1.Main.Frames
public import LeanVM.Guest.B1.Sig.XmssSig
public import LeanVM.Guest.B1.Sig.SphincsSig
public import LeanVM.Guest.B1.Sig.SpLayerRef
public import LeanVM.Guest.B1.Main.Decoders
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.B1.Digest.Loops
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop2
import LeanVM.Guest.Data.ValNames.main_loop3
import LeanVM.Guest.Data.ValNames.main_loop4
import LeanVM.Guest.Data.ValNames.main_loop5
import LeanVM.Guest.B1.Common.Find
public import LeanVM.Guest.B1.Main.Interface
public import LeanVM.Guest.B1.Da.Interface
public import LeanVM.Guest.Batch.Def
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Core.Value.Bits

/-!
# `main`'s loops, under a call relation

G6's knowledge statement names the witnesses as functions of the execution's frames, so `main`'s
soundness is stated for any call relation `C` that **unfolds** (`Unfolds`: a call holds only when
the callee's body does at some valuation, its calls in `C`; `coreProgram.Rel` by `rel_iff`) and lies below
`coreProgram.Rel` (the deterministic callees' statements then apply). The loops under `C` are `Main.Unfolds`';
`RawXStepC`, `RawSStepC`, `KidStepC` keep the signature checks and the child proof's check in `C`, the other
calls in `coreProgram.Rel`. A child's facts come from two loops: `main_loop4` builds its statement and stores
its digest (`KidDigC`), `main_loop5` checks its proof against the digest it reads back (`KidSubC`); the memory
holds one value a cell, so they are one child's (`KidDigC.step`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Node

@[expose] public section

/-! ## The callees' contracts -/

theorem find_loop2 : coreProgram.find? fn_idx% «main_loop2» = some fn% «main_loop2» :=
  coreProgram_find?_at (j := idx% «main_loop2») rfl

theorem find_loop3 : coreProgram.find? fn_idx% «main_loop3» = some fn% «main_loop3» :=
  coreProgram_find?_at (j := idx% «main_loop3») rfl

/-- **`main_loop2`'s run gives `Loop2Out`**, from the check's statement (`seg` its statements,
`l2Seg`): its body is the prelude, the check, the epilogue; the prelude's atoms hold first, the check
hands the epilogue on, with its claim `clOf σ` and its signature `sigOf σ`. -/
theorem loop2Out_of_body {C : CallRel} {rd : Reader} {clOf : Val → LeanXmssClaim}
    {sigOf : Val → LeanXmss.Signature}
    (hx : Sig.verify_lean_xmss_sound_Spec l2Seg (.n (val% «main_loop2» "slot")) clOf sigOf)
    {σ : Val} {args : List E} (hp : (fn% «main_loop2»).params.map σ = args)
    (hb : Stmt.HoldsList C rd σ (fn% «main_loop2»).body False (fun rs => rs = [])) :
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
/-- **`main_loop3`'s run gives `Loop3Out`**, from the check's statement (`l3Seg`), with
`sp_layer`'s calls in its relation: the check hands the epilogue on, with the claim of the five
words at its signer read back (`ofCells`) and its signature `sigOf σ ρl` at layer valuations `ρl`
the check's statements give (`Layers`). -/
theorem loop3Out_of_body {C : CallRel} {rd : Reader}
    {Layers : Reader → Val → (ℕ → Sig.LName → E) → Prop}
    {sigOf : Val → (ℕ → Sig.LName → E) → Sphincs.Signature}
    (hs : Sig.verify_lean_sphincs_sound_Spec l3Seg (.n (val% «main_loop3» "slot")) (.n (val% «main_loop3» "tabs")) fn_idx% «sp_layer»
      Sig.spLayerR Layers sigOf)
    (hlay : ∀ args rets, C fn_idx% «sp_layer» args rets → Sig.spLayerR rd args rets)
    {σ : Val} {args : List E} (hp : (fn% «main_loop3»).params.map σ = args)
    (hb : Stmt.HoldsList C rd σ (fn% «main_loop3»).body False (fun rs => rs = []))
    {ρl : ℕ → Sig.LName → E}
    (hL : ∀ rest next kret, Stmt.HoldsList C rd σ (l3Seg ++ rest) next kret → Layers rd σ ρl) :
    Loop3Out C rd args (LeanSphincsClaim.ofCells (readCells rd (σ (.n (val% «main_loop3» "slot"))) 5))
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
    (wD : List E → List E → LeanVM.Da.MatrixWitness)
    (wV : List E → Proof) (wA : List E → BatchingHints) : Prop where
  /-- A raw leanXMSS iteration (`main_loop2`, the leanXMSS check inline): its body around the
  check, and the cells and the signature `wX args` of the check (`Loop2Out`). -/
  xmss : ∀ args, C fn_idx% «main_loop2» args [] →
    Loop2Out C rd args (wX args).1 (wX args).2
  /-- A raw leanSPHINCS iteration (`main_loop3`, the leanSPHINCS check inline), likewise
  (`Loop3Out`). -/
  sphincs : ∀ args, C fn_idx% «main_loop3» args [] → Loop3Out C rd args (wS args).1 (wS args).2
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

/-- **A slot chosen by a raw signature**: the offset `s` is at most the region's last slot's, the log of `last`. -/
def AtMostLog (last : E) (s : ℕ) : Prop := ∃ s' < 2 ^ 32, s < 2 ^ 32 ∧ last = gen ^ (s + s')

/-- `x` range-checked against `last` itself. -/
theorem rcMost_sound {rd : Reader} (hm : MemOk rd) {σ : Val} {atoms : List Atom} {x b : V}
    (h : rcOf atoms x = some b) (hat : ∀ a ∈ atoms, a.Holds rd σ) :
    ∃ s, σ x = gen ^ s ∧ AtMostLog (σ b) s := by
  obtain ⟨y, t1, t2, h1, h2, h3⟩ := rcOf_sound h hat
  obtain ⟨e, e', he, he', hx, hk⟩ := rc_sound hm ⟨h1, h2, h3⟩
  exact ⟨e, hx, e', he', he, hk⟩

/-- **A raw leanXMSS signature** at the counter `x` of `main_loop2` on `x :: ps`: an offset `s` at most the
region's last slot's, the mark `MARK · x` in the slot's last cell, and the check wrote the claim `cl` in the
slot, `sig` verifying it. -/
def RawXStepC (rd : Reader) (last lxt : E) (x : E) (cl : LeanXmssClaim)
    (sig : LeanXmss.Signature) : Prop :=
  ∃ s, AtMostLog last s ∧ LoadHolds rd lxt (s + claimCells) (markE * x) ∧
    Sig.XmssOut rd (lxt * gen ^ s) cl sig

theorem l2Fn_params : l2Fn.params = (List.range 4).map V.n := by
  have hs := l3_ok
  simp only [l3Ok, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨hsh, hlen⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hs
  simp only [loopShapeF, Bool.and_eq_true, decide_eq_true_eq] at hsh
  rw [hsh.1.2, hlen]

/-- **A run of `main_loop2` read as its meaning gives the raw leanXMSS signature's facts.** -/
theorem rawX_of_out {rd : Reader} {C : CallRel} (hm : MemOk rd) {x : E} {ps : List E}
    {cl : LeanXmssClaim} {sig : LeanXmss.Signature}
    (hout : Loop2Out C rd (x :: ps) cl sig) :
    ∀ N last lxt, ps = [N, last, lxt] → RawXStepC rd last lxt x cl sig := by
  have hok := l3_ok
  simp only [l3Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hshape, -⟩, hrc⟩, hsl⟩, hc⟩, hmk⟩, hl⟩ := hok
  obtain ⟨σ, hp, hb, hout⟩ := hout
  obtain ⟨hx, hps, hall, -⟩ := loop_of_body (fn := l2Fn) hshape hp hb
  intro N last lxt hN
  have hat := atoms_of_flat hall
  have hps' := hps
  rw [l2Fn_params, hN] at hps'
  simp only [List.range_succ_eq_map, List.map_cons, List.map_map, List.tail_cons,
    List.cons.injEq] at hps'
  obtain ⟨-, hlast, hlxt, -⟩ := hps'
  obtain ⟨s, hs, hbl⟩ := rcMost_sound hm hrc hat
  have hslot : σ (.n (val% «main_loop2» "slot")) = lxt * gen ^ s := by rw [isMul_sound hsl hat, hs, hlxt]
  refine ⟨s, by rwa [← hlast], ?_, by rw [← hslot]; exact hout⟩
  have := load_sound hl hat
  have hcm : σ (.n (val% «main_loop2» "mark~0")) = markE := hat _ hc
  rwa [isMul_sound hmk hat, hcm, hx, hslot, loadHolds_mul_gen_pow] at this

/-- `main_loop2`'s iteration at `x`: its run and, while `x·g ≠ N`, the run at `x·g`. -/
theorem l3_stepC {rd : Reader} {C : CallRel}
    (hX : ∀ args, C fn_idx% «main_loop2» args [] → ∃ cl sig, Loop2Out C rd args cl sig) {x : E}
    {ps : List E} (h : C fn_idx% «main_loop2» (x :: ps) []) :
    C fn_idx% «main_loop2» (x :: ps) [] ∧
      (x * gen + ps.headD 0 ≠ 0 → C fn_idx% «main_loop2» (x * gen :: ps) []) := by
  have hok := l3_ok
  simp only [l3Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨cl, sig, σ, hp, hb, -⟩ := hX _ h
  exact ⟨h, (loop_of_body (fn := l2Fn) hok.1.1.1.1.1.1 hp hb).2.2.2⟩

/-- **A raw leanSPHINCS signature** at the counter `x`: an offset `s` at most the region's last slot's, the mark
`sp_marks · x` in the slot's last cell, and the check wrote the claim `cl` in the slot, `sig` verifying it. -/
def RawSStepC (rd : Reader) (last marks lst bb x : E) (cl : LeanSphincsClaim)
    (sig : Sphincs.Signature) : Prop :=
  ∃ s, AtMostLog last s ∧ LoadHolds rd lst (s + claimCells) (marks * x) ∧
    Sig.SphincsOut rd (lst * gen ^ s) bb cl.1 cl.2 sig

theorem l3Fn_params : l3Fn.params = (List.range 6).map V.n := by
  have hs := l4_ok
  simp only [l4Ok, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨hsh, hlen⟩, -⟩, -⟩, -⟩, -⟩ := hs
  simp only [loopShapeF, Bool.and_eq_true, decide_eq_true_eq] at hsh
  rw [hsh.1.2, hlen]

/-- **A run of `main_loop3` read as its meaning gives the raw leanSPHINCS signature's facts.** -/
theorem rawS_of_out {rd : Reader} {C : CallRel} (hm : MemOk rd) {x : E} {cl : LeanSphincsClaim}
    {sig : Sphincs.Signature} {N last marks lst bb : E}
    (hout : Loop3Out C rd (x :: [N, last, marks, lst, bb]) cl sig) :
    RawSStepC rd last marks lst bb x cl sig := by
  have hok := l4_ok
  simp only [l4Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hshape, -⟩, hrc⟩, hsl⟩, hmk⟩, hl⟩ := hok
  obtain ⟨σ, hp, hb, hout⟩ := hout
  obtain ⟨hx, hps, hall, -⟩ := loop_of_body (fn := l3Fn) hshape hp hb
  have hat := atoms_of_flat hall
  have hps' := hps
  rw [l3Fn_params] at hps'
  simp only [List.range_succ_eq_map, List.map_cons, List.map_map, List.tail_cons,
    List.cons.injEq] at hps'
  obtain ⟨-, hlast, hmarks, hlst, hbb, -⟩ := hps'
  obtain ⟨s, hs, hbl⟩ := rcMost_sound hm hrc hat
  have hslot : σ (.n (val% «main_loop3» "slot")) = lst * gen ^ s := by rw [isMul_sound hsl hat, hs, hlst]
  refine ⟨s, by rwa [← hlast], ?_, by rw [← hslot, ← hbb]; exact hout⟩
  have := load_sound hl hat
  rwa [isMul_sound hmk hat, hmarks, hx, hslot, loadHolds_mul_gen_pow] at this

/-- `main_loop3`'s iteration at `x`: its run and, while `x·g ≠ N`, the run at `x·g`. -/
theorem l4_stepC {rd : Reader} {C : CallRel}
    (hS : ∀ args, C fn_idx% «main_loop3» args [] → ∃ cl sig, Loop3Out C rd args cl sig) {x : E}
    {N last marks lst bb : E} (h : C fn_idx% «main_loop3» (x :: [N, last, marks, lst, bb]) []) :
    C fn_idx% «main_loop3» (x :: [N, last, marks, lst, bb]) [] ∧
      (x * gen + N ≠ 0 → C fn_idx% «main_loop3» (x * gen :: [N, last, marks, lst, bb]) []) := by
  have hok := l4_ok
  simp only [l4Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨cl, sig, σ, hp, hb, -⟩ := hS _ h
  exact ⟨h, (loop_of_body (fn := l3Fn) hok.1.1.1.1.1 hp hb).2.2.2⟩

/-- **Child `x`'s statement** (`main_loop4`'s iteration): its base `written[x]`, its counts `g^ex`,
`g^es`, its two rebuilt claim lists' digests (the leanXMSS list in the region of `lxs`'s log slots,
the leanSPHINCS list in that of `lss`'s), its DA digest's cells at `da_digests · x^2`,
its statement's digest `(p0, p1)` at `child_pi · x^2`, and `written[x · g] = base · g^(ex + es)`. -/
def KidDigC (rd : Reader) (written lxt lxs lst lss carried dadig s0 s1 cpi x p0 p1 : E) :
    Prop :=
  ∃ (base cx0 cx1 cs0 cs1 d0 d1 : E) (ex es : ℕ),
    LoadHolds rd (written * x) 0 base ∧ ex < 2 ^ 32 ∧ es < 2 ^ 32 ∧
    coreProgram.Rel rd fn_idx% «child_claim_list_digest» [lxt, base, lxs, gen ^ ex] [cx0, cx1] ∧
    coreProgram.Rel rd fn_idx% «child_claim_list_digest» [lst, base * gen ^ ex, lss, gen ^ es]
      [cs0, cs1] ∧
    LoadHolds rd (dadig * x ^ 2) 0 d0 ∧ LoadHolds rd (dadig * x ^ 2) 1 d1 ∧
    coreProgram.Rel rd fn_idx% «statement_digest» [s0, s1, cx0, cx1, cs0, cs1, d0, d1, carried * x ^ 24]
      [p0, p1] ∧
    LoadHolds rd (cpi * x ^ 2) 0 p0 ∧ LoadHolds rd (cpi * x ^ 2) 1 p1 ∧
    LoadHolds rd (written * x) 1 (base * (gen ^ ex * gen ^ es))

/-- **Child `x`'s proof** (`main_loop5`'s iteration): its check (in `C`) against the digest
`(p0, p1)` at `child_pi · x^2`, its fresh claim at `child_fresh · x^24`. -/
def KidSubC (C : CallRel) (rd : Reader) (s0 s1 cpi gsq cfresh x p0 p1 : E) : Prop :=
  LoadHolds rd (cpi * x ^ 2) 0 p0 ∧ LoadHolds rd (cpi * x ^ 2) 1 p1 ∧
    C fn_idx% «verify_sub» [p0, p1, s0, s1, gsq, cfresh * x ^ 24] []

/-- **Child `x`'s facts**: its statement (`KidDigC`) and its proof's check (in `C`) against that
statement's digest. -/
def KidStepC (C : CallRel) (rd : Reader) (written lxt lxs lst lss carried dadig s0 s1
    cpi gsq cfresh x : E) : Prop :=
  ∃ p0 p1 : E, KidDigC rd written lxt lxs lst lss carried dadig s0 s1 cpi x p0 p1 ∧
    C fn_idx% «verify_sub» [p0, p1, s0, s1, gsq, cfresh * x ^ 24] []

/-- A child's statement's digest is at `child_pi · x^2`. -/
theorem KidDigC.pi {rd : Reader} {written lxt lxs lst lss carried dadig s0 s1 cpi x p0
    p1 : E} (hd : KidDigC rd written lxt lxs lst lss carried dadig s0 s1 cpi x p0 p1) :
    LoadHolds rd (cpi * x ^ 2) 0 p0 ∧ LoadHolds rd (cpi * x ^ 2) 1 p1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, h0, h1, -⟩ := hd
  exact ⟨h0, h1⟩

/-- **A child's statement and its proof's check, each from its own loop, are the child's
facts**: the check read the digest the statement's loop stored. -/
theorem KidDigC.step {C : CallRel} {rd : Reader} {written lxt lxs lst lss carried dadig
    s0 s1 cpi gsq cfresh x p0 p1 q0 q1 : E}
    (hd : KidDigC rd written lxt lxs lst lss carried dadig s0 s1 cpi x p0 p1)
    (hs : KidSubC C rd s0 s1 cpi gsq cfresh x q0 q1) :
    KidStepC C rd written lxt lxs lst lss carried dadig s0 s1 cpi gsq cfresh x := by
  obtain ⟨l0, l1, hsub⟩ := hs
  rw [loadHolds_unique l0 hd.pi.1, loadHolds_unique l1 hd.pi.2] at hsub
  exact ⟨p0, p1, hd, hsub⟩

theorem l5_stepC {rd : Reader} {C : CallRel} (hC : Unfolds rd C)
    (hle : CallRel.Le C (coreProgram.Rel rd)) (hm : MemOk rd) {x : E} {ps : List E}
    (h : C fn_idx% «main_loop4» (x :: ps) []) :
    (∀ N written lxt lxs lst lss carried dadig s0 s1 cpi,
      ps = [N, written, lxt, lxs, lst, lss, carried, dadig, s0, s1, cpi] →
      ∃ p0 p1, KidDigC rd written lxt lxs lst lss carried dadig s0 s1 cpi x p0 p1) ∧
      (x * gen + ps.headD 0 ≠ 0 → C fn_idx% «main_loop4» (x * gen :: ps) []) := by
  have hf := l5_idx
  have hok := l5_ok
  simp only [l5Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hshape, hlen⟩, hm16⟩, hl17⟩, hg18⟩, hg19⟩, hm28⟩, hcx⟩,
    hm31⟩, hcs⟩, hm39⟩, hm41⟩, hl42⟩, hl43⟩, hsd⟩, hm47⟩, hl44⟩, hm48⟩, hl45⟩,
    hm55⟩, hm56⟩, hl55⟩ := hok
  obtain ⟨σ, hx, hps, hall, hnext⟩ := loop_stepC hC hf hshape h
  refine ⟨fun N written lxt lxs lst lss carried dadig s0 s1 cpi hN => ?_, hnext⟩
  have hat := atoms_of_flat hall
  have hpar : (coreProgram.getD idx% «main_loop4» default).params = (List.range 12).map V.n := by
    have hs := hshape
    simp only [loopShapeF, Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [hs.1.2, hlen]
  rw [hpar, hN] at hps
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, List.tail_cons, List.cons.injEq, and_true] at hps
  obtain ⟨-, hwr, hlxt, hlxs, hlst, hlss, hcar, hdad, hs0, hs1, hcpi⟩ := hps
  obtain ⟨ex, hex, hnx⟩ := load_gpow hm (touch_sound hg18 hat)
  obtain ⟨es, hes, hns⟩ := load_gpow hm (touch_sound hg19 hat)
  have h16 : σ (.n (val% «main_loop4» "base~0")) = written * x := by rw [isMul_sound hm16 hat, hwr, hx]
  have h28 : σ (.n (val% «main_loop4» "nsub_g")) = gen ^ ex * gen ^ es := by rw [isMul_sound hm28 hat, hnx, hns]
  refine ⟨σ (.n (val% «main_loop4» "pi_0")), σ (.n (val% «main_loop4» "pi_1")),
    σ (.n (val% «main_loop4» "base")), σ (.n (val% «main_loop4» "cx_0")), σ (.n (val% «main_loop4» "cx_1")), σ (.n (val% «main_loop4» "cs_0")), σ (.n (val% «main_loop4» "cs_1")), σ (.n (val% «main_loop4» "pi_0~2")), σ (.n (val% «main_loop4» "pi_0~3")),
    ex, es, ?_, hex, hes, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := load_sound hl17 hat; rwa [h16] at this
  · have := hle _ _ _ (call_of_flat hall hcx)
    simpa [hlxt, hlxs, hnx] using this
  · have := hle _ _ _ (call_of_flat hall hcs)
    simpa [isMul_sound hm31 hat, hlst, hlss, hnx, hns] using this
  · have := load_sound hl42 hat; rwa [monoIs_sound hm41 hat, hdad, hx] at this
  · have := load_sound hl43 hat; rwa [monoIs_sound hm41 hat, hdad, hx] at this
  · have := hle _ _ _ (call_of_flat hall hsd)
    simpa [monoIs_sound hm39 hat, hs0, hs1, hcar, hx] using this
  · have := load_sound hl44 hat; rwa [monoIs_sound hm47 hat, hcpi, hx] at this
  · have := load_sound hl45 hat; rwa [monoIs_sound hm48 hat, hcpi, hx] at this
  · have := load_sound hl55 hat
    rwa [isMul_sound hm56 hat, isMul_sound hm55 hat, h28, hwr, hx] at this

theorem l6_stepC {rd : Reader} {C : CallRel} (hC : Unfolds rd C) {x : E} {ps : List E}
    (h : C fn_idx% «main_loop5» (x :: ps) []) :
    (∀ N cpi s0 s1 gsq cfresh, ps = [N, cpi, s0, s1, gsq, cfresh] →
      ∃ p0 p1, KidSubC C rd s0 s1 cpi gsq cfresh x p0 p1) ∧
      (x * gen + ps.headD 0 ≠ 0 → C fn_idx% «main_loop5» (x * gen :: ps) []) := by
  have hok := l6_ok
  simp only [l6Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hshape, hlen⟩, hm0⟩, hl0⟩, hm1⟩, hl1⟩, hmf⟩, hvs⟩ := hok
  obtain ⟨σ, hx, hps, hall, hnext⟩ := loop_stepC hC l6_idx hshape h
  refine ⟨fun N cpi s0 s1 gsq cfresh hN => ?_, hnext⟩
  have hat := atoms_of_flat hall
  have hpar : (coreProgram.getD idx% «main_loop5» default).params = (List.range 7).map V.n := by
    have hs := hshape
    simp only [loopShapeF, Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [hs.1.2, hlen]
  rw [hpar, hN] at hps
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, List.tail_cons, List.cons.injEq, and_true] at hps
  obtain ⟨-, hcpi, hs0, hs1, hgsq, hcf⟩ := hps
  refine ⟨σ (.n (val% «main_loop5» "s1#1")), σ (.n (val% «main_loop5» "s1#3")), ?_, ?_, ?_⟩
  · have := load_sound hl0 hat; rwa [monoIs_sound hm0 hat, hcpi, hx] at this
  · have := load_sound hl1 hat; rwa [monoIs_sound hm1 hat, hcpi, hx] at this
  · have := call_of_flat hall hvs
    simpa [monoIs_sound hmf hat, hs0, hs1, hgsq, hcf, hx] using this

end
end LeanVM.Guest.B1.Main
