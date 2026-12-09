/-
  LeanVM.Guest.B1.Main.LoopsC

  `main`'s loops under a call relation that unfolds: the iterations' facts with the witness
  carrying calls (the signature checks, the child proof's check) in that relation.
-/

module

public import LeanVM.Guest.B1.Main.Loops2
public import LeanVM.Guest.B1.Main.Loop4
public import LeanVM.Guest.B1.Main.Unfolds
public import LeanVM.Guest.B1.Main.Frames
public import LeanVM.Guest.B1.Sig.XmssSig
public import LeanVM.Guest.B1.Sig.SphincsSig
public import LeanVM.Guest.B1.Main.Decoders
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.B1.Digest.Loops
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop2
import LeanVM.Guest.Data.ValNames.main_loop3
import LeanVM.Guest.Data.ValNames.main_loop4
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
`KidStepC` keep the signature checks and the child proof's check in `C`, the other calls in
`coreProgram.Rel`.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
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
hands the epilogue on, with its cells `csOf σ` and its signature at hinted values that fit. -/
theorem loop2Out_of_body {C : CallRel} {rd : Reader} {csOf : Val → List E} {Fits : Reader → Val → (Sig.XSlot → List UInt8) → Prop}
    {sigOf : Val → (Sig.XSlot → List UInt8) → LeanXmss.SignatureFields}
    (hx : Sig.verify_lean_xmss_sound_Spec l2Seg (.n (val% «main_loop2» "s3#1")) csOf Fits sigOf)
    (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30)
    {σ : Val} {args : List E} (hp : (fn% «main_loop2»).params.map σ = args)
    (hb : Stmt.HoldsList C rd σ (fn% «main_loop2»).body False (fun rs => rs = []))
    {vals : Sig.XSlot → List UInt8} (hv : Fits rd σ vals) :
    Loop2Out C rd args (csOf σ) (sigOf σ vals) := by
  have hpre : Stmt.noRetList l2Pre = true := by
    unfold l2Pre; decide +kernel
  rw [loop2_split, holdsList_append, holdsList_noRet _ hpre] at hb
  obtain ⟨h1, h2, h3⟩ := hx C rd hf hrows σ l2Post False _ hb.2
  refine ⟨σ, hp, ?_, h2, fun pk m h => h3 pk m h vals hv⟩
  rw [l2Fn, holdsList_append, holdsList_noRet _ hpre]
  exact ⟨hb.1, h1⟩

-- `l3Post` drops 539 statements, over the default depth 512.
set_option maxRecDepth 2000 in
/-- **`main_loop3`'s run gives `Loop3Out`**, from the check's statement (`l3Seg`), on a signature
check's reader with `sp_layer`'s calls in its relation: when the byte table holds, the check hands the
epilogue on, with its cells `csOf σ` and its signature at hinted values that fit. -/
theorem loop3Out_of_body {C : CallRel} {rd : Reader} {csOf : Val → List E}
    {Fits : Reader → Val → (Sig.SpSlot → List UInt8) → Prop}
    {sigOf : Val → (Sig.SpSlot → List UInt8) → Sphincs.SignatureFields}
    (hs : Sig.verify_lean_sphincs_sound_Spec l3Seg (.n (val% «main_loop3» "s3#1"))
      (.n (val% «main_loop3» "byte_bits")) csOf Fits sigOf)
    (hsr : Sig.SigReader rd) (hlay : ∀ args rets, C fn_idx% «sp_layer» args rets → Sig.spLayerR rd args rets)
    {σ : Val} {args : List E} (hp : (fn% «main_loop3»).params.map σ = args)
    (hb : Stmt.HoldsList C rd σ (fn% «main_loop3»).body False (fun rs => rs = []))
    {vals : Sig.SpSlot → List UInt8} (hv : Fits rd σ vals) :
    Loop3Out C rd args (csOf σ) (sigOf σ vals) := by
  obtain ⟨h0, hs'⟩ := l3_holds_split hb
  refine ⟨σ, hp, fun hbb => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hs C rd hsr hlay σ l3Post False _ hbb hs'
  exact ⟨l3Fn_holds h0 h1, h2, fun pk m h => h3 pk m h vals hv⟩

/-- **The callees' contracts with witness functions**, on the calls of `C`. -/
structure CalleesWC (bytecode : List K) (C : CallRel) (rd : Reader) (bb0 : E)
    (wX : List E → List E × LeanXmss.SignatureFields) (wS : List E → List E × Sphincs.SignatureFields)
    (wD : List E → List E → LeanVM.Da.MatrixWitness)
    (wV : List E → Proof) (wA : List E → BatchingHints) : Prop where
  /-- A raw leanXMSS iteration (`main_loop2`, the leanXMSS check inline): its body around the
  check, and the cells and the signature `wX args` of the check (`Loop2Out`). -/
  xmss : ∀ args, C fn_idx% «main_loop2» args [] → Loop2Out C rd args (wX args).1 (wX args).2
  /-- A raw leanSPHINCS iteration (`main_loop3`, the leanSPHINCS check inline), likewise
  (`Loop3Out`). -/
  sphincs : ∀ args, C fn_idx% «main_loop3» args [] → Loop3Out C rd args (wS args).1 (wS args).2
  /-- The DA check with the count table `bb0` (`main`'s byte table): the matrix `wD [bb0] rets`
  opens the returned claim, the root's cells and the challenge (`Da.MeaningDaVerify`). -/
  da : ∀ rets, C fn_idx% «da_verify» [bb0] rets → Da.CountWords rd bb0 →
    ∃ (root : Digest256) (z : E), (wD [bb0] rets).Opens root z ∧ rets = digestCells root ++ [z]
  /-- A child proof's check with the exponent table: the proof `wV args`. -/
  sub : ∀ pi0 pi1 s0 s1 gsq out,
    C fn_idx% «verify_sub» [pi0, pi1, s0, s1, gsq, out] [] →
    ExpTables rd gsq ∧ ExpWinTab rd gsq ∧ ExpSplitTab rd gsq →
    VerifySubOut bytecode rd [pi0, pi1, s0, s1, gsq, out] (wV [pi0, pi1, s0, s1, gsq, out])
  /-- The batching, for `n_children_g = g^m`, `1 ≤ m ≤ 16`, with the window tables at `tabs`,
  with the hints `wA args`. -/
  agg : ∀ ncg cpi cfresh ccarried dst tabs, C fn_idx% «aggregate_claims»
    [ncg, cpi, cfresh, ccarried, dst, tabs] [] → WinTabs rd tabs → ∀ m, 1 ≤ m → m ≤ 16 →
      ncg = gen ^ m →
      ∃ out : BytecodeClaim, out.bytecodePoint.length = bytecodeVars ∧ ReadsAt rd dst out.toWords ∧
        ∀ cs : List ChildClaims, cs.length = m →
          (∀ c (hc : c < cs.length), ChildWordsAt rd cpi cfresh ccarried c cs[c]) →
          Batch.batchCore cs (wA [ncg, cpi, cfresh, ccarried, dst, tabs]) = some out

/-! ## The iterations -/

/-- **A raw leanXMSS signature** at the counter `x` of `main_loop2` on `x :: ps`: a slot `s` below
the region's bound holding the mark `x`, and the check of the claim at slot `s` (`claimCells` cells a
slot) hashed the cells `cs`, `sig` verifying their claim. -/
def RawXStepC (rd : Reader) (lxs cover lxt : E) (x : E) (cs : List E)
    (sig : LeanXmss.SignatureFields) : Prop :=
  ∃ s, BelowLog lxs s ∧ LoadHolds rd cover s x ∧ Sig.XmssOut rd (lxt * gen ^ (claimCells * s)) cs sig

theorem l2Fn_params : l2Fn.params = (List.range 5).map V.n := by
  have hs := l3_ok
  simp only [l3Ok, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨hsh, hlen⟩, -⟩, -⟩, -⟩, -⟩ := hs
  simp only [loopShapeF, Bool.and_eq_true, decide_eq_true_eq] at hsh
  rw [hsh.1.2, hlen]

/-- **A run of `main_loop2` read as its meaning gives the raw leanXMSS signature's facts.** -/
theorem rawX_of_out {rd : Reader} {C : CallRel} (hm : MemOk rd) {x : E} {ps cs : List E}
    {sig : LeanXmss.SignatureFields} (hout : Loop2Out C rd (x :: ps) cs sig) :
    ∀ N lxs cover lxt, ps = [N, lxs, cover, lxt] → RawXStepC rd lxs cover lxt x cs sig := by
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
  · have h65 : σ (.n (val% «main_loop2» "s3#1")) = lxt * gen ^ (claimCells * s) := by
      rw [monoIs_sound hm14 hat, hs, hlxt, ← pow_mul, mul_comm s claimCells]
    rw [← h65]
    exact hout

/-- `main_loop2`'s iteration at `x`: its run and, while `x·g ≠ N`, the run at `x·g`. -/
theorem l3_stepC {rd : Reader} {C : CallRel}
    (hX : ∀ args, C fn_idx% «main_loop2» args [] → ∃ cs sig, Loop2Out C rd args cs sig) {x : E}
    {ps : List E} (h : C fn_idx% «main_loop2» (x :: ps) []) :
    C fn_idx% «main_loop2» (x :: ps) [] ∧
      (x * gen + ps.headD 0 ≠ 0 → C fn_idx% «main_loop2» (x * gen :: ps) []) := by
  have hok := l3_ok
  simp only [l3Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨cs, sig, σ, hp, hb, -⟩ := hX _ h
  exact ⟨h, (loop_of_body (fn := l2Fn) hok.1.1.1.1.1 hp hb).2.2.2⟩

/-- **A raw leanSPHINCS signature** at the counter `x`: a slot `s` below the region's bound
holding the mark `n_raw_x · x` (at `cover · lx_slots · g^s`), and the check of the claim at slot `s`
hashed the cells `cs`, `sig` verifying their claim. -/
def RawSStepC (rd : Reader) (lss cover lxs nrx lst x : E) (cs : List E)
    (sig : Sphincs.SignatureFields) : Prop :=
  ∃ s, BelowLog lss s ∧ LoadHolds rd (cover * (lxs * gen ^ s)) 0 (nrx * x) ∧
    Sig.SphincsOut rd (lst * gen ^ (claimCells * s)) cs sig

theorem l3Fn_params : l3Fn.params = (List.range 7).map V.n := by
  have hs := l4_ok
  simp only [l4Ok, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨hsh, hlen⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hs
  simp only [loopShapeF, Bool.and_eq_true, decide_eq_true_eq] at hsh
  rw [hsh.1.2, hlen]

/-- The byte table's parameter of `main_loop3`'s run on `x :: [N, lss, spc, nrx, lst, bb]`. -/
theorem l3_bb {σ : Val} {x N lss spc nrx lst bb : E}
    (hp : (fn% «main_loop3»).params.map σ = x :: [N, lss, spc, nrx, lst, bb]) :
    σ (.n (val% «main_loop3» "byte_bits")) = bb := by
  have e : (fn% «main_loop3»).params = l3Fn.params := rfl
  rw [e, l3Fn_params] at hp
  simp only [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons.injEq] at hp
  exact hp.2.2.2.2.2.2.1

/-- **A run of `main_loop3` read as its meaning gives the raw leanSPHINCS signature's facts**, its
region `sp_cover = cover · lx_slots`, when its byte table holds. -/
theorem rawS_of_out {rd : Reader} {C : CallRel} (hm : MemOk rd) {x : E} {cs : List E}
    {sig : Sphincs.SignatureFields} {N lss cover lxs nrx lst bb : E} (hbb : Sig.ByteBits rd bb)
    (hout : Loop3Out C rd (x :: [N, lss, cover * lxs, nrx, lst, bb]) cs sig) :
    RawSStepC rd lss cover lxs nrx lst x cs sig := by
  have hok := l4_ok
  simp only [l4Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hshape, -⟩, hrc⟩, hm13⟩, hm14⟩, hl⟩, hm17⟩ := hok
  obtain ⟨σ, hp, hout⟩ := hout
  obtain ⟨hb, hout⟩ := hout (by rw [l3_bb hp]; exact hbb)
  obtain ⟨hx, hps, hall, -⟩ := loop_of_body (fn := l3Fn) hshape hp hb
  have hat := atoms_of_flat hall
  have hps' := hps
  rw [l3Fn_params] at hps'
  simp only [List.range_succ_eq_map, List.map_cons, List.map_map, List.tail_cons,
    List.cons.injEq] at hps'
  obtain ⟨-, hlss, hspc, hnrx, hlst, -, -⟩ := hps'
  obtain ⟨s, hs, hbl⟩ := rcBound_sound hm hrc hat
  refine ⟨s, by rwa [← hlss], ?_, ?_⟩
  · have := load_sound hl hat
    rw [isMul_sound hm14 hat, isMul_sound hm13 hat, hs, hspc, hnrx, hx, mul_assoc] at this
    exact this
  · have h65 : σ (.n (val% «main_loop3» "s3#1")) = lst * gen ^ (claimCells * s) := by
      rw [monoIs_sound hm17 hat, hs, hlst, ← pow_mul, mul_comm s claimCells]
    rw [← h65]
    exact hout

/-- `main_loop3`'s iteration at `x`, its byte table holding: its run and, while `x·g ≠ N`, the run
at `x·g`. -/
theorem l4_stepC {rd : Reader} {C : CallRel}
    (hS : ∀ args, C fn_idx% «main_loop3» args [] → ∃ cs sig, Loop3Out C rd args cs sig) {x : E}
    {N lss spc nrx lst bb : E} (hbb : Sig.ByteBits rd bb)
    (h : C fn_idx% «main_loop3» (x :: [N, lss, spc, nrx, lst, bb]) []) :
    C fn_idx% «main_loop3» (x :: [N, lss, spc, nrx, lst, bb]) [] ∧
      (x * gen + N ≠ 0 → C fn_idx% «main_loop3» (x * gen :: [N, lss, spc, nrx, lst, bb]) []) := by
  have hok := l4_ok
  simp only [l4Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨cs, sig, σ, hp, hout⟩ := hS _ h
  obtain ⟨hb, -⟩ := hout (by rw [l3_bb hp]; exact hbb)
  exact ⟨h, (loop_of_body (fn := l3Fn) hok.1.1.1.1.1.1 hp hb).2.2.2⟩

/-- **Child `x`'s facts**: its base `written[x]`, its counts `g^ex`, `g^es`, its two rebuilt claim
lists' digests (the leanXMSS list in the region `cover` below `lxs`, the leanSPHINCS list in the
region `spc` below `lss`), its DA digest's cells at `da_digests · x^2`, its statement's digest at
`child_pi · x^2`, its proof's check (in `C`), and `written[x · g] = base · g^(ex + es)`. -/
def KidStepC (C : CallRel) (rd : Reader) (written lxt cover lxs lst spc lss carried dadig s0 s1
    cpi gsq cfresh x : E) : Prop :=
  ∃ (base cx0 cx1 cs0 cs1 d0 d1 p0 p1 : E) (ex es : ℕ),
    LoadHolds rd (written * x) 0 base ∧ ex < 2 ^ 32 ∧ es < 2 ^ 32 ∧
    coreProgram.Rel rd fn_idx% «child_claim_list_digest» [lxt, cover, base, lxs, gen ^ ex] [cx0, cx1] ∧
    coreProgram.Rel rd fn_idx% «child_claim_list_digest» [lst, spc, base * gen ^ ex, lss, gen ^ es]
      [cs0, cs1] ∧
    LoadHolds rd (dadig * x ^ 2) 0 d0 ∧ LoadHolds rd (dadig * x ^ 2) 1 d1 ∧
    coreProgram.Rel rd fn_idx% «statement_digest» [s0, s1, cx0, cx1, cs0, cs1, d0, d1, carried * x ^ 24]
      [p0, p1] ∧
    LoadHolds rd (cpi * x ^ 2) 0 p0 ∧ LoadHolds rd (cpi * x ^ 2) 1 p1 ∧
    C fn_idx% «verify_sub» [p0, p1, s0, s1, gsq, cfresh * x ^ 24] [] ∧
    LoadHolds rd (written * x) 1 (base * (gen ^ ex * gen ^ es))

theorem l5_stepC {rd : Reader} {C : CallRel} (hC : Unfolds rd C)
    (hle : CallRel.Le C (coreProgram.Rel rd)) (hm : MemOk rd) {x : E} {ps : List E}
    (h : C fn_idx% «main_loop4» (x :: ps) []) :
    (∀ N written lxt cover lxs lst spc lss carried dadig s0 s1 cpi gsq cfresh,
      ps = [N, written, lxt, cover, lxs, lst, spc, lss, carried, dadig, s0, s1, cpi, gsq,
        cfresh] →
      KidStepC C rd written lxt cover lxs lst spc lss carried dadig s0 s1 cpi gsq cfresh x) ∧
      (x * gen + ps.headD 0 ≠ 0 → C fn_idx% «main_loop4» (x * gen :: ps) []) := by
  have hf := l5_idx
  have hok := l5_ok
  simp only [l5Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hshape, hlen⟩, hm16⟩, hl17⟩, hg18⟩, hg19⟩, hm28⟩, hcx⟩,
    hm31⟩, hcs⟩, hm39⟩, hm41⟩, hl42⟩, hl43⟩, hsd⟩, hm47⟩, hl44⟩, hm48⟩, hl45⟩, hm54⟩, hvs⟩,
    hm55⟩, hm56⟩, hl55⟩ := hok
  obtain ⟨σ, hx, hps, hall, hnext⟩ := loop_stepC hC hf hshape h
  refine ⟨fun N written lxt cover lxs lst spc lss carried dadig s0 s1 cpi gsq cfresh hN
    => ?_, hnext⟩
  have hat := atoms_of_flat hall
  have hpar : (coreProgram.getD idx% «main_loop4» default).params = (List.range 16).map V.n := by
    have hs := hshape
    simp only [loopShapeF, Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [hs.1.2, hlen]
  rw [hpar, hN] at hps
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.cons_append, List.tail_cons, List.cons.injEq, and_true] at hps
  obtain ⟨-, hwr, hlxt, hcov, hlxs, hlst, hspc, hlss, hcar, hdad, hs0, hs1, hcpi, hgsq,
    hcf⟩ := hps
  obtain ⟨ex, hex, hnx⟩ := load_gpow hm (touch_sound hg18 hat)
  obtain ⟨es, hes, hns⟩ := load_gpow hm (touch_sound hg19 hat)
  have h16 : σ (.n (val% «main_loop4» "base~0")) = written * x := by rw [isMul_sound hm16 hat, hwr, hx]
  have h28 : σ (.n (val% «main_loop4» "nsub_g")) = gen ^ ex * gen ^ es := by rw [isMul_sound hm28 hat, hnx, hns]
  refine ⟨σ (.n (val% «main_loop4» "base")), σ (.n (val% «main_loop4» "cx_0")), σ (.n (val% «main_loop4» "cx_1")), σ (.n (val% «main_loop4» "cs_0")), σ (.n (val% «main_loop4» "cs_1")), σ (.n (val% «main_loop4» "pi_0~2")), σ (.n (val% «main_loop4» "pi_0~3")),
    σ (.n (val% «main_loop4» "pi_0")), σ (.n (val% «main_loop4» "pi_1")), ex, es, ?_, hex, hes, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := load_sound hl17 hat; rwa [h16] at this
  · have := hle _ _ _ (call_of_flat hall hcx)
    simpa [hlxt, hcov, hlxs, hnx] using this
  · have := hle _ _ _ (call_of_flat hall hcs)
    simpa [isMul_sound hm31 hat, hlst, hspc, hlss, hnx, hns] using this
  · have := load_sound hl42 hat; rwa [monoIs_sound hm41 hat, hdad, hx] at this
  · have := load_sound hl43 hat; rwa [monoIs_sound hm41 hat, hdad, hx] at this
  · have := hle _ _ _ (call_of_flat hall hsd)
    simpa [monoIs_sound hm39 hat, hs0, hs1, hcar, hx] using this
  · have := load_sound hl44 hat; rwa [monoIs_sound hm47 hat, hcpi, hx] at this
  · have := load_sound hl45 hat; rwa [monoIs_sound hm48 hat, hcpi, hx] at this
  · have := call_of_flat hall hvs
    simpa [monoIs_sound hm54 hat, hs0, hs1, hgsq, hcf, hx] using this
  · have := load_sound hl55 hat
    rwa [isMul_sound hm56 hat, isMul_sound hm55 hat, h28, hwr, hx] at this

end
end LeanVM.Guest.B1.Main
