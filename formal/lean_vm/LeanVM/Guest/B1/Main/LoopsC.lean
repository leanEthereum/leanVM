/-
  LeanVM.Guest.B1.Main.LoopsC

  `main`'s loops under a call relation that unfolds: the iterations' facts with the witness
  carrying calls (the signature checks, the child proof's check) in that relation.
-/

module

public import LeanVM.Guest.B1.Main.Loops
public import LeanVM.Guest.B1.Main.Frames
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
public import LeanVM.Guest.B1.Digest.Tails
import LeanVM.Guest.CoreRef
import LeanVM.Guest.Data.ValNames.main_loop0
import LeanVM.Guest.Data.ValNames.main_loop1
import LeanVM.Guest.Value.Bits

/-!
# `main`'s loops, under a call relation

G6's knowledge statement names the witnesses as functions of the execution's frames, so `main`'s
soundness is stated for any call relation `C` that **unfolds** (`Unfolds`: a call holds only when
the callee's body does at some valuation, its calls in `C`; `Check.RL` by `relL_iff`,
`coreProgram.Rel` by `rel_iff`) and lies below `coreProgram.Rel` (the deterministic callees'
statements then apply). `loop_stepC`, `loop_soundC`, `guard_soundC` are `loop_stepF`,
`loop_sound`, `guard_sound` under `C`; `RawXStepC`, `RawSStepC`, `KidStepC` keep the signature
checks and the child proof's check in `C`, the other calls in `coreProgram.Rel`.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Node

@[expose] public section

/-- **A call relation of the program that unfolds**: a call holds only when the callee's body
holds at some valuation of its parameters, its own calls in the same relation. -/
def Unfolds (rd : Reader) (C : CallRel) : Prop :=
  ∀ f args rets, C f args rets → ∃ (fn : Fn) (σ : Val), coreProgram.find? f = some fn ∧
    fn.params.map σ = args ∧ Stmt.HoldsList C rd σ fn.body False (fun rs => rs = rets)

/-- A call relation unfolding at a frame map unfolds. -/
theorem unfolds_of_V {rd : Reader} {C : CallRel} {V : FrameMap} (h : UnfoldsV rd C V) :
    Unfolds rd C := fun f args rets hc => by
  obtain ⟨fn, hf, hp, hb⟩ := h f args rets hc
  exact ⟨fn, V f args rets, hf, hp, hb⟩

variable {rd : Reader} {C : CallRel}

/-- `loop_sound` under `C`. -/
theorem loop_soundC {f : FnId} {ps : List E} {N : E} {m : ℕ} {B : E → Prop}
    (hm : m < ordG) (hN : N = gen ^ m)
    (hstep : ∀ x, C f (x :: ps) [] → B x ∧ (x * gen + N ≠ 0 → C f (x * gen :: ps) []))
    (h : 1 + N ≠ 0 → C f (1 :: ps) []) : ∀ j < m, B (gen ^ j) := by
  have key : ∀ t k, k + t = m → C f (gen ^ k :: ps) [] → ∀ j, k ≤ j → j < m → B (gen ^ j) := by
    intro t
    induction t with
    | zero => intro k hk _ j h1 h2; omega
    | succ t ih =>
      intro k hk hrun j h1 h2
      obtain ⟨hB, hnext⟩ := hstep _ hrun
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact hB
      · have hne : gen ^ k * gen + N ≠ 0 := by
          intro he
          rw [gen_pow_add_eq_zero_iff, hN] at he
          have := gen_pow_inj hm (by unfold ordG at hm; omega) he
          omega
        have := hnext hne
        rw [gen_pow_mul_gen] at this
        exact ih (k + 1) (by omega) this j hlt h2
  intro j hj
  have h1 := h (by rw [hN]; exact one_add_gen_pow_ne_zero (by omega) hm)
  rw [← pow_zero gen] at h1
  exact key m 0 (by omega) h1 j (Nat.zero_le j) hj

/-- `guard_sound` under `C`. -/
theorem guard_soundC {σ : Val} {P : List Stmt} {gc : V} {f : FnId} {one N : V}
    {rest : List V} (h : guardOk P gc f one N rest = true)
    (hall : ∀ s ∈ P, Stmt.Holds C rd σ s True (fun rs => rs = [])) :
    1 + σ N ≠ 0 → C f (1 :: σ N :: rest.map σ) [] := by
  simp only [guardOk, Bool.and_eq_true] at h
  obtain ⟨⟨hc, ha⟩, h1⟩ := h
  have hat := atoms_of_flat hall
  have hcall := callIf_of_flat hall hc
  split at ha
  · rename_i p q hpq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
    obtain ⟨hp1, rfl⟩ := ha
    intro hne
    have hgc : σ gc = 1 + σ q := by rw [addOf_sound hpq hat, const_sound hp1 hat, word_one]
    have := hcall.2 (by rw [hgc]; exact hne)
    rwa [List.map_cons, List.map_cons, const_sound h1 hat, word_one] at this
  · exact absurd ha (by simp)

/-- **A loop helper's body at a valuation**: its counter and other parameters, its block, and,
while `x·g ≠ N`, the call at `x·g`. -/
theorem loop_of_body {f : FnId} {fn : Fn} (hok : loopShapeF fn f = true) {x : E} {ps : List E}
    {σ : Val} (hp : fn.params.map σ = x :: ps)
    (hb : Stmt.HoldsList C rd σ fn.body False (fun rs => rs = [])) :
    σ (V.n 0) = x ∧ fn.params.tail.map σ = ps ∧
      (∀ s ∈ loopPre fn, Stmt.Holds C rd σ s True (fun rs => rs = [])) ∧
      (x * gen + ps.headD 0 ≠ 0 → C f (x * gen :: ps) []) := by
  simp only [loopShapeF, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨h2, hpar⟩, hok⟩ := hok
  unfold loopPre
  split at hok
  · rename_i pre c g args hsl
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨hgf, hlen⟩, htail⟩, hg⟩, hc⟩ := hok
    obtain ⟨hbody, hflat⟩ := splitLoopF_eq hsl
    rw [hbody] at hb
    obtain ⟨hall, -, hcall⟩ := holds_loopBodyF hflat hb
    have hat := atoms_of_flat hall
    obtain ⟨hx0, hps, hN⟩ := loop_params h2 hpar hp
    refine ⟨hx0, hps, by simpa [hsl] using hall, fun hne => ?_⟩
    split at hc
    · rename_i p q hpq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hp', rfl⟩ := hc
      have hcv : σ c = x * gen + ps.headD 0 := by
        rw [addOf_sound hpq hat, genMul_sound hp' hat, hx0, hN]
      have := hcall (by rw [hcv]; exact hne)
      have hargs := loop_args hlen h2 hg hat htail hx0 hps
      rwa [hargs, hgf] at this
    · exact absurd hc (by simp)
  · exact absurd hok (by simp)

/-- `loop_stepF` under a call relation that unfolds. -/
theorem loop_stepC (hC : Unfolds rd C) {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hok : loopShapeF fn f = true) {x : E} {ps : List E} (h : C f (x :: ps) []) :
    ∃ σ : Val, σ (V.n 0) = x ∧ fn.params.tail.map σ = ps ∧
      (∀ s ∈ loopPre fn, Stmt.Holds C rd σ s True (fun rs => rs = [])) ∧
      (x * gen + ps.headD 0 ≠ 0 → C f (x * gen :: ps) []) := by
  obtain ⟨fn', σ, hf', hp, hb⟩ := hC _ _ _ h
  rw [hf] at hf'
  cases hf'
  exact ⟨σ, loop_of_body hok hp hb⟩

/-- **`loop_stepF` at the frame map's valuation** `Vm f (x :: ps) []`. -/
theorem loop_stepV {Vm : FrameMap} (hVm : UnfoldsV rd C Vm) {f : FnId} {fn : Fn}
    (hf : coreProgram.find? f = some fn) (hok : loopShapeF fn f = true) {x : E} {ps : List E}
    (h : C f (x :: ps) []) :
    Vm f (x :: ps) [] (V.n 0) = x ∧ fn.params.tail.map (Vm f (x :: ps) []) = ps ∧
      (∀ s ∈ loopPre fn, Stmt.Holds C rd (Vm f (x :: ps) []) s True (fun rs => rs = [])) ∧
      (x * gen + ps.headD 0 ≠ 0 → C f (x * gen :: ps) []) := by
  obtain ⟨fn', hf', hp, hb⟩ := hVm _ _ _ h
  rw [hf] at hf'
  cases hf'
  exact loop_of_body hok hp hb

/-- **The body of a called function at the frame map's valuation.** -/
theorem body_ofV {Vm : FrameMap} (hVm : UnfoldsV rd C Vm) {f : FnId} {fn : Fn}
    (hf : coreProgram.find? f = some fn) {args rets : List E} (h : C f args rets) :
    fn.params.map (Vm f args rets) = args ∧
      Stmt.HoldsList C rd (Vm f args rets) fn.body False (fun rs => rs = rets) := by
  obtain ⟨fn', hf', hp, hb⟩ := hVm _ _ _ h
  rw [hf] at hf'
  cases hf'
  exact ⟨hp, hb⟩

/-! ## The duplicate slots -/

/-- **`main_loop0` and `main_loop1`'s body** (`f` naming it), by evaluation: a loop helper of five
parameters, its slot `dup = table · (n_g · x)^6`, and that slot's tail cells rebuilt from the byte
table at parameter `4` (`claim_tails`, `Digest.tailsOk`). -/
def dupOk (fn : Fn) (f : FnId) : Bool :=
  loopShapeF fn f && decide (fn.params.length = 5) &&
    (monoOf (atomsIn (loopPre fn)) 40 (.n (val% «main_loop0» «main_loop1» "dup"))).isPerm
      (.n 2 :: List.replicate 6 (.n 3) ++ List.replicate 6 (.n 0)) &&
    tailsOk (atomsIn (loopPre fn)) (.n 4) (.n (val% «main_loop0» «main_loop1» "dup"))
      (val% «main_loop0» «main_loop1» "marks[0]@1") 1

theorem dup0_ok : dupOk (coreProgram.getD idx% «main_loop0» default) fn_idx% «main_loop0» = true := by
  decide +kernel

theorem dup1_ok : dupOk (coreProgram.getD idx% «main_loop1» default) fn_idx% «main_loop1» = true := by
  decide +kernel

/-- **A duplicate slot's tail cells**: at the counter `x` of the loop on `[N, table, n_g, bb]`, with
the byte table at `bb`, the slot `table · (n_g · x)^6` holds canonical tail cells. -/
def DupStepC (rd : Reader) (tbl ng bb x : E) : Prop :=
  Sig.ByteBits rd bb → Sig.ClaimTailsAt rd (tbl * (ng * x) ^ 6)

/-- The duplicate slots' loop's iteration at `x`: its slot's tails and, while `x·g ≠ N`, the run
at `x·g`. -/
theorem dup_stepC (hC : Unfolds rd C) (hm : MemOk rd) {f : FnId} {j : ℕ}
    (hf : coreProgram.find? f = some (coreProgram.getD j default))
    (hok : dupOk (coreProgram.getD j default) f = true) {x : E} {ps : List E}
    (h : C f (x :: ps) []) :
    (∀ N tbl ng bb, ps = [N, tbl, ng, bb] → DupStepC rd tbl ng bb x) ∧
      (x * gen + ps.headD 0 ≠ 0 → C f (x * gen :: ps) []) := by
  simp only [dupOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hshape, hlen⟩, hmono⟩, htails⟩ := hok
  obtain ⟨σ, hx, hps, hall, hnext⟩ := loop_stepC hC hf hshape h
  refine ⟨fun N tbl ng bb hN hbb => ?_, hnext⟩
  have hat := atoms_of_flat hall
  have hpar : (coreProgram.getD j default).params = [.n 0, .n 1, .n 2, .n 3, .n 4] := by
    have hs := hshape
    simp only [loopShapeF, Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [hs.1.2, hlen]; rfl
  rw [hpar, hN] at hps
  simp only [List.tail_cons, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hps
  obtain ⟨-, htbl, hng, hbb'⟩ := hps
  have hdup : σ (.n (val% «main_loop0» «main_loop1» "dup")) = tbl * (ng * x) ^ 6 := by
    rw [mono_sound hat 40, (List.isPerm_iff.mp hmono).map σ |>.prod_eq]
    simp only [List.map_cons, List.map_append, List.map_replicate, List.prod_cons, List.prod_append,
      List.prod_replicate, htbl, hng, hx, mul_pow, mul_assoc]
  have := tailsOk_sound hm hat (by rw [hbb']; exact hbb) htails 0 (by norm_num)
  rwa [Nat.mul_zero, pow_zero, mul_one, hdup] at this

/-! ## The callees' contracts -/

theorem find_loop2 : coreProgram.find? fn_idx% «main_loop2» = some fn% «main_loop2» :=
  coreProgram_find?_at (j := idx% «main_loop2») rfl

/-- `main_loop2`'s signer, the leanXMSS check's (`Sig.lxSignerV`). -/
theorem xSigner_eq : Sig.lxSignerV = val% «main_loop2» "s3#3" := by decide

/-- **`main_loop2`'s run gives `Loop2Out`**, from the check's statement
(`Sig.verify_lean_xmss_sound_Spec`): its body is the prelude, the check, the epilogue; the
prelude's atoms hold first, the check hands the epilogue on. -/
theorem loop2Out_of_body {sigOf : Val → LeanXmss.SignatureFields}
    (hx : ∀ (C : CallRel) (rd : Reader) (σ : Val) (rest : List Stmt) (next : Prop)
      (kret : List E → Prop), Stmt.HoldsList C rd σ (Sig.xSeg ++ rest) next kret →
        Stmt.HoldsList C rd σ rest next kret ∧
          (Sig.ClaimTailsAt rd (σ (.n Sig.lxSignerV)) → Sig.XmssOut rd (σ (.n Sig.lxSignerV)) (sigOf σ)))
    {σ : Val} {args : List E} (hp : (fn% «main_loop2»).params.map σ = args)
    (hb : Stmt.HoldsList C rd σ (fn% «main_loop2»).body False (fun rs => rs = [])) :
    Loop2Out C rd args (sigOf σ) := by
  have hpre : Stmt.noRetList l2Pre = true := by
    unfold l2Pre; decide +kernel
  have hb0 := hb
  rw [loop2_split, holdsList_append, holdsList_noRet _ hpre] at hb
  obtain ⟨h1, h2⟩ := hx C rd σ l2Post False _ hb.2
  refine ⟨σ, hp, hb0, ?_, h2⟩
  rw [l2Cut_eq, holdsList_append, holdsList_noRet _ hpre]
  exact ⟨hb.1, h1⟩

/-- **The callees' contracts with witness functions**, on the calls of `C`. -/
structure CalleesWC (bytecode : List K) (C : CallRel) (rd : Reader) (bb0 : E)
    (wX : List E → LeanXmss.SignatureFields) (wS : E → Sphincs.SignatureFields)
    (wD : List E → List E → LeanVM.Da.MatrixWitness)
    (wV : List E → Proof) (wA : List E → BatchingHints) : Prop where
  /-- A raw leanXMSS iteration (`main_loop2`, the leanXMSS check inline): its body around the
  segment, and the signature `wX args` verifying the claim at its signer (`Loop2Out`). -/
  xmss : ∀ args, C fn_idx% «main_loop2» args [] → Loop2Out C rd args (wX args)
  /-- A leanSPHINCS check with the byte table `bb0` (`main`'s): the signature `wS p` verifies the
  claim at `p`, its tail cells canonical. -/
  sphincs : ∀ p, C fn_idx% «verify_sig_lean_sphincs» [p, bb0] [] →
    Sig.ByteBits rd bb0 → Sig.ClaimTailsAt rd p → Sig.SphincsOut rd p (wS p)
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
the region's bound holding the mark `x`, and the signature `sig` verifies the claim at slot `s`. -/
def RawXStepC (rd : Reader) (lxs cover lxt : E) (x : E) (sig : LeanXmss.SignatureFields) : Prop :=
  ∃ s, BelowLog lxs s ∧ LoadHolds rd cover s x ∧
    (Sig.ClaimTailsAt rd (lxt * gen ^ (6 * s)) → Sig.XmssOut rd (lxt * gen ^ (6 * s)) sig)

theorem l2Fn_params : l2Fn.params = (List.range 5).map V.n := by
  have hs := l3_ok
  simp only [l3Ok, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨hsh, hlen⟩, -⟩, -⟩, -⟩, -⟩ := hs
  simp only [loopShapeF, Bool.and_eq_true, decide_eq_true_eq] at hsh
  rw [hsh.1.2, hlen]

/-- **A run of `main_loop2` read as its meaning gives the raw leanXMSS signature's facts.** -/
theorem rawX_of_out {rd : Reader} {C : CallRel} (hm : MemOk rd) {x : E} {ps : List E}
    {sig : LeanXmss.SignatureFields} (hout : Loop2Out C rd (x :: ps) sig) :
    ∀ N lxs cover lxt, ps = [N, lxs, cover, lxt] → RawXStepC rd lxs cover lxt x sig := by
  have hok := l3_ok
  simp only [l3Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hshape, -⟩, hrc⟩, hm11⟩, hl⟩, hm14⟩ := hok
  obtain ⟨σ, hp, -, hb, hout⟩ := hout
  rw [l2Cut_eq] at hb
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
  · have h65 : σ (.n (val% «main_loop2» "s3#3")) = lxt * gen ^ (6 * s) := by
      rw [monoIs_sound hm14 hat, hs, hlxt, ← pow_mul, mul_comm s 6]
    rw [← h65]
    exact hout

/-- `main_loop2`'s iteration at `x`: its run and, while `x·g ≠ N`, the run at `x·g`. -/
theorem l3_stepC {rd : Reader} {C : CallRel}
    (hX : ∀ args, C fn_idx% «main_loop2» args [] → ∃ sig, Loop2Out C rd args sig) {x : E} {ps : List
        E}
    (h : C fn_idx% «main_loop2» (x :: ps) []) :
    C fn_idx% «main_loop2» (x :: ps) [] ∧ (x * gen + ps.headD 0 ≠ 0 → C fn_idx% «main_loop2» (x * gen
        :: ps) []) := by
  have hok := l3_ok
  simp only [l3Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨σ, hp, -, hb, -⟩ := (hX _ h).choose_spec
  rw [l2Cut_eq] at hb
  exact ⟨h, (loop_of_body (fn := l2Fn) hok.1.1.1.1.1 hp hb).2.2.2⟩

/-- **A raw leanSPHINCS signature** at the counter `x`: a slot `s` below the region's bound
holding the mark `n_raw_x · x` (at `cover · lx_slots · g^s`), and the signature check of the
claim at slot `s`. -/
def RawSStepC (C : CallRel) (rd : Reader) (lss cover lxs nrx lst bb x : E) : Prop :=
  ∃ s, BelowLog lss s ∧ LoadHolds rd (cover * (lxs * gen ^ s)) 0 (nrx * x) ∧
    C fn_idx% «verify_sig_lean_sphincs» [lst * gen ^ (6 * s), bb] []

/-- `main_loop3`'s iteration on `[N, lss, sp_cover, nrx, lst, bb]`, its region
`sp_cover = cover · lx_slots`. -/
theorem l4_stepC {rd : Reader} {C : CallRel} (hC : Unfolds rd C) (hm : MemOk rd) {x : E} {ps : List E}
    (h : C fn_idx% «main_loop3» (x :: ps) []) :
    (∀ N lss cover lxs nrx lst bb, ps = [N, lss, cover * lxs, nrx, lst, bb] →
      RawSStepC C rd lss cover lxs nrx lst bb x) ∧
      (x * gen + ps.headD 0 ≠ 0 → C fn_idx% «main_loop3» (x * gen :: ps) []) := by
  have hf := l4_idx
  have hok := l4_ok
  simp only [l4Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hshape, hlen⟩, hrc⟩, hm13⟩, hm14⟩, hl⟩, hm17⟩, hcall⟩ := hok
  obtain ⟨σ, hx, hps, hall, hnext⟩ := loop_stepC hC hf hshape h
  refine ⟨fun N lss cover lxs nrx lst bb hN => ?_, hnext⟩
  have hat := atoms_of_flat hall
  have hpar : (coreProgram.getD idx% «main_loop3» default).params =
      [V.n (val% «main_loop3» "xj"), V.n (val% «main_loop3» "bound"), V.n (val% «main_loop3» "lean_sphincs_slots_g"), V.n (val% «main_loop3» "sp_cover"), V.n (val% «main_loop3» "n_raw_x_g"), V.n (val% «main_loop3» "lean_sphincs_table"), V.n (val% «main_loop3» "byte_bits")] := by
    have hs := hshape
    simp only [loopShapeF, Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [hs.1.2, hlen]; rfl
  rw [hpar, hN] at hps
  simp only [List.tail_cons, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hps
  obtain ⟨-, hlss, hspc, hnrx, hlst, hbb⟩ := hps
  obtain ⟨s, hs, hbl⟩ := rcBound_sound hm hrc hat
  refine ⟨s, by rwa [← hlss], ?_, ?_⟩
  · have := load_sound hl hat
    rw [isMul_sound hm14 hat, isMul_sound hm13 hat, hs, hspc, hnrx, hx, mul_assoc] at this
    exact this
  · have := call_of_flat hall hcall
    rwa [List.map_cons, List.map_cons, List.map_nil, monoIs_sound hm17 hat, hs, hlst, hbb,
      ← pow_mul, mul_comm s 6] at this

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
