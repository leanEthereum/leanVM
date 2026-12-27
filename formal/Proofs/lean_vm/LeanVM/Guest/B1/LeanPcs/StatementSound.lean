/-
  LeanVM.Guest.B1.LeanPcs.StatementSound

  B1 for `verify_lean_pcs_statement` and `lean_pcs_claim_opening_proof`, soundly: the statement's soundness
  with its claims and opening proofs read off the frames, from its callees' roles.
-/

module

public import LeanVM.Guest.B1.LeanPcs.OpenBody
public import LeanVM.Guest.B1.LeanPcs.Roles
public import LeanVM.Guest.B1.LeanPcs.Level
public import LeanVM.Guest.B1.Digest.Range
public import LeanVM.Guest.B1.Main.Frames
import LeanVM.Guest.B1.Common.MemSize
import LeanVM.Guest.B1.LeanPcs.Walk
import LeanVM.Core.Lemmas
import LeanVM.Core.Value.Bits
import LeanVM.Core.Value.FieldBits
import Mathlib.Tactic.Ring

/-!
# `verify_lean_pcs_statement`, soundly

The statement's check is a loop of `lean_pcs_claim_opening_proof` over its claims, then `lean_pcs_statement`. Under
a call relation `C` that unfolds at a frame map `V`:

* `body_of`, `rcT_sound`, `loop_calls`: a call's body at its frame, a range check on a memory
  image, and a counted loop's calls;
* `Callees rd C V`: what the assembly takes of the functions it calls;
* `OpenSoundW rd C V`: what it takes of `lean_pcs_open` (`OpenSound.lean` proves it from `Callees`);
* `commitmentAt_of`, `claimAt_of`: the commitment and the claim the witness reads off a claim's
  record and point are the ones the record holds;
* **`claimOpeningProof_sound`**: a call of `lean_pcs_claim_opening_proof` at `hl` establishes `ClaimOpeningProofOut` of
  the claim and opening proof the witness reads off its frame (`leanPcsOpeningProofOf`);
* **`leanPcsSoundW_of`**: `LeanPcsSoundW leanPcsWitOf` from `Callees` and `OpenSoundW`.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile (Bytes Proof)
open LeanVM.Node
open LeanVM.Guest.B1.Whir (FnIs osParams)
open LeanVM.Guest.B1.Digest (MemOk rc_const)
open LeanVM.Guest.Fast (logGT)
open _root_.LeanPcs

@[expose] public section

variable {rd : Reader} {C : CallRel} {V : FrameMap}

/-! ## Bodies, range checks and loops under a frame map -/

/-- **A call's body at its frame**: its parameters are the arguments and its template holds. -/
theorem body_of (hU : UnfoldsV rd C V) {f : FnId} {ps : List Core.V} {body : List Stmt}
    {args rets : List E} (hf : FnIs f ps body) (hc : C f args rets) :
    ps.map (V f args rets) = args ∧
      Stmt.HoldsList C rd (V f args rets) body False (fun rs ↦ rs = rets) := by
  obtain ⟨fn, hfind, hps, hbody⟩ := hf
  obtain ⟨fn', hfind', hargs, hb⟩ := hU _ _ _ hc
  obtain rfl : fn' = fn := Option.some.inj (hfind'.symm.trans hfind)
  exact ⟨hps ▸ hargs, hbody ▸ hb⟩

/-- **`assert log(x) < n` on a memory image**: `x = g^e` with `e < n`. -/
theorem rcT_sound {σ : Val} (hm : MemOk rd) {x b n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 2 ^ 20)
    {next : Prop} {kret : List E → Prop} (h : Stmt.HoldsList C rd σ (rcT x b n) next kret) :
    (∃ e < n, σ (.n x) = gen ^ e) ∧ next := by
  simp only [rcT, Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨hc, hr, hnext⟩ := h
  obtain ⟨e, he, hx⟩ := rc_const hm (c := n - 1) (by omega)
    (by rw [hc, rcBound_eq_gen_pow (by omega)]) hr
  exact ⟨⟨e, by omega, hx⟩, hnext⟩

/-- A memory image a grind can run on is a memory image. -/
theorem GrindImage.memOk (h : GrindImage rd) : MemOk rd :=
  let ⟨κ, h11, h32, L, hL⟩ := h
  ⟨κ, by omega, h32, L, hL⟩

/-- Two distinct powers of `g` do not add to zero. -/
theorem gen_pow_add_ne {a b : ℕ} (ha : a < 2 ^ 64 - 1) (hb : b < 2 ^ 64 - 1) (hab : a ≠ b) :
    gen ^ a + gen ^ b ≠ 0 :=
  fun h ↦ hab (gen_pow_inj ha hb (e_add_eq_zero_iff.mp h))

/-- **A counted loop's calls**: where a call at the counter `j < m` gives `P j` and, unless
`j + 1 = m`, the call at `j + 1`, a call at `j` gives `P k` for every `j ≤ k < m`. -/
theorem loop_calls {f : FnId} {m : ℕ} {P : ℕ → Prop} {A : ℕ → List E}
    (step : ∀ j, j < m → C f (A j) [] → P j ∧ (j + 1 < m → C f (A (j + 1)) [])) :
    ∀ d j, j + d = m → 0 < d → C f (A j) [] → ∀ k, j ≤ k → k < m → P k
  | 0, _, _, hd, _, _, _, _ => absurd hd (Nat.lt_irrefl 0)
  | d + 1, j, hjd, _, hc, k, hjk, hkm => by
    obtain ⟨hp, hn⟩ := step j (by omega) hc
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact hp
    · exact loop_calls step d (j + 1) (by omega) (by omega) (hn (by omega)) k hlt hkm

/-! ## What the assembly takes of its callees -/

/-- **The callees' roles**, under a call relation `C` that unfolds at the frame map `V`:

* `claim` (`lean_pcs_claim`): for `nsel = g^i`, a size of leanPCS, on a memory image and the window
  table, there is a claim of that size whose record, point and out-of-domain point it leaves
  (`ClaimOut`);
* `statement` (`lean_pcs_statement(hl, slot, ksel)`): for `ksel = g^(k - 1)`, `1 ≤ k ≤ LEAN_PCS_MAX_CLAIMS`,
  and `k` hashes of `40` bytes at `hl`, the three cells at `slot` are the statement's;
* `tree` (`lean_pcs_tree`): a level's tree's call opens the phase the witness reads off its frame;
* `shape` (`lean_pcs_shape`): the shape record of a size. -/
structure Callees (rd : Reader) (C : CallRel) (V : FrameMap) : Prop where
  claim : ∀ nsel tabs point oodp out rets,
    C fn_idx% «lean_pcs_claim» [nsel, tabs, point, oodp, out] rets → rets = [] ∧
      ∀ i, leanPcsMinVars + i ≤ leanPcsMaxVars → nsel = gen ^ i → GrindImage rd → WinTabs rd tabs →
        ∃ claim : LeanPcs.Claim, ClaimOut rd (leanPcsMinVars + i) point oodp out claim
  statement : ∀ hl slot ksel rets, C fn_idx% «lean_pcs_statement» [hl, slot, ksel] rets → rets = [] ∧
    ∀ k, 1 ≤ k → k ≤ leanPcsMaxClaims → ksel = gen ^ (k - 1) → ∀ hashes : List Bytes,
      hashes.length = k → (∀ x ∈ hashes, x.length = 40) →
      (∀ c (hc : c < hashes.length), HashAt rd (hashPtr hl c) hashes[c]) →
      ReadsAt rd slot
        (LeanVM.Guest.Prover.cellsOfBytes
          (h40 statementTag (statementInput hashes) ++ List.replicate 8 0))
  tree : ∀ n i, 16 ≤ n → n ≤ 32 → i < levelCount n → TreeSoundW rd C V n i
  shape : ∀ i (hi : i < shapeFns.length) shape rets, C shapeFns[i] [shape] rets →
    rets = [0] ∧ ShapeAt rd shape (leanPcsMinVars + i)

/-- **What the statement's body takes of `lean_pcs_open`**: for `nsel = g^i`, a size of leanPCS, on the
tables and the claim `lean_pcs_claim` left, a call returns nothing and the whole opening runs on the
scalars and the levels' phases the witness reads off its frame. -/
def OpenSoundW (rd : Reader) (C : CallRel) (V : FrameMap) : Prop :=
  ∀ (i : ℕ) (crec point oodp tabs : E) (rets : List E), leanPcsMinVars + i ≤ leanPcsMaxVars →
    C fn_idx% «lean_pcs_open» [gen ^ i, crec, point, oodp, tabs] rets → WinTabs rd tabs →
    SplitTabs rd tabs → ∀ claim : LeanPcs.Claim, ClaimOut rd (leanPcsMinVars + i) point oodp crec claim →
      rets = [] ∧ OpenRun (leanPcsMinVars + i) claim
        (readN rd (V fn_idx% «lean_pcs_open» [gen ^ i, crec, point, oodp, tabs] [] oStream)
          (openScalars (leanPcsMinVars + i)))
        ((List.range (levelCount (leanPcsMinVars + i))).map
          (leanPcsLevelOf rd V (leanPcsMinVars + i)
            (V fn_idx% «lean_pcs_open» [gen ^ i, crec, point, oodp, tabs] []) tabs))

/-! ## The claim the witness reads -/

/-- A digest read off its five words of `K` is the digest. -/
theorem digestAtLanes_of {p : E} {d : Digest320} (h : ReadsAt rd p (digestLanes d)) :
    digestAtLanes rd p = d := by
  have hr : ∀ j (hj : j < 5), memRead rd p j = ofK (K.ofLane d[j]) := fun j hj ↦ by
    have := memRead_of_load (h j (by simpa [digestLanes] using hj))
    simpa [digestLanes] using this
  unfold digestAtLanes
  rw [hr 0 (by omega), hr 1 (by omega), hr 2 (by omega), hr 3 (by omega), hr 4 (by omega)]
  refine Vector.ext fun j hj ↦ ?_
  rcases j with _ | _ | _ | _ | _ | j
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · omega

/-- A claim record's cells, read apart: the root's lanes, the out-of-domain value, the value, the
seed's cells and the hash's lanes. -/
theorem ClaimRecAt.parts {crec : E} {c : ClaimRec} (h : ClaimRecAt rd crec c) :
    ReadsAt rd crec (digestLanes c.root) ∧ LoadHolds rd crec 5 c.oodValue ∧
      LoadHolds rd crec 6 c.value ∧ ReadsAt rd (crec * gen ^ 7) (digestEven c.seed) ∧
      ReadsAt rd (crec * gen ^ claimHashAt) (digestLanes c.hash) := by
  have hl : (digestLanes c.root).length = 5 := by simp [digestLanes]
  rw [ClaimRecAt, ClaimRec.cells, readsAt_append, readsAt_append, readsAt_append] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  simp only [List.length_append, hl, List.length_cons, List.length_nil] at h2 h3 h4
  have h20 := h2 0 (by simp)
  have h21 := h2 1 (by simp)
  rw [loadHolds_mul_gen_pow] at h20 h21
  refine ⟨h1, h20, h21, h3, ?_⟩
  have h5 : (digestEven c.seed).length = 3 := by simp [digestEven]
  rw [h5] at h4
  exact h4

/-- **The commitment the witness reads off a claim's record** is the one the record holds. -/
theorem commitmentAt_of {crec : E} {c : ClaimRec} (h : ClaimRecAt rd crec c) :
    commitmentAt rd crec = ⟨c.root, c.oodValue⟩ := by
  obtain ⟨h1, h2, -, -, -⟩ := h.parts
  rw [commitmentAt, digestAtLanes_of h1, memRead_of_load h2]

/-- **The claim the witness reads off a claim's record and point** is the one they hold. -/
theorem claimAt_of {n : ℕ} {crec point : E} {claim : LeanPcs.Claim} (hsz : claim.point.length = n)
    (h : ClaimRecAt rd crec (claimRecOf claim)) (hp : ReadsAt rd point claim.point) :
    claimAt rd n point crec = claim := by
  obtain ⟨-, -, h3, -, -⟩ := h.parts
  have hc := commitmentAt_of h
  obtain ⟨commitment, pt, v⟩ := claim
  have hlen : pt.length = n := hsz
  rw [claimAt, hc, memRead_of_load h3, LeanPcs.Claim.mk.injEq]
  refine ⟨rfl, List.ext_getElem (by simp [hlen]) fun j _ hj ↦ ?_, rfl⟩
  rw [List.getElem_map, List.getElem_range]
  exact memRead_of_load (hp j hj)

/-! ## One claim of a statement -/

/-- **`lean_pcs_claim_opening_proof` is sound, on the frames**: on a memory image and the tables, a call at
`hl` returns nothing, the hash of the claim the witness reads off its frame lies at `hl`, and that
claim's opening proof is accepted. -/
theorem claimOpeningProof_sound (hU : UnfoldsV rd C V) (hcal : Callees rd C V)
    (hopen : OpenSoundW rd C V) (hG : GrindImage rd) {hl tabs : E} {rets : List E}
    (hwt : WinTabs rd tabs) (hsp : SplitTabs rd tabs)
    (hc : C fn_idx% «lean_pcs_claim_opening_proof» [hl, tabs] rets) :
    rets = [] ∧ ClaimOpeningProofOut rd hl (leanPcsOpeningProofOf rd V hl tabs) := by
  obtain ⟨hargs, hb⟩ := body_of hU claimOpeningProof_body hc
  rw [claimOpeningProofBody, holdsList_append, holdsList_append] at hb
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil, true_and] at hb
  obtain ⟨⟨i, hi, hnsel⟩, hclaim, ld0, st0, ld1, st1, ld2, st2, ld3, st3, ld4, st4, hopenc,
    hret⟩ := rcT_sound hG.memOk (by decide) (by decide) hb
  obtain rfl : rets = [] := hret.symm
  refine ⟨rfl, ?_⟩
  unfold leanPcsOpeningProofOf
  dsimp only
  set σ := V fn_idx% «lean_pcs_claim_opening_proof» [hl, tabs] [] with hσ
  obtain ⟨e0, e1⟩ : σ coHl = hl ∧ σ coTabs = tabs := by
    simpa [osParams, List.range_succ] using hargs
  have hi' : leanPcsMinVars + i ≤ leanPcsMaxVars := by
    have : i < 17 := hi
    show 16 + i ≤ 32
    omega
  rw [e1] at hclaim hopenc
  obtain ⟨-, hcl⟩ := hcal.claim _ _ _ _ _ _ hclaim
  obtain ⟨claim, hco⟩ := hcl i hi' hnsel hG hwt
  have hnsel' : σ coNsel = gen ^ i := hnsel
  rw [hnsel] at hopenc
  obtain ⟨-, hrun⟩ := hopen i _ _ _ _ _ hi' hopenc hwt hsp claim hco
  -- the claim's hash, copied to `hl`
  obtain ⟨-, -, -, -, hhash⟩ := hco.record.parts
  have hh : ReadsAt rd hl (digestLanes (claimRecOf claim).hash) := by
    have hlen : (digestLanes (claimRecOf claim).hash).length = 5 := by
      simp [digestLanes]
    have hk : ∀ k (hk : k < 5) (w : E), LoadHolds rd (σ coCrec) (10 + k) w →
        w = (digestLanes (claimRecOf claim).hash)[k]'(by
          rw [hlen]; exact hk) := fun k hk w hw ↦ by
      have := hhash k (by rw [hlen]; exact hk)
      rw [loadHolds_mul_gen_pow] at this
      exact loadHolds_unique hw this
    intro k hk'
    rw [hlen] at hk'
    rw [← e0]
    rcases k with _ | _ | _ | _ | _ | k
    · rw [← hk 0 (by omega) _ ld0]; exact st0
    · rw [← hk 1 (by omega) _ ld1]; exact st1
    · rw [← hk 2 (by omega) _ ld2]; exact st2
    · rw [← hk 3 (by omega) _ ld3]; exact st3
    · rw [← hk 4 (by omega) _ ld4]; exact st4
    · omega
  have hout := claimOpeningProofOut_of_open hh hrun
  -- the witness's reading is this claim and this run
  have hlog : logGT (gen ^ i) leanPcsNSizes = i := logGT_gen_pow hi (by decide)
  rw [hnsel']
  generalize logGT (gen ^ i) leanPcsNSizes = m at hlog ⊢
  obtain rfl : i = m := hlog.symm
  have hcm : commitmentAt rd (σ coCrec) = claim.commitment := commitmentAt_of hco.record
  have hcla : claimAt rd (leanPcsMinVars + i) (σ coPoint) (σ coCrec) = claim :=
    claimAt_of hco.size hco.record hco.point
  rw [hcm, hcla]
  exact hout

/-! ## The statement -/

/-- The loop over a statement's claims calls `lean_pcs_claim_opening_proof` on each claim's place. -/
theorem stmtLoop_calls (hU : UnfoldsV rd C V) {m : ℕ} (hm : m < 2 ^ 32) {hl tabs : E} :
    ∀ j, j < m → C fn_idx% «verify_lean_pcs_statement_loop0» [gen ^ j, gen ^ m, hl, tabs] [] →
      ∀ k, j ≤ k → k < m → C fn_idx% «lean_pcs_claim_opening_proof» [hashPtr hl k, tabs] [] := by
  intro j hj hc
  refine loop_calls (A := fun j ↦ [gen ^ j, gen ^ m, hl, tabs])
    (P := fun k ↦ C fn_idx% «lean_pcs_claim_opening_proof» [hashPtr hl k, tabs] []) (fun j hj hc ↦ ?_)
    (m - j) j (by omega) (by omega) hc
  obtain ⟨hargs, hb⟩ := body_of hU stmtLoop_body hc
  generalize V fn_idx% «verify_lean_pcs_statement_loop0» [gen ^ j, gen ^ m, hl, tabs] [] = σ
    at hargs hb
  obtain ⟨e0, e1, e2, e3⟩ : σ s0Xc = gen ^ j ∧ σ s0Bound = gen ^ m ∧ σ s0Hl = hl ∧
      σ s0Tabs = tabs := by
    simpa [osParams, List.range_succ] using hargs
  simp only [stmtLoopBody, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons,
    List.map_nil] at hb
  obtain ⟨mP2, mP4, mP5, mPtr, hcall, cStep, mStep, aCond, cNext, mNext, -, hnext, -⟩ := hb
  refine ⟨?_, fun hlt ↦ ?_⟩
  · rw [mPtr, mP5, mP4, mP2, e0, e2, e3] at hcall
    rw [hashPtr, show gen ^ (5 * j) = gen ^ j * gen ^ j * (gen ^ j * gen ^ j) * gen ^ j by ring]
    exact hcall
  · have hne : σ s0Cond ≠ 0 := by
      rw [aCond, mStep, cStep, e0, e1, word_gen, ← pow_succ]
      exact gen_pow_add_ne (by omega) (by omega) (by omega)
    have := hnext hne
    rw [mNext, cNext, e0, e1, e2, e3, word_gen, ← pow_succ] at this
    exact this

/-- **`verify_lean_pcs_statement` is sound, its claims and opening proofs read off the frames**,
from its callees' roles and `lean_pcs_open`'s soundness on the frames. -/
theorem leanPcsSoundW_of
    (hcal : ∀ (rd : Reader) (C : CallRel) (V : FrameMap), UnfoldsV rd C V →
      CallRel.Le C (coreProgram.Rel rd) → GrindImage rd → Callees rd C V)
    (hopen : ∀ (rd : Reader) (C : CallRel) (V : FrameMap), UnfoldsV rd C V →
      CallRel.Le C (coreProgram.Rel rd) → GrindImage rd → Callees rd C V → OpenSoundW rd C V) :
    LeanPcsSoundW leanPcsWitOf := by
  intro κ L hκ rd hrd C V hU hle σ hb hpre
  obtain ⟨fn, hfind, hps, hbody⟩ := stmt_body
  obtain rfl : fn = fn% «verify_lean_pcs_statement» :=
    Option.some.inj (hfind.symm.trans (find% «verify_lean_pcs_statement»))
  rw [hbody] at hb
  rw [hps] at hpre
  obtain ⟨hwt, hsp⟩ : WinTabs rd (σ sTabs) ∧ SplitTabs rd (σ sTabs) := by
    simpa [osParams, List.range_succ, LeanPcsPre] using hpre
  -- the memory holds the window table, so it has at least `2^8` words
  have hκ8 : 8 ≤ κ := by
    subst hrd
    have hs := mem_size hκ L (p := σ sTabs) (n := 2 ^ 8) (by norm_num)
      (fun j hj ↦ ⟨_, hwt j hj⟩)
    by_contra hlt
    have : 2 ^ κ < 2 ^ 8 := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hG : GrindImage rd := ⟨κ, hκ8, hκ, L, hrd⟩
  have hC := hcal rd C V hU hle hG
  have hO := hopen rd C V hU hle hG hC
  rw [stmtBody, holdsList_append, holdsList_append] at hb
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil, true_and] at hb
  obtain ⟨⟨e, he, hlast⟩, cGen, mCount, cOne, aCond, cFrom, -, hloop, hstmt, -⟩ :=
    rcT_sound hG.memOk (by decide) (by decide) hb
  have he16 : e < 16 := he
  have hcount : σ sNClaims = gen ^ (e + 1) := by rw [mCount, cGen, hlast, word_gen, ← pow_succ]
  have hne : σ sClaimsCond ≠ 0 := by
    rw [aCond, cOne, hcount, word_one, ← pow_zero gen]
    exact gen_pow_add_ne (by omega) (by omega) (by omega)
  have hl0 := hloop hne
  rw [cFrom, hcount, word_one, ← pow_zero gen] at hl0
  have hcalls := stmtLoop_calls hU (m := e + 1) (by omega) 0 (by omega) hl0
  -- the claims the witness reads
  have hw : leanPcsWitOf rd σ V = (List.range (e + 1)).map fun c ↦
      leanPcsOpeningProofOf rd V (hashPtr (σ sHl) c) (σ sTabs) := by
    unfold leanPcsWitOf
    dsimp only
    rw [show σ sLast = gen ^ e from hlast, logGT_gen_pow he16 (by decide)]
  have hlen : (leanPcsWitOf rd σ V).length = e + 1 := by rw [hw, List.length_map, List.length_range]
  have hclaims : ∀ c (hc : c < (leanPcsWitOf rd σ V).length),
      ClaimOpeningProofOut rd (hashPtr (σ sHl) c) (leanPcsWitOf rd σ V)[c] := fun c hc ↦ by
    rw [hlen] at hc
    have := (claimOpeningProof_sound hU hC hO hG hwt hsp (hcalls c (Nat.zero_le _) hc)).2
    simpa [hw] using this
  obtain ⟨-, hst⟩ := hC.statement _ _ _ _ hstmt
  · -- the statement's cells from the claims' hashes
    set w := leanPcsWitOf rd σ V with hwd
    have hl2 : ((w.map (·.1)).map (h40 claimTag)).length = e + 1 := by
      rw [List.length_map, List.length_map, hlen]
    have hr := hst (e + 1) (by omega) (by show e + 1 ≤ 16; omega)
      (by rw [Nat.add_sub_cancel]; exact hlast) ((w.map (·.1)).map (h40 claimTag)) hl2
      (fun x hx ↦ by
        obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
        exact length_h40 _ _)
      (fun c hc' ↦ by
        have hcw : c < w.length := by rw [hlen, ← hl2]; exact hc'
        simp only [List.getElem_map]
        exact (hclaims c hcw).1)
    have h1 : 1 ≤ (w.map (·.1)).length := by rw [List.length_map, hlen]; omega
    have h16 : (w.map (·.1)).length ≤ maxClaimsPerStatement := by
      rw [List.length_map, hlen]
      show e + 1 ≤ 16
      omega
    have hstq := statement_eq h1 h16
    have hx := length_h40 statementTag (statementInput ((w.map (·.1)).map (h40 claimTag)))
    generalize h40 statementTag (statementInput ((w.map (·.1)).map (h40 claimTag))) = x
      at hr hstq hx
    refine ⟨bytesVector 40 x, hstq, ?_, fun o ho ↦ ?_⟩
    · rw [leanPcsWritten_eq, toList_bytesVector hx.ge, List.take_of_length_le hx.le]
      exact hr
    · obtain ⟨c, hcw, rfl⟩ := List.getElem_of_mem ho
      exact (hclaims c hcw).2

end
end LeanVM.Guest.B1.LeanPcs
