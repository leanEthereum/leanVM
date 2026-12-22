/-
  LeanVM.Guest.B1.Pcs.StatementSound

  B1 for `verify_lean_pcs_statement` and `pcs_claim_opening`, soundly: the statement's soundness
  with its claims and openings read off the frames, from its callees' roles.
-/

module

public import LeanVM.Guest.B1.Pcs.OpenBody
public import LeanVM.Guest.B1.Pcs.Roles
public import LeanVM.Guest.B1.Pcs.Level
public import LeanVM.Guest.B1.Digest.Range
public import LeanVM.Guest.B1.Main.Frames
import LeanVM.Guest.B1.Common.MemSize
import LeanVM.Guest.B1.Pcs.Walk
import LeanVM.Guest.CoreLemmas
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_lean_pcs_statement»
import LeanVM.Guest.Data.ValNames.«pcs_claim_opening»
import LeanVM.Guest.Data.ValNames.«pcs_open»
import Mathlib.Tactic.Ring

/-!
# `verify_lean_pcs_statement`, soundly

The statement's check is a loop of `pcs_claim_opening` over its claims, then `pcs_statement`. Under
a call relation `C` that unfolds at a frame map `V`:

* `body_of`, `rcT_sound`, `loop_calls`: a call's body at its frame, a range check on a memory
  image, and a counted loop's calls;
* `Callees rd C V`: what the assembly takes of the other packages' functions it calls;
* `OpenSoundW rd C V`: what it takes of `pcs_open` (`OpenSound.lean` proves it from `Callees`);
* `commitmentAt_of`, `claimAt_of`: the commitment and the claim the witness reads off a claim's
  record and point are the ones the record holds;
* **`claimOpening_sound`**: a call of `pcs_claim_opening` at `hl` establishes `ClaimOpeningOut` of
  the claim and opening the witness reads off its frame (`pcsOpeningOf`);
* **`pcsSoundW_of`**: `PcsSoundW pcsWitOf` from `Callees` and `OpenSoundW`.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile (Bytes Proof)
open LeanVM.Node
open LeanVM.Guest.B1.Whir (FnIs osParams)
open LeanVM.Guest.B1.Digest (MemOk rc_const)
open LeanVM.Guest.Fast (logGT)
open LeanPcs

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

/-- The bound of `assert log(x) < n` is `g^(n - 1)`. -/
theorem rcBound_eq_gen_pow {n : ℕ} (hn : n - 1 < 2 ^ 20) : rcBound n = gen ^ (n - 1) := by
  rw [rcBound, word_eOfNat, eOfNat_eq_ofLimbs, Pow.ofBits_gpowM hn, ← ofK_eq_ofLimbs,
    gen_pow_eq_ofK]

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

* `claim` (`pcs_claim`): for `nsel = g^i`, a size of leanPCS, on a memory image and the window
  table, there are a commitment and a claim of that size whose record, point and out-of-domain
  point it leaves (`ClaimOut`);
* `statement` (`pcs_statement(hl, slot, ksel)`): for `ksel = g^(k - 1)`, `1 ≤ k ≤ PCS_MAX_CLAIMS`,
  and `k` hashes of `40` bytes at `hl`, the three cells at `slot` are the statement's;
* `tree` (`pcs_tree`): a level's tree's call opens the phase the witness reads off its frame;
* `shape` (`pcs_shape`): the shape record of a size. -/
structure Callees (rd : Reader) (C : CallRel) (V : FrameMap) : Prop where
  claim : ∀ nsel tabs point oodp out rets,
    C fn_idx% «pcs_claim» [nsel, tabs, point, oodp, out] rets → rets = [] ∧
      ∀ i, pcsMinVars + i ≤ pcsMaxVars → nsel = gen ^ i → GrindImage rd → WinTabs rd tabs →
        ∃ (commitment : Commitment) (claim : PcsClaim (pcsMinVars + i)),
          ClaimOut rd (pcsMinVars + i) point oodp out commitment claim
  statement : ∀ hl slot ksel rets, C fn_idx% «pcs_statement» [hl, slot, ksel] rets → rets = [] ∧
    ∀ k, 1 ≤ k → k ≤ pcsMaxClaims → ksel = gen ^ (k - 1) → ∀ hashes : List Bytes,
      hashes.length = k → (∀ x ∈ hashes, x.length = 40) →
      (∀ c (hc : c < hashes.length), HashAt rd (hashPtr hl c) hashes[c]) →
      ReadsAt rd slot
        (LeanVM.Guest.Prover.cellsOfBytes (h40 statementTag hashes.flatten ++ List.replicate 8 0))
  tree : ∀ n i, 16 ≤ n → n ≤ 32 → i < levelCount n → TreeSoundW rd C V n i
  shape : ∀ i (hi : i < shapeFns.length) shape rets, C shapeFns[i] [shape] rets →
    rets = [0] ∧ ShapeAt rd shape (pcsMinVars + i)

/-- **What the statement's body takes of `pcs_open`**: for `nsel = g^i`, a size of leanPCS, on the
tables and the claim `pcs_claim` left, a call returns nothing and the whole opening runs on the
scalars and the levels' phases the witness reads off its frame. -/
def OpenSoundW (rd : Reader) (C : CallRel) (V : FrameMap) : Prop :=
  ∀ (i : ℕ) (crec point oodp tabs : E) (rets : List E), pcsMinVars + i ≤ pcsMaxVars →
    C fn_idx% «pcs_open» [gen ^ i, crec, point, oodp, tabs] rets → WinTabs rd tabs →
    SplitTabs rd tabs → ∀ (commitment : Commitment) (claim : PcsClaim (pcsMinVars + i)),
      ClaimOut rd (pcsMinVars + i) point oodp crec commitment claim →
      rets = [] ∧ OpenRun (pcsMinVars + i) commitment claim
        (readN rd (V fn_idx% «pcs_open» [gen ^ i, crec, point, oodp, tabs] []
          (.n (val% «pcs_open» "stream"))) (openScalars (pcsMinVars + i)))
        ((List.range (levelCount (pcsMinVars + i))).map
          (pcsLevelOf rd V (pcsMinVars + i)
            (V fn_idx% «pcs_open» [gen ^ i, crec, point, oodp, tabs] []) tabs))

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
theorem claimAt_of {n : ℕ} {crec point : E} {c : ClaimRec} (h : ClaimRecAt rd crec c)
    {claim : PcsClaim n} (hp : ReadsAt rd point claim.point.toList) (hv : c.value = claim.value) :
    claimAt rd n point crec = claim := by
  obtain ⟨-, -, h3, -, -⟩ := h.parts
  obtain ⟨pt, v⟩ := claim
  rw [claimAt, memRead_of_load h3, hv]
  congr 1
  refine Vector.ext fun j hj ↦ ?_
  rw [Vector.getElem_ofFn]
  have := memRead_of_load (hp j (by simpa using hj))
  simpa using this

/-! ## One claim of a statement -/

/-- **`pcs_claim_opening` is sound, on the frames**: on a memory image and the tables, a call at
`hl` returns nothing, the hash of the claim the witness reads off its frame lies at `hl`, and that
claim's opening is accepted. -/
theorem claimOpening_sound (hU : UnfoldsV rd C V) (hcal : Callees rd C V)
    (hopen : OpenSoundW rd C V) (hG : GrindImage rd) {hl tabs : E} {rets : List E}
    (hwt : WinTabs rd tabs) (hsp : SplitTabs rd tabs)
    (hc : C fn_idx% «pcs_claim_opening» [hl, tabs] rets) :
    rets = [] ∧ ClaimOpeningOut rd hl (pcsOpeningOf rd V hl tabs) := by
  obtain ⟨hargs, hb⟩ := body_of hU claimOpening_body hc
  rw [claimOpeningBody, holdsList_append, holdsList_append] at hb
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil, true_and] at hb
  obtain ⟨⟨i, hi, hnsel⟩, hclaim, l10, s10, l11, s11, l12, s12, l13, s13, l14, s14, hopenc,
    hret⟩ := rcT_sound hG.memOk (by decide) (by decide) hb
  obtain rfl : rets = [] := hret.symm
  refine ⟨rfl, ?_⟩
  unfold pcsOpeningOf
  dsimp only
  set σ := V fn_idx% «pcs_claim_opening» [hl, tabs] [] with hσ
  obtain ⟨e0, e1⟩ : σ (.n 0) = hl ∧ σ (.n 1) = tabs := by
    simpa [osParams, List.range_succ] using hargs
  have hi' : pcsMinVars + i ≤ pcsMaxVars := by
    have : i < 17 := hi
    show 16 + i ≤ 32
    omega
  rw [e1] at hclaim hopenc
  obtain ⟨-, hcl⟩ := hcal.claim _ _ _ _ _ _ hclaim
  obtain ⟨commitment, claim, hco⟩ := hcl i hi' hnsel hG hwt
  have hnsel' : σ (.n (val% «pcs_claim_opening» "nsel")) = gen ^ i := hnsel
  rw [hnsel] at hopenc
  obtain ⟨-, hrun⟩ := hopen i _ _ _ _ _ hi' hopenc hwt hsp commitment claim hco
  -- the claim's hash, copied to `hl`
  obtain ⟨-, -, -, -, hhash⟩ := hco.record.parts
  have hh : ReadsAt rd hl (digestLanes (claimRecOf (pcsMinVars + i) commitment claim).hash) := by
    have hlen : (digestLanes (claimRecOf (pcsMinVars + i) commitment claim).hash).length = 5 := by
      simp [digestLanes]
    have hk : ∀ k (hk : k < 5) (w : E), LoadHolds rd (σ (.n 9)) (10 + k) w →
        w = (digestLanes (claimRecOf (pcsMinVars + i) commitment claim).hash)[k]'(by
          rw [hlen]; exact hk) := fun k hk w hw ↦ by
      have := hhash k (by rw [hlen]; exact hk)
      rw [loadHolds_mul_gen_pow] at this
      exact loadHolds_unique hw this
    intro k hk'
    rw [hlen] at hk'
    rw [← e0]
    rcases k with _ | _ | _ | _ | _ | k
    · rw [← hk 0 (by omega) _ l10]; exact s10
    · rw [← hk 1 (by omega) _ l11]; exact s11
    · rw [← hk 2 (by omega) _ l12]; exact s12
    · rw [← hk 3 (by omega) _ l13]; exact s13
    · rw [← hk 4 (by omega) _ l14]; exact s14
    · omega
  have hout := claimOpeningOut_of_open hh hrun
  -- the witness's reading is this claim and this run
  have hlog : logGT (gen ^ i) pcsNSizes = i := logGT_gen_pow hi (by decide)
  rw [hnsel']
  generalize logGT (gen ^ i) pcsNSizes = m at hlog ⊢
  obtain rfl : i = m := hlog.symm
  have hcm : commitmentAt rd (σ (.n (val% «pcs_claim_opening» "crec"))) = commitment :=
    commitmentAt_of hco.record
  have hcla : claimAt rd (pcsMinVars + i) (σ (.n (val% «pcs_claim_opening» "point")))
      (σ (.n (val% «pcs_claim_opening» "crec"))) = claim :=
    claimAt_of hco.record hco.point rfl
  rw [hcm, hcla]
  exact hout

/-! ## The statement -/

/-- The loop over a statement's claims calls `pcs_claim_opening` on each claim's place. -/
theorem stmtLoop_calls (hU : UnfoldsV rd C V) {m : ℕ} (hm : m < 2 ^ 32) {hl tabs : E} :
    ∀ j, j < m → C fn_idx% «verify_lean_pcs_statement_loop0» [gen ^ j, gen ^ m, hl, tabs] [] →
      ∀ k, j ≤ k → k < m → C fn_idx% «pcs_claim_opening» [hashPtr hl k, tabs] [] := by
  intro j hj hc
  refine loop_calls (A := fun j ↦ [gen ^ j, gen ^ m, hl, tabs])
    (P := fun k ↦ C fn_idx% «pcs_claim_opening» [hashPtr hl k, tabs] []) (fun j hj hc ↦ ?_)
    (m - j) j (by omega) (by omega) hc
  obtain ⟨hargs, hb⟩ := body_of hU stmtLoop_body hc
  generalize V fn_idx% «verify_lean_pcs_statement_loop0» [gen ^ j, gen ^ m, hl, tabs] [] = σ
    at hargs hb
  obtain ⟨e0, e1, e2, e3⟩ : σ (.n 0) = gen ^ j ∧ σ (.n 1) = gen ^ m ∧ σ (.n 2) = hl ∧
      σ (.n 3) = tabs := by
    simpa [osParams, List.range_succ] using hargs
  simp only [stmtLoopBody, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons,
    List.map_nil] at hb
  obtain ⟨m4, m5, m6, m7, hcall, c8, m9, a10, c11, m12, -, hnext, -⟩ := hb
  refine ⟨?_, fun hlt ↦ ?_⟩
  · rw [m7, m6, m5, m4, e0, e2, e3] at hcall
    rw [hashPtr, show gen ^ (5 * j) = gen ^ j * gen ^ j * (gen ^ j * gen ^ j) * gen ^ j by ring]
    exact hcall
  · have hne : σ (.n 10) ≠ 0 := by
      rw [a10, m9, c8, e0, e1, word_gen, ← pow_succ]
      exact gen_pow_add_ne (by omega) (by omega) (by omega)
    have := hnext hne
    rw [m12, c11, e0, e1, e2, e3, word_gen, ← pow_succ] at this
    exact this

/-- **`verify_lean_pcs_statement` is sound, its claims and openings read off the frames**, from its
callees' roles and `pcs_open`'s soundness on the frames. -/
theorem pcsSoundW_of
    (hcal : ∀ (rd : Reader) (C : CallRel) (V : FrameMap), UnfoldsV rd C V →
      CallRel.Le C (coreProgram.Rel rd) → GrindImage rd → Callees rd C V)
    (hopen : ∀ (rd : Reader) (C : CallRel) (V : FrameMap), UnfoldsV rd C V →
      CallRel.Le C (coreProgram.Rel rd) → GrindImage rd → Callees rd C V → OpenSoundW rd C V) :
    PcsSoundW pcsWitOf := by
  intro κ L hκ rd hrd C V hU hle σ rets hb hpre
  obtain ⟨fn, hfind, hps, hbody⟩ := stmt_body
  obtain rfl : fn = fn% «verify_lean_pcs_statement» :=
    Option.some.inj (hfind.symm.trans (find% «verify_lean_pcs_statement»))
  rw [hbody] at hb
  rw [hps] at hpre
  obtain ⟨hwt, hsp⟩ : WinTabs rd (σ (.n 1)) ∧ SplitTabs rd (σ (.n 1)) := by
    simpa [osParams, List.range_succ, PcsPre] using hpre
  -- the memory holds the window table, so it has at least `2^11` words
  have hκ11 : 11 ≤ κ := by
    subst hrd
    have hs := mem_size hκ L (p := σ (.n 1)) (n := 2 ^ 11) (by norm_num)
      (fun j hj ↦ ⟨_, hwt j hj⟩)
    by_contra hlt
    have : 2 ^ κ < 2 ^ 11 := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hG : GrindImage rd := ⟨κ, hκ11, hκ, L, hrd⟩
  have hC := hcal rd C V hU hle hG
  have hO := hopen rd C V hU hle hG hC
  rw [stmtBody, holdsList_append, holdsList_append] at hb
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil, true_and] at hb
  obtain ⟨⟨e, he, hlast⟩, c8, m9, c10, a11, c12, -, hloop, hstmt, hcopy, hret⟩ :=
    rcT_sound hG.memOk (by decide) (by decide) hb
  have he16 : e < 16 := he
  have h9 : σ (.n 9) = gen ^ (e + 1) := by rw [m9, c8, hlast, word_gen, ← pow_succ]
  have hne : σ (.n 11) ≠ 0 := by
    rw [a11, c10, h9, word_one, ← pow_zero gen]
    exact gen_pow_add_ne (by omega) (by omega) (by omega)
  have hl0 := hloop hne
  rw [c12, h9, word_one, ← pow_zero gen] at hl0
  have hcalls := stmtLoop_calls hU (m := e + 1) (by omega) 0 (by omega) hl0
  -- the claims the witness reads
  have hw : pcsWitOf rd σ V = (List.range (e + 1)).map fun c ↦
      pcsOpeningOf rd V (hashPtr (σ (.n 7)) c) (σ (.n 1)) := by
    unfold pcsWitOf
    dsimp only
    rw [show σ (.n (val% «verify_lean_pcs_statement» "last")) = gen ^ e from hlast,
      logGT_gen_pow he16 (by decide)]
  have hlen : (pcsWitOf rd σ V).length = e + 1 := by rw [hw, List.length_map, List.length_range]
  have hclaims : ∀ c (hc : c < (pcsWitOf rd σ V).length),
      ClaimOpeningOut rd (hashPtr (σ (.n 7)) c) (pcsWitOf rd σ V)[c] := fun c hc ↦ by
    rw [hlen] at hc
    have := (claimOpening_sound hU hC hO hG hwt hsp (hcalls c (Nat.zero_le _) hc)).2
    simpa [hw] using this
  obtain ⟨-, hst⟩ := hC.statement _ _ _ _ hstmt
  refine ⟨?_, ?_⟩
  · rw [← hret, pcsRets, hlen, hcopy, h9]
  · -- the statement's cells from the claims' hashes
    set w := pcsWitOf rd σ V with hwd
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
    have hx := length_h40 statementTag ((w.map (·.1)).map (h40 claimTag)).flatten
    generalize h40 statementTag ((w.map (·.1)).map (h40 claimTag)).flatten = x at hr hstq hx
    refine ⟨bytesVector 40 x, hstq, ?_, fun o ho ↦ ?_⟩
    · rw [LeanVM.Guest.Prover.pcsStatementCells, pcsStatementBytes, toList_bytesVector hx.ge,
        List.take_of_length_le hx.le]
      exact hr
    · obtain ⟨c, hcw, rfl⟩ := List.getElem_of_mem ho
      exact (hclaims c hcw).2

end
end LeanVM.Guest.B1.Pcs
