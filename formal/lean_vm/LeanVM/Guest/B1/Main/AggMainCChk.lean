/-
  LeanVM.Guest.B1.Main.AggMainCChk

  `aggregate_claims`' body, evaluated (by kernel evaluation), for its completeness.
-/

module

public import LeanVM.Guest.B1.Main.AggBody
public import LeanVM.Guest.B1.Bits.GrindFwd
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.aggregate_claims
public import LeanVM.Guest.B1.Main.AggCLib
public import LeanVM.Guest.Batch.Def
public import LeanVM.Guest.B1.Fwd.Canon
public import LeanVM.Guest.B1.Main.Interface
import LeanVM.Guest.B1.Main.Aggregate

/-!
# Honest values, step by step

`absSt_succ`: the next absorbing row's sponge absorbs the child's words as `aggregate_claims_loop0`
reads them; `absSt_pend`: four scalars wait on every row; `absSt_last`: the last row's sponge is the
batching's. `claimAt_succ`, `weightAt_succ`: the running claim and weight on one child.
`kid_reads`: a child's words in memory, as the loops read them. `bsRun_cap`: the sumcheck leaves a
state's capacity and nothing waiting.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Node

@[expose] public section

variable {rd : Reader}

theorem absSt_zero (m : ℕ) (cs : List ChildClaims) :
    absSt m cs 0 = ⟨capOf Batch.batchSeed, [gen ^ m, 0, 0, 0].map (·, dsObserve)⟩ := by
  rw [absSt, List.take_zero, List.flatMap_nil, List.append_nil, absorb_head]

theorem absSt_succ {cpi cfresh ccarried : E} {m c : ℕ} {cs : List ChildClaims}
    (hc : c < cs.length) (hcw : ChildWordsAt rd cpi cfresh ccarried c cs[c]) :
    absSt m cs (c + 1) =
      (absSt m cs c).absorbAll (l25Words rd cpi cfresh ccarried (gen ^ c)) dsObserve := by
  obtain ⟨-, -, -, -, hw⟩ := kid_words hcw
  rw [absSt, absSt, List.take_succ_eq_append_getElem hc, List.flatMap_append,
    List.flatMap_singleton, ← List.append_assoc, absorbAll_append, ← hw]

theorem absSt_pend {cpi cfresh ccarried : E} {m : ℕ} {cs : List ChildClaims}
    (hcw : ∀ c (hc : c < cs.length), ChildWordsAt rd cpi cfresh ccarried c cs[c]) :
    ∀ c ≤ cs.length, (absSt m cs c).pend.length = 4
  | 0, _ => by rw [absSt_zero]; rfl
  | c + 1, hc => by
    have ih := absSt_pend (m := m) hcw c (by omega)
    rw [absSt_succ (by omega) (hcw c (by omega)), pend_absorbAll _ _ _ (by omega) (by omega), ih]
    simp [l25Words]

theorem absSt_last {m : ℕ} {cs : List ChildClaims} (hcl : cs.length = m) :
    absSt m cs m = aggAbs cs := by
  rw [absSt, List.take_of_length_le (by omega), aggAbs, Batch.cellsBeforeChallenge, hcl]

theorem claimAt_zero (cs : List ChildClaims) (h : BatchingHints) : claimAt cs h 0 = 0 := by
  simp [claimAt, sumE, Batch.lambdaPowers]

theorem claimAt_succ {cs : List ChildClaims} {h : BatchingHints} {c : ℕ} (hc : c < cs.length) :
    claimAt cs h (c + 1) = claimAt cs h c + lamA cs h ^ (2 * c) *
      (cs[c].freshClaim.bytecodeValue + lamA cs h * cs[c].carriedClaim.bytecodeValue) := by
  simp only [claimAt, lambdaPowers_eq]
  rw [zip_prefix _ _ _ hc]
  ring

theorem weightAt_zero (cs : List ChildClaims) (h : BatchingHints) : weightAt cs h 0 = 0 := by
  simp [weightAt, sumE, Batch.lambdaPowers]

theorem weightAt_succ {cs : List ChildClaims} {h : BatchingHints} {c : ℕ} (hc : c < cs.length) :
    weightAt cs h (c + 1) = weightAt cs h c + lamA cs h ^ (2 * c) *
      (eqEval cs[c].freshClaim.bytecodePoint (aggRun cs h).1.1 +
        lamA cs h * eqEval cs[c].carriedClaim.bytecodePoint (aggRun cs h).1.1) := by
  simp only [weightAt, lambdaPowers_eq]
  rw [zip_prefix _ _ _ hc]
  ring

theorem aggLam_fst {m : ℕ} {cs : List ChildClaims} (hcl : cs.length = m) (h : BatchingHints) :
    (aggLam cs h.lambdaGrindNonce).1 = Batch.lambdaPowers (lamA cs h) m := by
  rw [aggLam, hcl]
  rfl

theorem claimAt_last {m : ℕ} {cs : List ChildClaims} (hcl : cs.length = m) (h : BatchingHints) :
    claimAt cs h m = Batch.batchedClaim cs (aggLam cs h.lambdaGrindNonce).1 := by
  rw [claimAt, aggLam_fst hcl h, List.take_of_length_le (by omega)]
  rfl

theorem weightAt_last {m : ℕ} {cs : List ChildClaims} (hcl : cs.length = m) (h : BatchingHints) :
    weightAt cs h m =
      Batch.batchedBytecodeWeight cs (aggLam cs h.lambdaGrindNonce).1 (aggRun cs h).1.1 := by
  rw [weightAt, aggLam_fst hcl h, List.take_of_length_le (by omega)]
  rfl

/-- The sumcheck leaves a state's capacity and nothing waiting. -/
theorem bsRun_cap : ∀ (rounds : List (E × E)) (claim : E) (s : Fs), rounds ≠ [] →
    ∃ S, (bsRun rounds claim s).2 = ⟨capOf S, []⟩
  | [], _, _, h => absurd rfl h
  | (g1, gInf) :: rest, claim, s, _ => by
    cases rest with
    | nil => exact ⟨((s.absorb g1 dsObserve).absorb gInf dsObserve).perm, rfl⟩
    | cons r rest' =>
      rw [bsRun]
      exact bsRun_cap _ _ _ (by simp)

/-- The sponge after `λ`: the nonce's permutation's capacity, nothing waiting. -/
theorem aggLam_snd (cs : List ChildClaims) (n : E) :
    (aggLam cs n).2 = ⟨capOf (aggN cs n), []⟩ := rfl

/-- **A child's words in memory**, as the loops read them. -/
theorem kid_reads {cpi cfresh ccarried : E} {c : ℕ} {cc : ChildClaims}
    (h : ChildWordsAt rd cpi cfresh ccarried c cc) :
    cc.freshClaim.bytecodePoint.length = 23 ∧ cc.carriedClaim.bytecodePoint.length = 23 ∧
    ReadsAt rd (cfresh * (gen ^ c) ^ 24) cc.freshClaim.bytecodePoint ∧
    ReadsAt rd (ccarried * (gen ^ c) ^ 24) cc.carriedClaim.bytecodePoint ∧
    LoadHolds rd (cfresh * (gen ^ c) ^ 24) 23 cc.freshClaim.bytecodeValue ∧
    LoadHolds rd (ccarried * (gen ^ c) ^ 24) 23 cc.carriedClaim.bytecodeValue ∧
    (∀ o < 2, ∃ v, LoadHolds rd (cpi * (gen ^ c) ^ 2) o v) ∧
    (∀ o < 24, ∃ v, LoadHolds rd (cfresh * (gen ^ c) ^ 24) o v) ∧
    (∀ o < 24, ∃ v, LoadHolds rd (ccarried * (gen ^ c) ^ 24) o v) := by
  obtain ⟨h1, h2, hp0, hp1, hf, hc⟩ := h
  have b23 : bytecodeVars = 23 := rfl
  rw [b23] at h1 h2
  have e24 : (gen ^ c) ^ 24 = gen ^ (24 * c) := by rw [← pow_mul, mul_comm]
  have e2 : (gen ^ c) ^ 2 = gen ^ (2 * c) := by rw [← pow_mul, mul_comm]
  rw [e24, e2]
  have hf' : ReadsAt rd (cfresh * gen ^ (24 * c)) (cc.freshClaim.bytecodePoint ++ [cc.freshClaim.bytecodeValue]) := hf
  have hc' : ReadsAt rd (ccarried * gen ^ (24 * c))
      (cc.carriedClaim.bytecodePoint ++ [cc.carriedClaim.bytecodeValue]) := hc
  have hfl : (cc.freshClaim.bytecodePoint ++ [cc.freshClaim.bytecodeValue]).length = 24 := by simp [h1]
  have hcl : (cc.carriedClaim.bytecodePoint ++ [cc.carriedClaim.bytecodeValue]).length = 24 := by simp [h2]
  refine ⟨h1, h2, (readsAt_append.mp hf').1, (readsAt_append.mp hc').1, ?_, ?_, ?_,
    fun o ho => ⟨_, hf' o (by rw [hfl]; exact ho)⟩, fun o ho => ⟨_, hc' o (by rw [hcl]; exact ho)⟩⟩
  · have := hf' 23 (by rw [hfl]; omega)
    rwa [List.getElem_append_right (by rw [h1]), List.getElem_singleton] at this
  · have := hc' 23 (by rw [hcl]; omega)
    rwa [List.getElem_append_right (by rw [h2]), List.getElem_singleton] at this
  · intro o ho
    rcases (show o = 0 ∨ o = 1 by omega) with rfl | rfl
    · exact ⟨_, (loadHolds_mul_gen_pow rd _ _ _ _).mpr (by rw [add_zero]; exact hp0)⟩
    · exact ⟨_, (loadHolds_mul_gen_pow rd _ _ _ _).mpr hp1⟩

end
end LeanVM.Guest.B1.Main

namespace LeanVM.Guest.B1.Main

open LeanVM.Guest.Core LeanVM.Guest.B1.Fwd LeanVM.Guest.B1.Digest

@[expose] public section

/-- `aggregate_claims`' stores: the first absorbing row (the seed, the packed count and zeros),
the first record of `bc_chain` (the power `1`, the claim `0`), `bc_point1`, the first weight `0`,
the claim at `defer_stmt`. -/
def aggStores : List Atom :=
  (List.range 5).map (fun i => Atom.load (.n ((val% «aggregate_claims» "seed[0]") + i)) (.n (val% «aggregate_claims» "absorb")) i) ++
    (List.range 4).flatMap (fun j => [Atom.load (.n (15 + 2 * j)) (.n (val% «aggregate_claims» "absorb")) (5 + 2 * j),
      .load (.n (16 + 2 * j)) (.n (val% «aggregate_claims» "absorb")) (6 + 2 * j)]) ++
    [Atom.load (.n (val% «aggregate_claims» "s20#0")) (.n (val% «aggregate_claims» "bc_chain")) 0, .load (.n (val% «aggregate_claims» "s21#0")) (.n (val% «aggregate_claims» "bc_chain")) 1] ++
    (List.range 23).map (fun k => Atom.load (.n (180 + 3 * k)) (.n (val% «aggregate_claims» "bc_point1")) k) ++ [Atom.load (.n (val% «aggregate_claims» "s30#0")) (.n (val% «aggregate_claims» "bc_wsum")) 0] ++
    (List.range 23).map (fun k => Atom.load (.n ((val% «aggregate_claims» "s33.u0.s0#0") + k)) (.n (val% «aggregate_claims» "defer_stmt")) k) ++ [Atom.load (.n (val% «aggregate_claims» "bytecode_star")) (.n (val% «aggregate_claims» "defer_stmt")) 23]

/-- `aggregate_claims`' loads: the last absorbing row, the nonce, the last record's claim, the
sumcheck's point (for `bc_point1`), the last weight, the sumcheck's point (for `defer_stmt`). -/
def aggLoads : List Atom :=
  (List.range 13).map (fun k => Atom.load (.n ((val% «aggregate_claims» "sp[0]") + k)) (.n (val% «aggregate_claims» "absorbed")) k) ++ [Atom.load (.n (val% «aggregate_claims» "s16.e.s1#0")) (.n (val% «aggregate_claims» "bc_msgs")) 0] ++
    [Atom.load (.n (val% «aggregate_claims» "bc_running@1")) (.n (val% «aggregate_claims» "bc_end")) 1] ++
    (List.range 23).map (fun k => Atom.load (.n (179 + 3 * k)) (.n (val% «aggregate_claims» "bc_point")) k) ++
    [Atom.load (.n (val% «aggregate_claims» "s32#1")) (.n (val% «aggregate_claims» "s32#0")) 0] ++ (List.range 23).map (fun k => Atom.load (.n ((val% «aggregate_claims» "s33.u0.s0#0") + k)) (.n (val% «aggregate_claims» "bc_point")) k)

/-- `aggregate_claims`' hints: the buffers and `bc_star_hint`. -/
def aggHintsA : List Atom :=
  [.hint (.alloc (.n (val% «aggregate_claims» "bc_msgs")) 47), .hint (.witness "bc_star_hint" (.stack [.n (val% «aggregate_claims» "bytecode_star")])),
    .hint (.allocDyn (.n (val% «aggregate_claims» "fresh_row")) (.n (val% «aggregate_claims» "n_children_g"))), .hint (.allocDyn (.n (val% «aggregate_claims» "carried_row")) (.n (val% «aggregate_claims» "n_children_g"))),
    .hint (.allocDyn (.n (val% «aggregate_claims» "absorb")) (.n (val% «aggregate_claims» "absorb~6"))), .hint (.allocDyn (.n (val% «aggregate_claims» "bc_chain")) (.n (val% «aggregate_claims» "bc_chain~2"))),
    .hint (.alloc (.n (val% «aggregate_claims» "bc_point")) 23), .hint (.alloc (.n (val% «aggregate_claims» "bc_point1")) 23), .hint (.allocDyn (.n (val% «aggregate_claims» "bc_wsum")) (.n (val% «aggregate_claims» "bc_wsum~1")))]

/-- `aggregate_claims`' packs (`fs_pack` of the count and three zeros). -/
def aggPacks : List (V × ℕ) := [(.n (val% «aggregate_claims» "n_children_g"), 15), (.n (val% «aggregate_claims» "rate[2]"), 17), (.n (val% «aggregate_claims» "rate[4]"), 19), (.n (val% «aggregate_claims» "rate[6]"), 21)]

/-- `aggregate_claims`' calls. -/
def aggCalls : List Stmt :=
  [.callIf (.n (val% «aggregate_claims» "s12#1")) fn_idx% «aggregate_claims_loop0» [.n (val% «aggregate_claims» "s12#2"), .n (val% «aggregate_claims» "n_children_g"), .n (val% «aggregate_claims» "absorb"), .n (val% «aggregate_claims» "child_fresh"), .n (val% «aggregate_claims» "fresh_row"), .n (val% «aggregate_claims» "child_carried"), .n (val% «aggregate_claims» "carried_row"),
      .n (val% «aggregate_claims» "child_pi")],
    .callIf (.n (val% «aggregate_claims» "s22#1")) fn_idx% «aggregate_claims_loop1» [.n (val% «aggregate_claims» "s22#2"), .n (val% «aggregate_claims» "n_children_g"), .n (val% «aggregate_claims» "bc_chain"), .n (val% «aggregate_claims» "fresh_row"), .n (val% «aggregate_claims» "carried_row"), .n (val% «aggregate_claims» "lam_sq"), .n (val% «aggregate_claims» "fs_perm.nxt[0]")],
    .call fn_idx% «batch_sumcheck__L23» [.n (val% «aggregate_claims» "fs_perm.nxt[8]"), .n (val% «aggregate_claims» "fs_perm.nxt[9]"), .n (val% «aggregate_claims» "fs_perm.nxt[10]"), .n (val% «aggregate_claims» "fs_perm.nxt[11]"), .n (val% «aggregate_claims» "fs_perm.nxt[12]"), .n (val% «aggregate_claims» "fs0~7"), .n (val% «aggregate_claims» "bc_running@1"), .n (val% «aggregate_claims» "bc_point"), .n (val% «aggregate_claims» "tabs")]
      [.n (val% «aggregate_claims» "fs0"), .n (val% «aggregate_claims» "fs1"), .n (val% «aggregate_claims» "fs2"), .n (val% «aggregate_claims» "fs3"), .n (val% «aggregate_claims» "fs4"), .n (val% «aggregate_claims» "bc_running@2")],
    .callIf (.n (val% «aggregate_claims» "s31#1")) fn_idx% «aggregate_claims_loop2» [.n (val% «aggregate_claims» "s31#2"), .n (val% «aggregate_claims» "n_children_g"), .n (val% «aggregate_claims» "fresh_row"), .n (val% «aggregate_claims» "carried_row"), .n (val% «aggregate_claims» "bc_point1"), .n (val% «aggregate_claims» "bc_chain"),
        .n (val% «aggregate_claims» "bc_wsum"), .n (val% «aggregate_claims» "fs_perm.nxt[0]")]]

/-- `aggregate_claims`' atoms but its stores. -/
noncomputable def aggA : List Atom := (atomsIn aggP).filter fun a => decide (a ∉ aggStores)

theorem mem_aggA {a : Atom} : a ∈ aggA ↔ a ∈ atomsIn aggP ∧ a ∉ aggStores := by
  simp [aggA]

theorem agg_stores : storesOf 6 (Fn.body fn% «aggregate_claims») = aggStores := by decide +kernel

/-- **`aggregate_claims`' body, evaluated**: its values defined in order, its atoms but its stores
holding from its loads, the final check and the inlined grind's, its statements atoms or its calls, the sums of
`bc_point1` and the products pure. -/
noncomputable def aggCOk : Bool :=
  let A := atomsIn aggP
  let P := A.filter pureB
  (chk 6 (Fn.body fn% «aggregate_claims»)).isSome &&
  aggA.all (fun a => !needsSide a || decide (a ∈ aggLoads) || decide (a = .assertEq (.n (val% «aggregate_claims» "bc_running@2")) (.n (val% «aggregate_claims» "s32#2"))) ||
    decide (a ∈ aggGrindA)) &&
  aggPacks.all (fun p => packIn aggA p.1 p.2) &&
  aggLoads.all (fun a => decide (a ∈ aggA)) && aggHintsA.all (fun a => decide (a ∈ A)) &&
  aggP.all (fun s => match s with | .atom _ => true | _ => aggCalls.any (stmtEqb s)) &&
  aggCalls.all (fun c => aggP.any (stmtEqb · c)) &&
  monoIs P (.n (val% «aggregate_claims» "absorbed")) (.n (val% «aggregate_claims» "absorb")) (.n (val% «aggregate_claims» "n_children_g")) 13 && monoIs P (.n (val% «aggregate_claims» "bc_end")) (.n (val% «aggregate_claims» "bc_chain")) (.n (val% «aggregate_claims» "n_children_g")) 2 &&
  isMul P (.n (val% «aggregate_claims» "s32#0")) (.n (val% «aggregate_claims» "bc_wsum")) (.n (val% «aggregate_claims» "n_children_g")) && isMul P (.n (val% «aggregate_claims» "s32#2")) (.n (val% «aggregate_claims» "bytecode_star")) (.n (val% «aggregate_claims» "s32#1")) && genMulOk P (.n (val% «aggregate_claims» "fs0~7")) (.n (val% «aggregate_claims» "bc_msgs")) &&
  isMul P (.n (val% «aggregate_claims» "lam_sq")) (.n (val% «aggregate_claims» "fs_perm.nxt[0]")) (.n (val% «aggregate_claims» "fs_perm.nxt[0]")) &&
  (List.range 23).all (fun k => P.any (isAddAt (.n (180 + 3 * k)) (.n (178 + 3 * k)) (.n (179 + 3 * k))))

theorem aggc_ok : aggCOk = true := by
  simp only [aggCOk, aggA, decide_not, Digest.decide_mem_eq]
  decide +kernel

/-- `aggregate_claims`' atoms but the inlined grind's. -/
noncomputable def aggA0 : List Atom := (atomsIn aggP).filter fun a => decide (a ∉ aggGrindA)

theorem mem_aggA0 {a : Atom} : a ∈ aggA0 ↔ a ∈ atomsIn aggP ∧ a ∉ aggGrindA := by
  simp [aggA0]

/-- The permutations and the nonce, found among the atoms but the inlined grind's (which reads
the nonce's permutation). -/
noncomputable def aggOk0 : Bool :=
  aggA0.any (isKeccakAt aggKi aggKo false false) && rowInOk aggA0 (.n (val% «aggregate_claims» "absorbed")) aggKi &&
  allIn aggA0 aggNonceA && aggA0.any (isKeccakAt aggNi aggNo false false)

theorem agg_ok0 : aggOk0 = true := by
  simp only [aggOk0, aggA0, decide_not, Digest.decide_mem_eq]
  decide +kernel

/-- The inlined grind's values are not stored into. -/
theorem agg_stores_grind : ∀ a ∈ aggStores, loadInto aggGo (aggGo + (gcLen 2 - 2)) a = false := by
  decide +kernel

end
end LeanVM.Guest.B1.Main
