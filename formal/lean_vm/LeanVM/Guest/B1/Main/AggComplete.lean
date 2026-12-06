/-
  LeanVM.Guest.B1.Main.AggComplete

  `aggregate_claims`, completely: `m` children whose words the memory holds, the hints of an
  accepting batching and the memory an honest run leaves at its buffers give its core IR
  relation, the claim at `defer_stmt` the batching.
-/

module

public import LeanVM.Guest.B1.Main.AggMainCChk
import LeanVM.Guest.B1.Main.AggL25Complete
import LeanVM.Guest.B1.Sumcheck.Batch
import LeanVM.Guest.B1.Bits.GrindPlaced
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.B1.Common.Atoms
import LeanVM.Guest.Data.ValNames.aggregate_claims
public import LeanVM.Guest.B1.Main.AggL26CChk
import LeanVM.Guest.Data.ValNames.aggregate_claims_loop1
import LeanVM.Guest.Data.ValNames.aggregate_claims_loop2
public import LeanVM.Guest.B1.Digest.LoopComplete
public import LeanVM.Guest.Exact.Defs
import LeanVM.Guest.B1.Da.AtBase
import LeanVM.Guest.B1.Da.LevelsComplete
import LeanVM.Guest.B1.Digest.PairComplete
import LeanVM.Guest.B1.Main.Aggregate
import LeanVM.Guest.Value.FieldBits

/-!
# A child's record and weight, completely

`l26_block`: `aggregate_claims_loop1`'s block at the child `x` holds on the evaluated valuation
(`Fwd.ev`) when its record (`chain·x^2`) holds a power of `λ` and a running claim, the next record
the power times `λ²` and the claim on, and the pointer tables the child's claims' values. Its atoms
but its stores hold (their side conditions its loads), which its stores find.

`l27_block`: `aggregate_claims_loop2`'s block at `x` holds when the pointer tables point to the
claims' points, `pt1` holds `bc_point1` (`r1`, the point `1 + r1`), the record the power of `λ`, and
the weights' table at `x` the weight and the weight on.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Guest.B1.Fwd LeanVM.Guest.B1.Da

@[expose] public section

variable {rd : Reader}

/-- **A child's record** (`aggregate_claims_loop1`). -/
theorem l26_block {x N chainT lfT lcT lamSq lam pf pc fv cv pw acc : E}
    (hrow : ReadsAt rd (chainT * x ^ 2) [pw, acc])
    (hnext : ReadsAt rd (chainT * x ^ 2 * gen ^ 2) [pw * lamSq, acc + pw * (fv + lam * cv)])
    (hlf : LoadHolds rd (lfT * x) 0 pf) (hlc : LoadHolds rd (lcT * x) 0 pc)
    (hfv : LoadHolds rd pf 23 fv) (hcv : LoadHolds rd pc 23 cv) :
    LoopBlock rd (coreProgram.getD idx% «aggregate_claims_loop1» default) x N [chainT, lfT, lcT,
        lamSq, lam] := by
  obtain ⟨hshape, hlen⟩ := l26_shape
  have hcok := l26c_ok
  simp only [l26COk, Bool.and_eq_true, Option.isSome_iff_exists] at hcok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c', hchk⟩, hatoms⟩, hneeds⟩, hm7⟩, hm8⟩, hl9⟩, hm10⟩, hl11⟩,
    hm12⟩, hl13⟩, hm14⟩, hl15⟩, hl16⟩, hl17⟩, hm18⟩, ha19⟩, hm20⟩, ha21⟩ := hcok
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hatoms hneeds
  set fn := coreProgram.getD idx% «aggregate_claims_loop1» default
  set A := atomsIn (loopPre fn)
  let args : List E := [x, N, chainT, lfT, lcT, lamSq, lam]
  obtain ⟨σ, hσ⟩ : ∃ σ : Val, σ = B1.Val.ofArgs (ev rd (fun _ => 0) args fn.body) := ⟨_, rfl⟩
  obtain ⟨-, -, hgs⟩ := ev_spec rd (fun _ => 0) fn.body args hchk
  rw [show args.length = 7 from rfl, ← hσ, l26_stores] at hgs
  have hg : ∀ a ∈ A, Good rd l26Stores (fun _ => 0) σ a := fun a ha =>
    hgs (.atom a) (loopPre_mem (atom_mem_of_atomsIn ha))
  have hpar : fn.params = [.n (val% «aggregate_claims_loop1» "xc"), .n (val% «aggregate_claims_loop1» "bound"), .n (val% «aggregate_claims_loop1» "bc_chain"), .n (val% «aggregate_claims_loop1» "fresh_row"), .n (val% «aggregate_claims_loop1» "carried_row"), .n (val% «aggregate_claims_loop1» "lam_sq"), .n (val% «aggregate_claims_loop1» "lam")] := by
    rw [params_of_shape hshape hlen]; rfl
  have par : ∀ i (hi : i < 7), σ (.n i) = args.getD i 0 := fun i hi => by
    rw [hσ]; exact ev_params rd _ (l := args) hchk (by simp [args]; omega)
  have e0 : σ (.n (val% «aggregate_claims_loop1» "xc")) = x := par 0 (by omega)
  have hP : ∀ a ∈ A.filter pureB, a.Holds rd σ := pure_holds hg
  have p8 : σ (.n (val% «aggregate_claims_loop1» "row")) = chainT * x ^ 2 := by
    rw [isMul_sound hm8 hP, isMul_sound hm7 hP, par 2 (by omega), e0, sq]; rfl
  have p10 : σ (.n (val% «aggregate_claims_loop1» "fresh~0")) = lfT * x := by rw [isMul_sound hm10 hP, par 3 (by omega), e0]; rfl
  have p12 : σ (.n (val% «aggregate_claims_loop1» "carried~0")) = lcT * x := by rw [isMul_sound hm12 hP, par 4 (by omega), e0]; rfl
  have hr0 : LoadHolds rd (chainT * x ^ 2) 0 pw := hrow 0 (by simp)
  have hr1 : LoadHolds rd (chainT * x ^ 2) 1 acc := hrow 1 (by simp)
  -- the atoms but the stores
  have hg' : ∀ a ∈ l26A, Good rd l26Stores (fun _ => 0) σ a := fun a ha =>
    hg a (mem_l26A.mp ha).1
  have hnS : ∀ a ∈ l26A, a ∉ l26Stores := fun a ha => (mem_l26A.mp ha).2
  have v11 : σ (.n (val% «aggregate_claims_loop1» "fresh")) = pf := by rw [(load_any_val hnS hg' hl11).1, p10, rdAt_of_load hlf]
  have v13 : σ (.n (val% «aggregate_claims_loop1» "carried")) = pc := by rw [(load_any_val hnS hg' hl13).1, p12, rdAt_of_load hlc]
  have hat' : ∀ a ∈ l26A, a.Holds rd σ := by
    refine atoms_holds hg' fun a ha hns => ?_
    rcases hneeds a ha with h | h
    · rw [hns] at h; exact absurd h (by simp)
    · cases a <;> simp only [isL26Load, Bool.false_eq_true, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at h
      rename_i d p o
      refine Or.inr (side_load (hnS _ ha) (v := memAt rd (σ p) o) ?_)
      rcases h with (⟨rfl, ho⟩ | ⟨rfl | rfl, rfl⟩) | ⟨rfl | rfl, rfl⟩
      · rcases (show o = 0 ∨ o = 1 by omega) with rfl | rfl
        · rw [p8, memAt_of_load hr0]; exact hr0
        · rw [p8, memAt_of_load hr1]; exact hr1
      · rw [p10, memAt_of_load hlf]; exact hlf
      · rw [p12, memAt_of_load hlc]; exact hlc
      · rw [v11, memAt_of_load hfv]; exact hfv
      · rw [v13, memAt_of_load hcv]; exact hcv
  -- the stores
  have e9 := (load_any_val hnS hg' hl9).1
  have e15 := (load_any_val hnS hg' hl15).1
  have e16 := (load_any_val hnS hg' hl16).1
  have e17 := (load_any_val hnS hg' hl17).1
  rw [p8, rdAt_of_load hr0] at e9
  rw [p8, rdAt_of_load hr1] at e15
  rw [v11, rdAt_of_load hfv] at e16
  rw [v13, rdAt_of_load hcv] at e17
  have hn0 : LoadHolds rd (chainT * x ^ 2) 2 (pw * lamSq) := by
    rw [show (2 : ℕ) = 2 + 0 from rfl, ← loadHolds_mul_gen_pow]; exact hnext 0 (by simp)
  have hn1 : LoadHolds rd (chainT * x ^ 2) 3 (acc + pw * (fv + lam * cv)) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, ← loadHolds_mul_gen_pow]; exact hnext 1 (by simp)
  have hat : ∀ a ∈ A, a.Holds rd σ := fun a ha => by
    by_cases haS : a ∈ l26Stores
    · simp only [l26Stores, List.mem_cons, List.not_mem_nil, or_false] at haS
      rcases haS with rfl | rfl
      · show LoadHolds rd (σ (.n (val% «aggregate_claims_loop1» "row"))) 2 (σ (.n (val% «aggregate_claims_loop1» "s5#0")))
        rw [p8, isMul_sound hm14 hP, e9, par 5 (by omega)]
        exact hn0
      · show LoadHolds rd (σ (.n (val% «aggregate_claims_loop1» "row"))) 3 (σ (.n (val% «aggregate_claims_loop1» "s6#6")))
        rw [p8, add_sound ha21 hP, isMul_sound hm20 hP, add_sound ha19 hP, isMul_sound hm18 hP,
          e9, e15, e16, e17, par 6 (by omega)]
        exact hn1
    · exact hat' a (mem_l26A.mpr ⟨ha, haS⟩)
  refine ⟨σ, ?_, fun s hs => ?_⟩
  · rw [hpar]
    simp only [List.map_cons, List.map_nil]
    rw [e0, par 1 (by omega), par 2 (by omega), par 3 (by omega), par 4 (by omega),
      par 5 (by omega), par 6 (by omega)]
    rfl
  · have := hatoms s hs
    cases s <;> simp only [Bool.false_eq_true] at this
    rename_i a
    exact ⟨hat a (mem_atomsIn hs), trivial⟩

/-- **A child's weight** (`aggregate_claims_loop2`). -/
theorem l27_block {x N lfT lcT pt1 chainT wT lam pf pc pw wc : E} {pp pq r1 : List E}
    (hlf : LoadHolds rd (lfT * x) 0 pf) (hlc : LoadHolds rd (lcT * x) 0 pc)
    (hpf : ReadsAt rd pf pp) (hpc : ReadsAt rd pc pq) (hr : ReadsAt rd pt1 r1)
    (hpl : pp.length = 23) (hql : pq.length = 23) (hrl : r1.length = 23)
    (hpw : LoadHolds rd (chainT * x ^ 2) 0 pw) (hw : LoadHolds rd (wT * x) 0 wc)
    (hw1 : LoadHolds rd (wT * x) 1 (wc + pw * (eqEval pp (r1.map (1 + ·)) +
      lam * eqEval pq (r1.map (1 + ·))))) :
    LoopBlock rd (coreProgram.getD idx% «aggregate_claims_loop2» default) x N [lfT, lcT, pt1,
        chainT, wT, lam] := by
  obtain ⟨hshape, hlen⟩ := l27_shape
  have hcok := l27c_ok
  simp only [l27COk, Bool.and_eq_true, Option.isSome_iff_exists] at hcok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c', hchk⟩, hatoms⟩, hneeds⟩, hm8⟩, hl9⟩, hm10⟩, hl11⟩, he1⟩,
    he2⟩, hm171⟩, hm172⟩, hm173⟩, hl174⟩, hl175⟩, hm176⟩, ha177⟩, hm178⟩, ha179⟩, hm180⟩ := hcok
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hatoms hneeds
  set fn := coreProgram.getD idx% «aggregate_claims_loop2» default
  set A := atomsIn (loopPre fn)
  let args : List E := [x, N, lfT, lcT, pt1, chainT, wT, lam]
  obtain ⟨σ, hσ⟩ : ∃ σ : Val, σ = B1.Val.ofArgs (ev rd (fun _ => 0) args fn.body) := ⟨_, rfl⟩
  obtain ⟨-, -, hgs⟩ := ev_spec rd (fun _ => 0) fn.body args hchk
  rw [show args.length = 8 from rfl, ← hσ, l27_stores] at hgs
  have hg : ∀ a ∈ A, Good rd l27Stores (fun _ => 0) σ a := fun a ha =>
    hgs (.atom a) (loopPre_mem (atom_mem_of_atomsIn ha))
  have hpar : fn.params = [.n (val% «aggregate_claims_loop2» "xc"), .n (val% «aggregate_claims_loop2» "bound"), .n (val% «aggregate_claims_loop2» "fresh_row"), .n (val% «aggregate_claims_loop2» "carried_row"), .n (val% «aggregate_claims_loop2» "bc_point1"), .n (val% «aggregate_claims_loop2» "bc_chain"), .n (val% «aggregate_claims_loop2» "bc_wsum"), .n (val% «aggregate_claims_loop2» "lam")] := by
    rw [params_of_shape hshape hlen]; rfl
  have par : ∀ i (hi : i < 8), σ (.n i) = args.getD i 0 := fun i hi => by
    rw [hσ]; exact ev_params rd _ (l := args) hchk (by simp [args]; omega)
  have e0 : σ (.n (val% «aggregate_claims_loop2» "xc")) = x := par 0 (by omega)
  have e4 : σ (.n (val% «aggregate_claims_loop2» "bc_point1")) = pt1 := par 4 (by omega)
  have hP : ∀ a ∈ A.filter pureB, a.Holds rd σ := pure_holds hg
  have p8 : σ (.n (val% «aggregate_claims_loop2» "fresh~0")) = lfT * x := by rw [isMul_sound hm8 hP, par 2 (by omega), e0]; rfl
  have p10 : σ (.n (val% «aggregate_claims_loop2» "carried~0")) = lcT * x := by rw [isMul_sound hm10 hP, par 3 (by omega), e0]; rfl
  have p172 : σ (.n (val% «aggregate_claims_loop2» "row")) = chainT * x ^ 2 := by
    rw [isMul_sound hm172 hP, isMul_sound hm171 hP, par 5 (by omega), e0, sq]; rfl
  have p173 : σ (.n (val% «aggregate_claims_loop2» "s4#0")) = wT * x := by rw [isMul_sound hm173 hP, par 6 (by omega), e0]; rfl
  have p180 : σ (.n (val% «aggregate_claims_loop2» "s4#7")) = wT * x := by rw [isMul_sound hm180 hP, par 6 (by omega), e0]; rfl
  -- the atoms but the store
  have hg' : ∀ a ∈ l27A, Good rd l27Stores (fun _ => 0) σ a := fun a ha =>
    hg a (mem_l27A.mp ha).1
  have hnS : ∀ a ∈ l27A, a ∉ l27Stores := fun a ha => (mem_l27A.mp ha).2
  have v9 : σ (.n (val% «aggregate_claims_loop2» "fresh")) = pf := by rw [(load_any_val hnS hg' hl9).1, p8, rdAt_of_load hlf]
  have v11 : σ (.n (val% «aggregate_claims_loop2» "carried")) = pc := by rw [(load_any_val hnS hg' hl11).1, p10, rdAt_of_load hlc]
  have hat' : ∀ a ∈ l27A, a.Holds rd σ := by
    refine atoms_holds hg' fun a ha hns => ?_
    rcases hneeds a ha with h | h
    · rw [hns] at h; exact absurd h (by simp)
    · cases a <;> simp only [isL27Load, Bool.false_eq_true, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at h
      rename_i d p o
      refine Or.inr (side_load (hnS _ ha) (v := memAt rd (σ p) o) ?_)
      rcases h with ((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) |
        ⟨(rfl | rfl) | rfl, ho⟩)
      · rw [p8, memAt_of_load hlf]; exact hlf
      · rw [p10, memAt_of_load hlc]; exact hlc
      · rw [p172, memAt_of_load hpw]; exact hpw
      · rw [p173, memAt_of_load hw]; exact hw
      · rw [e4, memAt_of_load (hr o (by omega))]; exact hr o (by omega)
      · rw [v9, memAt_of_load (hpf o (by omega))]; exact hpf o (by omega)
      · rw [v11, memAt_of_load (hpc o (by omega))]; exact hpc o (by omega)
  -- the store
  have mp : memRun rd pf 23 = pp := by rw [← hpl]; exact (readsAt_memRun hpf).symm
  have mq : memRun rd pc 23 = pq := by rw [← hql]; exact (readsAt_memRun hpc).symm
  have mr : memRun rd pt1 23 = r1 := by rw [← hrl]; exact (readsAt_memRun hr).symm
  have ef := eqChain_sound he1 hat'
  have ec := eqChain_sound he2 hat'
  rw [v9, e4, mp, mr] at ef
  rw [v11, e4, mq, mr] at ec
  have e174 := (load_any_val hnS hg' hl174).1
  have e175 := (load_any_val hnS hg' hl175).1
  rw [p173, rdAt_of_load hw] at e174
  rw [p172, rdAt_of_load hpw] at e175
  have hat : ∀ a ∈ A, a.Holds rd σ := fun a ha => by
    by_cases haS : a ∈ l27Stores
    · simp only [l27Stores, List.mem_cons, List.not_mem_nil, or_false] at haS
      subst haS
      show LoadHolds rd (σ (.n (val% «aggregate_claims_loop2» "s4#7"))) 1 (σ (.n (val% «aggregate_claims_loop2» "s4#6")))
      rw [p180, add_sound ha179 hP, isMul_sound hm178 hP, add_sound ha177 hP,
        isMul_sound hm176 hP, e174, e175, ef, ec, par 7 (by omega)]
      exact hw1
    · exact hat' a (mem_l27A.mpr ⟨ha, haS⟩)
  refine ⟨σ, ?_, fun s hs => ?_⟩
  · rw [hpar]
    simp only [List.map_cons, List.map_nil]
    rw [e0, par 1 (by omega), par 2 (by omega), par 3 (by omega), e4, par 5 (by omega),
      par 6 (by omega), par 7 (by omega)]
    rfl
  · have := hatoms s hs
    cases s <;> simp only [Bool.false_eq_true] at this
    rename_i a
    exact ⟨hat a (mem_atomsIn hs), trivial⟩

end
end LeanVM.Guest.B1.Main

/-!
# `aggregate_claims`, completely

The honest valuation is the body evaluated (`Fwd.ev`) on the arguments, the hints and the
sumcheck's returns its honest ones (`aggOrc`: the buffers `P`, `bc_star_hint`, the sumcheck's
final capacity and claim). Its atoms hold (their side conditions its loads and the final check,
which `batch cs h = some out` is), its stores find the first record, weight and the claim; its
permutations are the last absorbing row's and the nonce's, whose cell `0` is `λ` (`lamA`) and
cell `1` passes the proof of work (`agg_pow`); its calls hold by their completeness: the absorbing
rows (`l25_block`), the records (`l26_block`), the sumcheck (`agg_bs`, from
`batch_sumcheck_holds`), the weights (`l27_block`); the inlined `grind_check` holds on the nonce
permutation's cell `1`, its windows the honest ones (`gcInline_holds_of_good`), once the other atoms
do (`aggA0`).

`agg_core` is pointer-parametric (any `AggPtrs` holding `AggMem`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Guest.B1.Fwd LeanVM.Guest.B1.Da LeanVM.Node

@[expose] public section

variable {rd : Reader}

/-- The oracle of `aggregate_claims`' hints, the inlined grind's windows of `gw` and its sumcheck's
returns `res`. -/
noncomputable def aggOrc (P : AggPtrs) (h : BatchingHints) (res : (List E × E) × Fs) (gw : E) (j : ℕ) : E :=
  if j = 6 then P.msgs else if j = 7 then h.finalBytecodeValue else if j = 8 then P.lf
  else if j = 9 then P.lc else if j = 30 then P.absorb
  else if aggGo ≤ j ∧ j ≤ aggGo + gcW 2 then gcWin 2 gw (j - aggGo)
  else if j = val% «aggregate_claims» "bc_chain" then P.chain
  else if j = val% «aggregate_claims» "bc_point" then P.pt else if j = val% «aggregate_claims» "bc_point1" then P.pt1
  else if j = val% «aggregate_claims» "bc_wsum" then P.w
  else if j = val% «aggregate_claims» "bc_running@2" then res.1.2
  else if val% «aggregate_claims» "fs0" ≤ j ∧ j < val% «aggregate_claims» "fs0" + 5 then
    res.2.cap.getD (j - val% «aggregate_claims» "fs0") 0
  else 0

theorem const_good {S : List Atom} {w : ℕ → E} {σ : Val} {atoms : List Atom} {x : V} {lo hi : ℕ}
    (h : atoms.any (isConstAt x lo hi) = true) (hg : ∀ a ∈ atoms, Good rd S w σ a) :
    σ x = word lo hi := by
  obtain ⟨a, ha, hp⟩ := List.any_eq_true.mp h
  have := hg a ha
  cases a <;> simp only [isConstAt, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨rfl, he⟩ := hp
  rw [← eEqb_sound he]
  exact this

/-- A guard's words: `1 + N` and the counter's `1`. -/
theorem guardOk_vals {σ : Val} {P : List Stmt} {gc : V} {f : FnId} {one N : V} {rest : List V}
    (h : guardOk P gc f one N rest = true) (hat : ∀ a ∈ atomsIn P, a.Holds rd σ) :
    σ gc = 1 + σ N ∧ σ one = 1 := by
  simp only [guardOk, Bool.and_eq_true] at h
  obtain ⟨⟨-, ha⟩, h1⟩ := h
  split at ha
  · rename_i p q hpq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
    obtain ⟨hp1, rfl⟩ := ha
    exact ⟨by rw [addOf_sound hpq hat, const_sound hp1 hat, word_one],
      by rw [const_sound h1 hat, word_one]⟩
  · exact absurd ha (by simp)

/-- The claim an accepting batching writes, its proof of work and its final check. -/
theorem batch_out {cs : List ChildClaims} {h : BatchingHints} {out : BytecodeClaim}
    (hb : Batch.batchCore cs h = some out) :
    out = aggOut cs h ∧
      powOk Batch.batchLambdaGrindBits (Keccak.lane (aggN cs h.lambdaGrindNonce) 2) = true ∧
      (aggRun cs h).1.2 = h.finalBytecodeValue *
        Batch.batchedBytecodeWeight cs (aggLam cs h.lambdaGrindNonce).1 (aggRun cs h).1.1 := by
  rw [batch_fs] at hb
  split at hb
  · rename_i hp
    split at hb
    · rename_i hc
      exact ⟨(Option.some.inj hb).symm, hp, hc⟩
    · exact absurd hb (by simp)
  · exact absurd hb (by simp)

/-- **The nonce's permutation passes the proof of work**: the inlined `grind_check`'s condition on its
cell `1`. -/
theorem agg_pow {cs : List ChildClaims} {n : E}
    (h : powOk Batch.batchLambdaGrindBits (Keccak.lane (aggN cs n) 2) = true) :
    ((cellsOfState (aggN cs n) false 1).limb 0).lane.toNat % 2 ^ 2 = 0 :=
  (grindOk_iff (s := aggAbs cs) (bits := 2) (by omega) n).mp (Or.inr h)

theorem find_l25 : coreProgram.find? fn_idx% «aggregate_claims_loop0» = some (coreProgram.getD
    idx% «aggregate_claims_loop0» default) :=
  l25_idx
theorem find_l26 : coreProgram.find? fn_idx% «aggregate_claims_loop1» = some (coreProgram.getD
    idx% «aggregate_claims_loop1» default) :=
  l26_idx
theorem find_l27 : coreProgram.find? fn_idx% «aggregate_claims_loop2» = some (coreProgram.getD
    idx% «aggregate_claims_loop2» default) :=
  l27_idx

theorem l25_shape' : loopShapeF (coreProgram.getD idx% «aggregate_claims_loop0» default)
    fn_idx% «aggregate_claims_loop0» = true := by
  have hok := l25_ok
  simp only [l25Ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hshape, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩,
    -⟩, -⟩ := hok
  exact hshape

/-- Words read from `p`, but the first, are read from `p · g`. -/
theorem readsAt_tail {p x : E} {xs : List E} (h : ReadsAt rd p (x :: xs)) : ReadsAt rd (p * gen) xs :=
  fun k hk => by
    rw [← pow_one gen, loadHolds_mul_gen_pow]
    have hk' : 1 + k < (x :: xs).length := by simp; omega
    have := h (1 + k) hk'
    rwa [show (x :: xs)[1 + k]'hk' = xs[k] by simp [Nat.add_comm]] at this

/-- The oracle's windows are `gw`'s. -/
theorem aggOrc_win (P : AggPtrs) (h : BatchingHints) (res : (List E × E) × Fs) (gw : E) :
    ∀ j ≤ gcW 2, aggOrc P h res gw (aggGo + j) = gcWin 2 gw j := by
  intro j hj
  have h5 : gcW 2 = 5 := rfl
  rw [h5] at hj
  unfold aggOrc
  rw [h5, show aggGo = 91 from rfl]
  simp only [show ¬ (91 + j = 6) by omega, show ¬ (91 + j = 7) by omega, show ¬ (91 + j = 8) by omega,
    show ¬ (91 + j = 9) by omega, show ¬ (91 + j = 30) by omega,
    show 91 ≤ 91 + j ∧ 91 + j ≤ 91 + 5 by omega, and_self, ↓reduceIte, Nat.add_sub_cancel_left]

/-- The inlined grind's statements are the body's. -/
theorem agg_grind_good {S : List Atom} {w : ℕ → E} {σ : Val} (hg : ∀ a ∈ atomsIn aggP, Good rd S w σ a) :
    ∀ s ∈ gcInlineT 2 aggGo (.n (val% «aggregate_claims» "fs_perm.nxt[1]")) (.n (val% «aggregate_claims» "tabs")),
      GoodS rd S w σ s := fun s hs => by
  rw [← aggGrindA_eq] at hs
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
  have hgA := agg_ok
  simp only [aggOk, Bool.and_eq_true] at hgA
  have hgA := hgA.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  simp only [allIn, List.all_eq_true] at hgA
  obtain ⟨a', ha', he⟩ := List.any_eq_true.mp (hgA a ha)
  rw [atomEqb_sound he]
  exact hg a' ha'

/-- **The inlined grind holds** on an evaluated valuation whose windows are the honest ones of the
nonce permutation's cell `1`, which passes the proof of work. -/
theorem agg_grind_holds {S : List Atom} {w : ℕ → E} {σ : Val} (hg : ∀ a ∈ atomsIn aggP, Good rd S w σ a)
    (hS : ∀ a ∈ S, loadInto aggGo (aggGo + (gcLen 2 - 2)) a = false)
    (hrc : ∀ v ≤ 11, ∀ e < 2 ^ v, ∃ y t1 t2 : E, LoadHolds rd (gen ^ e) 0 t1 ∧
      wBound v = gen ^ e * y ∧ LoadHolds rd y 0 t2)
    (ht : WinTabs rd (σ (.n (val% «aggregate_claims» "tabs"))))
    (hwin : ∀ j ≤ gcW 2, w (aggGo + j) = gcWin 2 (σ (.n (val% «aggregate_claims» "fs_perm.nxt[1]"))) j)
    (hlow : ((σ (.n (val% «aggregate_claims» "fs_perm.nxt[1]"))).limb 0).lane.toNat % 2 ^ 2 = 0) :
    ∀ a ∈ aggGrindA, a.Holds rd σ := by
  have HG := gcInline_holds_of_good (C := fun _ _ _ => True) (by decide) (by decide) (by decide) (agg_grind_good hg)
    hS hrc ht hwin hlow trivial (kret := fun _ => True)
  rw [← aggGrindA_eq] at HG
  intro a ha
  exact ((holdsList_atoms (fun s hs => by obtain ⟨b, -, rfl⟩ := List.mem_map.mp hs; exact ⟨b, rfl⟩) True
    (fun _ => True)).mp HG).1 a (List.mem_map_of_mem ha)

/-! ## The callees on the honest memory -/

section Kids

variable {cpi cfresh ccarried dst : E} {cs : List ChildClaims} {h : BatchingHints} {P : AggPtrs}

/-- The absorbing rows (`aggregate_claims_loop0`), from its guard's counter `1`. -/
theorem agg_l25 (hcw : ∀ c (hc : c < cs.length), ChildWordsAt rd cpi cfresh ccarried c cs[c])
    (hmem : AggMem rd cfresh ccarried dst cs h P) :
    ∀ c < cs.length, LoopBlock rd (coreProgram.getD idx% «aggregate_claims_loop0» default) (gen ^ c)
      (gen ^ cs.length) [P.absorb, cfresh, P.lf, ccarried, P.lc, cpi] := by
  intro c hc
  obtain ⟨-, -, -, -, -, -, hpi, hfr, hca⟩ := kid_reads (hcw c hc)
  have hnext := hmem.absorb (c + 1) hc
  rw [absSt_succ hc (hcw c hc), show P.absorb * (gen ^ (c + 1)) ^ 13 =
    P.absorb * (gen ^ c) ^ 13 * gen ^ 13 by ring] at hnext
  exact l25_block (absSt_ok _ _ _) (absSt_pend hcw c hc.le) (hmem.absorb c hc.le) hnext
    (hmem.lf c hc) (hmem.lc c hc) hpi hfr hca

/-- The records of `bc_chain` (`aggregate_claims_loop1`). -/
theorem agg_l26 (hcw : ∀ c (hc : c < cs.length), ChildWordsAt rd cpi cfresh ccarried c cs[c])
    (hmem : AggMem rd cfresh ccarried dst cs h P) :
    ∀ c < cs.length, LoopBlock rd (coreProgram.getD idx% «aggregate_claims_loop1» default) (gen ^ c)
      (gen ^ cs.length) [P.chain, P.lf, P.lc, lamA cs h * lamA cs h, lamA cs h] := by
  intro c hc
  obtain ⟨-, -, -, -, hfv, hcv, -, -, -⟩ := kid_reads (hcw c hc)
  have hnext := hmem.chain (c + 1) hc
  rw [claimAt_succ hc, show P.chain * (gen ^ (c + 1)) ^ 2 = P.chain * (gen ^ c) ^ 2 * gen ^ 2 by
    ring, show lamA cs h ^ (2 * (c + 1)) = lamA cs h ^ (2 * c) * (lamA cs h * lamA cs h) by ring]
    at hnext
  exact l26_block (hmem.chain c hc.le) hnext (hmem.lf c hc) (hmem.lc c hc) hfv hcv

/-- The weights (`aggregate_claims_loop2`). -/
theorem agg_l27 (hcw : ∀ c (hc : c < cs.length), ChildWordsAt rd cpi cfresh ccarried c cs[c])
    (hrl : h.sumcheckMessages.length = 23) (hmem : AggMem rd cfresh ccarried dst cs h P) :
    ∀ c < cs.length, LoopBlock rd (coreProgram.getD idx% «aggregate_claims_loop2» default) (gen ^ c)
      (gen ^ cs.length) [P.lf, P.lc, P.pt1, P.chain, P.w, lamA cs h] := by
  intro c hc
  have hptl : ((aggRun cs h).1.1.map (1 + ·)).length = 23 := by
    rw [List.length_map, aggRun, bsRun_len, hrl]
  obtain ⟨hpl, hql, hpf, hpc, -, -, -, -, -⟩ := kid_reads (hcw c hc)
  have hw1 := hmem.w (c + 1) hc
  rw [weightAt_succ hc, show P.w * gen ^ (c + 1) = P.w * gen ^ c * gen ^ 1 by ring,
    loadHolds_mul_gen_pow, ← map_one_add_twice (aggRun cs h).1.1] at hw1
  exact l27_block (hmem.lf c hc) (hmem.lc c hc) hpf hpc hmem.pt1 hpl hql hptl
    (hmem.chain c hc.le 0 (by simp)) (hmem.w c hc.le) hw1

/-- The sumcheck (`batch_sumcheck__L23`), from the nonce's permutation's capacity and the last
record's claim. -/
theorem agg_bs (tabs : E) (hrl : h.sumcheckMessages.length = 23)
    (hmem : AggMem rd cfresh ccarried dst cs h P) :
    coreProgram.Rel rd fn_idx% «batch_sumcheck__L23»
      (capOf (aggN cs h.lambdaGrindNonce) ++ [P.msgs * gen, claimAt cs h cs.length, P.pt, tabs])
      ((aggRun cs h).2.cap ++ [(aggRun cs h).1.2]) := by
  have hrun : bsRun h.sumcheckMessages (claimAt cs h cs.length)
      ⟨capOf (aggN cs h.lambdaGrindNonce), []⟩ = aggRun cs h := by
    rw [aggRun, claimAt_last rfl, aggLam_snd]
  refine (batch_sumcheck_holds rd _ _).mpr ⟨h.sumcheckMessages, hrl, readsAt_tail hmem.msgs, ?_, ?_⟩
  · show ReadsAt rd P.pt (bsRun h.sumcheckMessages (claimAt cs h cs.length)
      ⟨capOf (aggN cs h.lambdaGrindNonce), []⟩).1.1
    rw [hrun]; exact hmem.pt
  · show _ = (bsRun h.sumcheckMessages (claimAt cs h cs.length)
      ⟨capOf (aggN cs h.lambdaGrindNonce), []⟩).2.cap ++
      [(bsRun h.sumcheckMessages (claimAt cs h cs.length)
        ⟨capOf (aggN cs h.lambdaGrindNonce), []⟩).1.2]
    rw [hrun]

end Kids

/-! ## The honest valuation -/

/-- `aggregate_claims`' honest valuation: its body evaluated on its arguments, the hints and the
sumcheck's returns `aggOrc`'s. -/
noncomputable def aggσ (rd : Reader) (m : ℕ) (cpi cfresh ccarried dst tabs : E) (P : AggPtrs)
    (cs : List ChildClaims) (h : BatchingHints) : Val :=
  B1.Val.ofArgs (ev rd (aggOrc P h (aggRun cs h) (cellsOfState (aggN cs h.lambdaGrindNonce) false 1))
    [gen ^ m, cpi, cfresh, ccarried, dst, tabs]
    (Fn.body fn% «aggregate_claims»))

/-- **What `aggregate_claims`' honest valuation is**: its atoms hold, and its words, its hints' among them (`v6` the messages' buffer, `v7` the bytecode's value). -/
structure AggVals (rd : Reader) (σ : Val) (m : ℕ) (cpi cfresh ccarried dst tabs : E) (P : AggPtrs)
    (cs : List ChildClaims) (h : BatchingHints) : Prop where
  atoms : ∀ a ∈ atomsIn aggP, a.Holds rd σ
  e0 : σ (.n (val% «aggregate_claims» "n_children_g")) = gen ^ m
  e1 : σ (.n (val% «aggregate_claims» "child_pi")) = cpi
  e2 : σ (.n (val% «aggregate_claims» "child_fresh")) = cfresh
  e3 : σ (.n (val% «aggregate_claims» "child_carried")) = ccarried
  e4 : σ (.n (val% «aggregate_claims» "defer_stmt")) = dst
  e5 : σ (.n (val% «aggregate_claims» "tabs")) = tabs
  v6 : σ (.n (val% «aggregate_claims» "bc_msgs")) = P.msgs
  v7 : σ (.n (val% «aggregate_claims» "bytecode_star")) = h.finalBytecodeValue
  v8 : σ (.n (val% «aggregate_claims» "fresh_row")) = P.lf
  v9 : σ (.n (val% «aggregate_claims» "carried_row")) = P.lc
  v33 : σ (.n (val% «aggregate_claims» "absorb")) = P.absorb
  v81 : σ (.n (val% «aggregate_claims» "fs_perm.nxt[0]")) = lamA cs h
  v94 : σ (.n (val% «aggregate_claims» "lam_sq")) = lamA cs h * lamA cs h
  v98 : σ (.n (val% «aggregate_claims» "bc_chain")) = P.chain
  v107 : σ (.n (val% «aggregate_claims» "bc_point")) = P.pt
  v116 : σ (.n (val% «aggregate_claims» "bc_point1")) = P.pt1
  v188 : σ (.n (val% «aggregate_claims» "bc_wsum")) = P.w
  p42 : σ (.n (val% «aggregate_claims» "absorbed")) = P.absorb * (gen ^ m) ^ 13
  p105 : σ (.n (val% «aggregate_claims» "bc_end")) = P.chain * (gen ^ m) ^ 2
  p193 : σ (.n (val% «aggregate_claims» "s32#0")) = P.w * gen ^ m
  g35 : σ (.n (val% «aggregate_claims» "s12#1")) = 1 + gen ^ m
  g36 : σ (.n (val% «aggregate_claims» "s12#2")) = 1
  g102 : σ (.n (val% «aggregate_claims» "s22#1")) = 1 + gen ^ m
  g103 : σ (.n (val% «aggregate_claims» "s22#2")) = 1
  g191 : σ (.n (val% «aggregate_claims» "s31#1")) = 1 + gen ^ m
  g192 : σ (.n (val% «aggregate_claims» "s31#2")) = 1
  bsArgs : [σ (.n (val% «aggregate_claims» "fs_perm.nxt[8]")), σ (.n (val% «aggregate_claims» "fs_perm.nxt[9]")), σ (.n (val% «aggregate_claims» "fs_perm.nxt[10]")), σ (.n (val% «aggregate_claims» "fs_perm.nxt[11]")), σ (.n (val% «aggregate_claims» "fs_perm.nxt[12]")), σ (.n (val% «aggregate_claims» "fs0~7")), σ (.n (val% «aggregate_claims» "bc_running@1")),
    σ (.n (val% «aggregate_claims» "bc_point")), σ (.n (val% «aggregate_claims» "tabs"))] = capOf (aggN cs h.lambdaGrindNonce) ++ [P.msgs * gen, claimAt cs h m, P.pt, tabs]
  bsRets : [σ (.n (val% «aggregate_claims» "fs0")), σ (.n (val% «aggregate_claims» "fs1")), σ (.n (val% «aggregate_claims» "fs2")), σ (.n (val% «aggregate_claims» "fs3")), σ (.n (val% «aggregate_claims» "fs4")), σ (.n (val% «aggregate_claims» "bc_running@2"))] =
    (aggRun cs h).2.cap ++ [(aggRun cs h).1.2]
  /-- The inlined grind's atoms are exact (its hints the word's windows). -/
  gexact : ∀ a ∈ aggGrindA, a.Exact rd σ
  /-- The inlined grind's table reads are table words. -/
  gptrs : ∀ p ∈ gcPtrs 2 aggGo, ∃ e < 2 ^ 11, σ p = tabs * gen ^ e

/-- **`aggregate_claims`' honest valuation** on `m` children whose words the memory holds, the
hints of an accepting batching and the honest memory at its buffers `P`. -/
theorem agg_core {m : ℕ} {cpi cfresh ccarried dst tabs : E}
    {cs : List ChildClaims} (hcl : cs.length = m)
    (hcw : ∀ c (hc : c < cs.length), ChildWordsAt rd cpi cfresh ccarried c cs[c])
    {h : BatchingHints} {out : BytecodeClaim} (hrl : h.sumcheckMessages.length = 23)
    (hb : Batch.batchCore cs h = some out) {P : AggPtrs} (hmem : AggMem rd cfresh ccarried dst cs h P)
    (hrc : ∀ v ≤ 11, ∀ e < 2 ^ v, ∃ y t1 t2 : E, LoadHolds rd (gen ^ e) 0 t1 ∧
      wBound v = gen ^ e * y ∧ LoadHolds rd y 0 t2)
    (ht : WinTabs rd tabs) :
    AggVals rd (aggσ rd m cpi cfresh ccarried dst tabs P cs h) m cpi cfresh ccarried dst tabs P cs h := by
  subst hcl
  obtain ⟨hout, hpow, hfin⟩ := batch_out hb
  subst hout
  -- the checks
  have hok := agg_ok
  simp only [aggOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hparams⟩, hseed⟩, hp0⟩, hz3⟩, -⟩,
    hg33⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hc99⟩, -⟩, hc100⟩, -⟩, hg34⟩,
    -⟩, -⟩, -⟩, -⟩, hpt1⟩, hc189⟩, -⟩, hg35⟩, -⟩, -⟩, -⟩, -⟩,
    -⟩, -⟩ := hok
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at hseed hz3 hpt1
  have hcok := aggc_ok
  simp only [aggCOk, Bool.and_eq_true, Option.isSome_iff_exists] at hcok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c', hchk⟩, hneeds⟩, -⟩, hll⟩, hhints⟩, -⟩, hcallsIn⟩, hm42⟩,
    hm105⟩, hm193⟩, hm195⟩, hg109⟩, hm94⟩, hadd⟩ := hcok
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hneeds
  simp only [List.all_eq_true, List.mem_range] at hadd
  simp only [List.all_eq_true, decide_eq_true_eq] at hll hhints hcallsIn
  have hS := agg_stores
  have hbody := agg_shape
  -- the honest run
  obtain ⟨SF, hSF⟩ := bsRun_cap h.sumcheckMessages
    (Batch.batchedClaim cs (aggLam cs h.lambdaGrindNonce).1) (aggLam cs h.lambdaGrindNonce).2
    (by intro h0; rw [h0] at hrl; simp at hrl)
  have hres2 : (aggRun cs h).2 = ⟨capOf SF, []⟩ := hSF
  have hptl : (aggRun cs h).1.1.length = 23 := by rw [aggRun, bsRun_len, hrl]
  -- the valuation
  let w : ℕ → E := aggOrc P h (aggRun cs h) (cellsOfState (aggN cs h.lambdaGrindNonce) false 1)
  let args : List E := [gen ^ cs.length, cpi, cfresh, ccarried, dst, tabs]
  obtain ⟨σ, hσ⟩ : ∃ σ : Val, σ = aggσ rd cs.length cpi cfresh ccarried dst tabs P cs h := ⟨_, rfl⟩
  rw [← hσ]
  have hσ' : σ = B1.Val.ofArgs (ev rd w args (Fn.body fn% «aggregate_claims»)) := hσ
  obtain ⟨-, -, hgs⟩ := ev_spec rd w (Fn.body fn% «aggregate_claims») args hchk
  rw [show args.length = 6 from rfl, ← hσ', hS] at hgs
  have hmemP : ∀ s ∈ aggP, s ∈ Fn.body fn% «aggregate_claims» := fun s hs => by
    rw [hbody]; exact List.mem_append_left _ hs
  have hg : ∀ a ∈ atomsIn aggP, Good rd aggStores w σ a := fun a ha =>
    hgs (.atom a) (hmemP _ (atom_mem_of_atomsIn ha))
  have par : ∀ i (hi : i < 6), σ (.n i) = args.getD i 0 := fun i hi => by
    rw [hσ']; exact ev_params rd _ (l := args) hchk (by simp [args]; omega)
  have e0 : σ (.n (val% «aggregate_claims» "n_children_g")) = gen ^ cs.length := par 0 (by omega)
  have e1 : σ (.n (val% «aggregate_claims» "child_pi")) = cpi := par 1 (by omega)
  have e2 : σ (.n (val% «aggregate_claims» "child_fresh")) = cfresh := par 2 (by omega)
  have e3 : σ (.n (val% «aggregate_claims» "child_carried")) = ccarried := par 3 (by omega)
  have e4 : σ (.n (val% «aggregate_claims» "defer_stmt")) = dst := par 4 (by omega)
  have e5 : σ (.n (val% «aggregate_claims» "tabs")) = tabs := par 5 (by omega)
  -- the hints and the sumcheck's returns
  have hint : ∀ a ∈ aggHintsA, Good rd aggStores w σ a := fun a ha => hg a (hhints a ha)
  simp only [aggHintsA, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Good] at hint
  obtain ⟨h6, h7, h8, h9, h33, h98, h107, h116, h188⟩ := hint
  have v6 : σ (.n (val% «aggregate_claims» "bc_msgs")) = P.msgs := by rw [h6]; rfl
  have v7 : σ (.n (val% «aggregate_claims» "bytecode_star")) = h.finalBytecodeValue := by rw [h7]; rfl
  have v8 : σ (.n (val% «aggregate_claims» "fresh_row")) = P.lf := by rw [h8]; rfl
  have v9 : σ (.n (val% «aggregate_claims» "carried_row")) = P.lc := by rw [h9]; rfl
  have v33 : σ (.n (val% «aggregate_claims» "absorb")) = P.absorb := by rw [h33]; rfl
  have v98 : σ (.n (val% «aggregate_claims» "bc_chain")) = P.chain := by rw [h98]; rfl
  have v107 : σ (.n (val% «aggregate_claims» "bc_point")) = P.pt := by rw [h107]; rfl
  have v116 : σ (.n (val% «aggregate_claims» "bc_point1")) = P.pt1 := by rw [h116]; rfl
  have v188 : σ (.n (val% «aggregate_claims» "bc_wsum")) = P.w := by rw [h188]; rfl
  have hret : GoodS rd aggStores w σ (.call fn_idx% «batch_sumcheck__L23»
      [.n (val% «aggregate_claims» "fs_perm.nxt[8]"), .n (val% «aggregate_claims» "fs_perm.nxt[9]"), .n (val% «aggregate_claims» "fs_perm.nxt[10]"), .n (val% «aggregate_claims» "fs_perm.nxt[11]"), .n (val% «aggregate_claims» "fs_perm.nxt[12]"), .n (val% «aggregate_claims» "fs0~7"), .n (val% «aggregate_claims» "bc_running@1"), .n (val% «aggregate_claims» "bc_point"), .n (val% «aggregate_claims» "tabs")]
      [.n (val% «aggregate_claims» "fs0"), .n (val% «aggregate_claims» "fs1"), .n (val% «aggregate_claims» "fs2"), .n (val% «aggregate_claims» "fs3"), .n (val% «aggregate_claims» "fs4"), .n (val% «aggregate_claims» "bc_running@2")]) := by
    obtain ⟨s, hs, he⟩ := List.any_eq_true.mp (hcallsIn (.call fn_idx% «batch_sumcheck__L23»
      [.n (val% «aggregate_claims» "fs_perm.nxt[8]"), .n (val% «aggregate_claims» "fs_perm.nxt[9]"), .n (val% «aggregate_claims» "fs_perm.nxt[10]"), .n (val% «aggregate_claims» "fs_perm.nxt[11]"), .n (val% «aggregate_claims» "fs_perm.nxt[12]"), .n (val% «aggregate_claims» "fs0~7"), .n (val% «aggregate_claims» "bc_running@1"), .n (val% «aggregate_claims» "bc_point"), .n (val% «aggregate_claims» "tabs")]
      [.n (val% «aggregate_claims» "fs0"), .n (val% «aggregate_claims» "fs1"), .n (val% «aggregate_claims» "fs2"), .n (val% «aggregate_claims» "fs3"), .n (val% «aggregate_claims» "fs4"), .n (val% «aggregate_claims» "bc_running@2")])
      (by simp [aggCalls]))
    rw [← stmtEqb_sound he]
    exact hgs s (hmemP s hs)
  simp only [GoodS, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hret
  obtain ⟨r110, r111, r112, r113, r114, r115⟩ := hret
  have v115 : σ (.n (val% «aggregate_claims» "bc_running@2")) = (aggRun cs h).1.2 := by rw [r115]; rfl
  -- the products
  have hP : ∀ a ∈ (atomsIn aggP).filter pureB, a.Holds rd σ := pure_holds hg
  have p42 : σ (.n (val% «aggregate_claims» "absorbed")) = P.absorb * (gen ^ cs.length) ^ 13 := by
    rw [monoIs_sound hm42 hP, v33, e0]
  have p105 : σ (.n (val% «aggregate_claims» "bc_end")) = P.chain * (gen ^ cs.length) ^ 2 := by
    rw [monoIs_sound hm105 hP, v98, e0]
  have p193 : σ (.n (val% «aggregate_claims» "s32#0")) = P.w * gen ^ cs.length := by rw [isMul_sound hm193 hP, v188, e0]
  -- the loads
  have hg' : ∀ a ∈ aggA, Good rd aggStores w σ a := fun a ha => hg a (mem_aggA.mp ha).1
  have hnS : ∀ a ∈ aggA, a ∉ aggStores := fun a ha => (mem_aggA.mp ha).2
  have hokA := aggAbs_ok cs
  have hlast := hmem.absorb cs.length le_rfl
  rw [absSt_last rfl] at hlast
  have hchm := hmem.chain cs.length le_rfl
  have L43 : ∀ k (hk : k < 13), σ (.n (40 + k)) = (rowW (aggAbs cs)).getD k 0 ∧
      (Atom.load (.n (40 + k)) (.n (val% «aggregate_claims» "absorbed")) k).Holds rd σ := fun k hk => by
    have hm : Atom.load (.n (40 + k)) (.n (val% «aggregate_claims» "absorbed")) k ∈ aggA := hll _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))))))
    refine load_of_good (hnS _ hm) (hg' _ hm) ?_
    rw [p42, List.getD_eq_getElem _ _ (by rw [rowW_length hokA]; exact hk)]
    exact hlast k (by rw [rowW_length hokA]; exact hk)
  have L73 : σ (.n (val% «aggregate_claims» "s16.e.s1#0")) = h.lambdaGrindNonce ∧ (Atom.load (.n (val% «aggregate_claims» "s16.e.s1#0")) (.n (val% «aggregate_claims» "bc_msgs")) 0).Holds rd σ := by
    have hm : Atom.load (.n (val% «aggregate_claims» "s16.e.s1#0")) (.n (val% «aggregate_claims» "bc_msgs")) 0 ∈ aggA := hll _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_singleton_self _))))))
    refine load_of_good (hnS _ hm) (hg' _ hm) ?_
    rw [v6]
    exact hmem.msgs 0 (by simp)
  have L106 : σ (.n (val% «aggregate_claims» "bc_running@1")) = claimAt cs h cs.length ∧ (Atom.load (.n (val% «aggregate_claims» "bc_running@1")) (.n (val% «aggregate_claims» "bc_end")) 1).Holds rd σ := by
    have hm : Atom.load (.n (val% «aggregate_claims» "bc_running@1")) (.n (val% «aggregate_claims» "bc_end")) 1 ∈ aggA := hll _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_singleton_self _)))))
    refine load_of_good (hnS _ hm) (hg' _ hm) ?_
    rw [p105]
    exact hchm 1 (by simp)
  have L118 : ∀ k (hk : k < 23), σ (.n (179 + 3 * k)) = (aggRun cs h).1.1.getD k 0 ∧
      (Atom.load (.n (179 + 3 * k)) (.n (val% «aggregate_claims» "bc_point")) k).Holds rd σ := fun k hk => by
    have hm : Atom.load (.n (179 + 3 * k)) (.n (val% «aggregate_claims» "bc_point")) k ∈ aggA := hll _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))))
    refine load_of_good (hnS _ hm) (hg' _ hm) ?_
    rw [v107, List.getD_eq_getElem _ _ (by rw [hptl]; exact hk)]
    exact hmem.pt k (by rw [hptl]; exact hk)
  have L194 : σ (.n (val% «aggregate_claims» "s32#1")) = weightAt cs h cs.length ∧ (Atom.load (.n (val% «aggregate_claims» "s32#1")) (.n (val% «aggregate_claims» "s32#0")) 0).Holds rd σ := by
    have hm : Atom.load (.n (val% «aggregate_claims» "s32#1")) (.n (val% «aggregate_claims» "s32#0")) 0 ∈ aggA := hll _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_singleton_self _)))
    refine load_of_good (hnS _ hm) (hg' _ hm) ?_
    rw [p193]
    exact hmem.w cs.length le_rfl
  have L196 : ∀ k (hk : k < 23), σ (.n (val% «aggregate_claims» "s33.u0.s0#0" + k)) = (aggRun cs h).1.1.getD k 0 ∧
      (Atom.load (.n (val% «aggregate_claims» "s33.u0.s0#0" + k)) (.n (val% «aggregate_claims» "bc_point")) k).Holds rd σ := fun k hk => by
    have hm : Atom.load (.n (val% «aggregate_claims» "s33.u0.s0#0" + k)) (.n (val% «aggregate_claims» "bc_point")) k ∈ aggA := hll _ (List.mem_append_right _
      (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))
    refine load_of_good (hnS _ hm) (hg' _ hm) ?_
    rw [v107, List.getD_eq_getElem _ _ (by rw [hptl]; exact hk)]
    exact hmem.pt k (by rw [hptl]; exact hk)
  -- the atoms but the stores and the inlined grind's
  have hat' : ∀ a ∈ aggA, a ∉ aggGrindA → a.Holds rd σ := by
    intro a0 ha0 hng0
    refine atoms_holds (atoms := [a0]) (fun b hb => by rw [List.mem_singleton.mp hb]; exact hg' a0 ha0)
      (fun a ha hns => Or.inl ?_) a0 List.mem_cons_self
    rw [List.mem_singleton.mp ha] at hns ⊢
    rcases hneeds a0 ha0 with (((hx | hx) | rfl) | hx)
    · rw [hns] at hx; exact absurd hx (by simp)
    · simp only [aggLoads, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with (((((⟨k, hk, rfl⟩ | rfl) | rfl) | ⟨k, hk, rfl⟩) | rfl) | ⟨k, hk, rfl⟩)
      · exact (L43 k hk).2
      · exact L73.2
      · exact L106.2
      · exact (L118 k hk).2
      · exact L194.2
      · exact (L196 k hk).2
    · show σ (.n (val% «aggregate_claims» "bc_running@2")) + σ (.n (val% «aggregate_claims» "s32#2")) = 0
      rw [isMul_sound hm195 hP, v115, v7, L194.1, weightAt_last rfl]
      exact e_add_eq_zero_iff.mpr hfin
    · exact absurd hx hng0
  -- the stores
  have hst0 := absSt_ok cs.length cs 0
  have hrow0 := hmem.absorb 0 (Nat.zero_le _)
  rw [pow_zero, one_pow, mul_one] at hrow0
  have r0 : ∀ k < 13, LoadHolds rd (σ (.n (val% «aggregate_claims» "absorb"))) k ((rowW (absSt cs.length cs 0)).getD k 0) :=
    fun k hk => by
      rw [v33, List.getD_eq_getElem _ _ (by rw [rowW_length hst0]; exact hk)]
      exact hrow0 k (by rw [rowW_length hst0]; exact hk)
  have hpack : ∀ j < 4, ∀ (x : V), packIn (atomsIn aggP) x (15 + 2 * j) = true →
      σ x = [gen ^ cs.length, 0, 0, 0].getD j 0 →
      LoadHolds rd (σ (.n (val% «aggregate_claims» "absorb"))) (5 + 2 * j) (σ (.n (15 + 2 * j))) ∧
        LoadHolds rd (σ (.n (val% «aggregate_claims» "absorb"))) (6 + 2 * j) (σ (.n (16 + 2 * j))) := by
    intro j hj x hpb hx
    have hpc := pack_cells hpb hg
    have hr := Keccak.rateCell_scalar (absSt cs.length cs 0).pend j (by rw [absSt_zero]; simp; omega)
    have hpj : (absSt cs.length cs 0).pend[j]'(by rw [absSt_zero]; simp; omega) =
        ([gen ^ cs.length, 0, 0, 0].getD j 0, dsObserve) := by
      simp only [absSt_zero]
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
    rw [hpj, ← hx, ← hpc] at hr
    simp only [Prod.ext_iff] at hr
    have a := r0 (5 + 2 * j) (by omega)
    have b' := r0 (5 + (2 * j + 1)) (by omega)
    rw [rowW_getD_rate hst0 (by omega), hr.1] at a
    rw [rowW_getD_rate hst0 (by omega), hr.2, show 5 + (2 * j + 1) = 6 + 2 * j by omega,
      show 15 + 2 * j + 1 = 16 + 2 * j by omega] at b'
    exact ⟨a, b'⟩
  have hpackZ : ∀ j < 3, LoadHolds rd (σ (.n (val% «aggregate_claims» "absorb"))) (5 + 2 * (j + 1)) (σ (.n (15 + 2 * (j + 1)))) ∧
      LoadHolds rd (σ (.n (val% «aggregate_claims» "absorb"))) (6 + 2 * (j + 1)) (σ (.n (16 + 2 * (j + 1)))) := by
    intro j hj
    obtain ⟨hc, hp⟩ := hz3 j hj
    refine hpack (j + 1) (by omega) (.n (17 + 2 * j))
      (by rw [show 15 + 2 * (j + 1) = 17 + 2 * j by omega]; exact hp) ?_
    rw [const_good hc hg, word_zero]
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> rfl
  have hch0 := hmem.chain 0 (Nat.zero_le _)
  rw [pow_zero, one_pow, mul_one] at hch0
  have hdst := hmem.dst
  have hdl : (aggOut cs h).toWords.length = 24 := by simp [aggOut, BytecodeClaim.toWords, hptl]
  have hstores : ∀ a ∈ aggStores, a.Holds rd σ := by
    intro a haS
    simp only [aggStores, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
      List.mem_cons, List.not_mem_nil, or_false] at haS
    rcases haS with ((((((⟨i, hi, rfl⟩ | ⟨j, hj, rfl | rfl⟩) | (rfl | rfl)) | ⟨k, hk, rfl⟩) | rfl) |
      ⟨k, hk, rfl⟩) | rfl)
    · show LoadHolds rd (σ (.n (val% «aggregate_claims» "absorb"))) i (σ (.n (10 + i)))
      have e := r0 i (by omega)
      rw [rowW_getD_cap hst0 hi, absSt_zero, ← seed_cells i hi, ← const_good (hseed i hi).1 hg] at e
      exact e
    · rcases (show j = 0 ∨ 0 < j by omega) with rfl | hj0
      · exact (hpack 0 (by omega) (.n (val% «aggregate_claims» "n_children_g")) hp0 (by rw [e0]; rfl)).1
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        exact (hpackZ j' (by omega)).1
    · rcases (show j = 0 ∨ 0 < j by omega) with rfl | hj0
      · exact (hpack 0 (by omega) (.n (val% «aggregate_claims» "n_children_g")) hp0 (by rw [e0]; rfl)).2
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        exact (hpackZ j' (by omega)).2
    · show LoadHolds rd (σ (.n (val% «aggregate_claims» "bc_chain"))) 0 (σ (.n (val% «aggregate_claims» "s20#0")))
      have e := hch0 0 (by simp)
      rw [v98, const_good hc99 hg, word_one]
      simpa using e
    · show LoadHolds rd (σ (.n (val% «aggregate_claims» "bc_chain"))) 1 (σ (.n (val% «aggregate_claims» "s21#0")))
      have e := hch0 1 (by simp)
      rw [v98, const_good hc100 hg, word_zero]
      simpa [claimAt_zero] using e
    · show LoadHolds rd (σ (.n (val% «aggregate_claims» "bc_point1"))) k (σ (.n (180 + 3 * k)))
      have e := hmem.pt1 k (by rw [List.length_map, hptl]; exact hk)
      rw [List.getElem_map, ← List.getD_eq_getElem _ 0] at e
      rw [v116, add_sound (hadd k hk) hP, const_good (hpt1 k hk).1.1.1 hg, word_one, (L118 k hk).1]
      exact e
    · show LoadHolds rd (σ (.n (val% «aggregate_claims» "bc_wsum"))) 0 (σ (.n (val% «aggregate_claims» "s30#0")))
      have e := hmem.w 0 (Nat.zero_le _)
      rw [pow_zero, mul_one, weightAt_zero] at e
      rw [v188, const_good hc189 hg, word_zero]
      exact e
    · show LoadHolds rd (σ (.n (val% «aggregate_claims» "defer_stmt"))) k (σ (.n (val% «aggregate_claims» "s33.u0.s0#0" + k)))
      have e := hdst k (by rw [hdl]; omega)
      rw [← List.getD_eq_getElem _ 0] at e
      rw [e4, (L196 k hk).1]
      have : (aggOut cs h).toWords.getD k 0 = (aggRun cs h).1.1.getD k 0 := by
        rw [aggOut, BytecodeClaim.toWords, List.getD_append _ _ _ _ (by rw [hptl]; exact hk)]
      rw [this] at e
      exact e
    · show LoadHolds rd (σ (.n (val% «aggregate_claims» "defer_stmt"))) 23 (σ (.n (val% «aggregate_claims» "bytecode_star")))
      have e := hdst 23 (by rw [hdl]; omega)
      rw [← List.getD_eq_getElem _ 0] at e
      rw [e4, v7]
      have : (aggOut cs h).toWords.getD 23 0 = h.finalBytecodeValue := by
        rw [aggOut, BytecodeClaim.toWords, List.getD_append_right _ _ _ _ (by rw [hptl]), hptl]
        rfl
      rw [this] at e
      exact e
  have hat0 : ∀ a ∈ aggA0, a.Holds rd σ := fun a ha => by
    obtain ⟨ha, hng⟩ := mem_aggA0.mp ha
    by_cases haS : a ∈ aggStores
    · exact hstores a haS
    · exact hat' a (mem_aggA.mpr ⟨ha, haS⟩) hng
  have hok0 := agg_ok0
  simp only [aggOk0, Bool.and_eq_true] at hok0
  obtain ⟨⟨⟨hk, hrin⟩, hnA⟩, hkn⟩ := hok0
  -- the last row's permutation
  have hin := rowIn_sound hrin hat0
  have hout1 := DupSpec.keccak_facts (keccak_sound hk hat0)
  rw [hin, ← rowRel_perm (rowRel_of_reads hokA (by rw [p42]; exact hlast))] at hout1
  have o : ∀ c (hc : c < 13), σ (.n (57 + c)) = cellsOfState (aggAbs cs).perm false ⟨c, hc⟩ :=
    fun c hc => by
      have := hout1 c hc
      rwa [show aggKo.getD c default = .n (57 + c) by
        simp [aggKo, List.getD_eq_getElem?_getD, hc]] at this
  -- the nonce's permutation
  have hnh := allIn_holds hnA hat0 (coreProgram.Rel rd) (fun _ => True)
  rw [aggNonceA_eq, holdsList_append, holds_fsNonceT, holds_padRunT] at hnh
  obtain ⟨⟨-, hpk⟩, ⟨-, h77, h78, h79, h80⟩, -⟩ := hnh
  obtain ⟨h74, h75⟩ := hpk
  have hpendm : (aggAbs cs).pend.length = 4 := by
    rw [← absSt_last rfl]; exact absSt_pend (m := cs.length) hcw cs.length le_rfl
  have hnin : aggNi.map σ = [σ (.n (val% «aggregate_claims» "s16.e.s1#0")), word 0 dsPowNonce, 0, 0, 0, 0, 0, 0] ++
      capOf (aggAbs cs).perm := by
    simp only [aggNi, permIns, List.take, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, h74, h75, h77, h78, h79, h80, capOf, o 8 (by omega), o 9 (by omega),
      o 10 (by omega), o 11 (by omega), o 12 (by omega)]
    rfl
  have hnout := DupSpec.keccak_facts (keccak_sound hkn hat0)
  rw [hnin, ← nonce_ins (s := aggAbs cs) hpendm, L73.1, ← aggN] at hnout
  have q : ∀ c (hc : c < 13), σ (.n (78 + c)) =
      cellsOfState (aggN cs h.lambdaGrindNonce) false ⟨c, hc⟩ :=
    fun c hc => by
      have := hnout c hc
      rwa [show aggNo.getD c default = .n (78 + c) by
        simp [aggNo, List.getD_eq_getElem?_getD, hc]] at this
  have v81 : σ (.n (val% «aggregate_claims» "fs_perm.nxt[0]")) = lamA cs h := by
    rw [q 0 (by omega), lamA, Keccak.challengeOf_cells]
    rfl
  have q1 : σ (.n (val% «aggregate_claims» "fs_perm.nxt[1]")) = cellsOfState (aggN cs h.lambdaGrindNonce) false 1 := q 1 (by omega)
  -- the inlined grind
  have hwin : ∀ j ≤ gcW 2, w (aggGo + j) = gcWin 2 (σ (.n (val% «aggregate_claims» "fs_perm.nxt[1]"))) j :=
    fun j hj => by rw [q1]; exact aggOrc_win P h (aggRun cs h) _ j hj
  have ht' : WinTabs rd (σ (.n (val% «aggregate_claims» "tabs"))) := by rw [e5]; exact ht
  have hgr := agg_grind_holds hg agg_stores_grind hrc ht' hwin (by rw [q1]; exact agg_pow hpow)
  have gX := gcInline_exact_of_good (by decide) (by decide) (by decide) (agg_grind_good hg) agg_stores_grind
    hrc ht' hwin
  have gP := gcPtrs_of_good (by decide) (by decide) (by decide) (agg_grind_good hg) agg_stores_grind
    hrc ht' hwin
  rw [e5] at gP
  have hat : ∀ a ∈ atomsIn aggP, a.Holds rd σ := fun a ha => by
    by_cases hga : a ∈ aggGrindA
    · exact hgr a hga
    · exact hat0 a (mem_aggA0.mpr ⟨ha, hga⟩)
  obtain ⟨g35, g36⟩ := guardOk_vals hg33 hat
  obtain ⟨g102, g103⟩ := guardOk_vals hg34 hat
  obtain ⟨g191, g192⟩ := guardOk_vals hg35 hat
  refine ⟨hat, e0, e1, e2, e3, e4, e5, v6, v7, v8, v9, v33, v81,
    by rw [isMul_sound hm94 hP, v81], v98, v107, v116, v188, p42, p105, p193,
    by rw [g35, e0], g36, by rw [g102, e0], g103, by rw [g191, e0], g192, ?_, ?_,
    fun a ha => gX a (by rw [← aggGrindA_eq]; exact List.mem_map_of_mem ha), gP⟩
  · rw [q 8 (by omega), q 9 (by omega), q 10 (by omega), q 11 (by omega), q 12 (by omega),
      genMul_sound hg109 hP, v6, L106.1, v107, e5]
    rfl
  · rw [r110, r111, r112, r113, r114, r115]
    show [(aggRun cs h).2.cap.getD 0 0, (aggRun cs h).2.cap.getD 1 0,
      (aggRun cs h).2.cap.getD 2 0, (aggRun cs h).2.cap.getD 3 0,
      (aggRun cs h).2.cap.getD 4 0, (aggRun cs h).1.2] = _
    rw [hres2]
    rfl

end
end LeanVM.Guest.B1.Main
