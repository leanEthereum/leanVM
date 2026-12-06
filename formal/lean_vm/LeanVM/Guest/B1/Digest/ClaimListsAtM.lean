/-
  LeanVM.Guest.B1.Digest.ClaimListsAtM

  `child_claim_list_digest`'s honest shape and words on either walk: the hint `child_mono = g` takes
  the gap walk `child_claim_list_mono`, any other hint `h` with `h + g` nonzero in `K` the walk by
  hinted indices `child_claim_list_any` (the honest prover hints `count 0 = 1` there).
-/

module

import LeanVM.Guest.B1.Digest.ClaimListAtTB
public import LeanVM.Guest.B1.Digest.MonoAt
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.child_claim_list_digest
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Digest.ChildListAt
public import LeanVM.Guest.B1.Digest.ChildDigest
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.Digest.ClaimListCChk
public import LeanVM.Guest.Budget.Bounded
import LeanVM.Guest.B1.Digest.ClaimListCLast
import LeanVM.Guest.Value.FieldBits

/-!
# A child's claim list, on either walk

`ccQH n h`: `ccQ n` with the hint `h` at `v29`. `ccCallsM mono n`, `ccTsM mono n`: `list_split`,
then `child_claim_list_mono` (by `monoHonest n`) or `child_claim_list_any` (by `anyHonest n`).
`list_split_nB`: `list_split` on `g^n` within its static bound (a hypothesis, `TotalLe`).
`ccBM fs SB mono n`: the words, `monoB` or `anyB` after `list_split`. The placed completeness on
either walk is `ClaimListsAtMP.lean`'s.
-/

/-!
# A child's claim list, placed

The body is a branch on `n = 0` between two runs (`ccd_body`). The empty list's arm
hashes the empty string (`ccz_core`: the evaluated valuation, its atoms holding). The nonempty
list's arm (`ccElse`) calls `list_split`, hints `child_mono`, and branches on `child_mono + g`:
the honest prover hints `0`, so the run takes the walk by hinted indices, a call of
`child_claim_list_any`. Either walk is sound
(`child_claim_list_digest_sound`); completeness picks its own hints.

`ccQ n σ`: the list's length `g^n` at `v4`; when `n ≠ 0`, `list_split`'s returns `g^a`, `g^b`, `g^c`
at `v26`, `v27`, `v28` (`n = 136a + 17b + c`), the hint `0` at `v29`. `ccCalls n`: none for the
empty list; `list_split`, `child_claim_list_any`. `ccBufs n`: none (`child_claim_list_any` places
the chain buffer). `ccTs n`: `child_claim_list_any`'s tree of honest shape `anyHonest n`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd
open LeanVM.Guest.B1 (CompleteAtD CompleteAtDT KidsDT Returns Kid DisjL Within
  regionsOk_of LowDef)
open LeanVM.Guest.B1.Main (Layout MemL RegionL memL_append)
open LeanVM.Guest.B1.Da (SlOk slEvs_holds exists_of_length_succ)
open LeanVM.Guest.Budget (NodeHonest)

@[expose] public section

/-! ## The path -/

/-- The head of `child_claim_list_digest`'s body: `n_g + 1`. -/
def ccdHead : List Stmt := [.atom (.const (.n (val% «child_claim_list_digest» "s1#0")) (word 1 0)), .atom (.add (.n (val% «child_claim_list_digest» "s1#1")) (.n (val% «child_claim_list_digest» "n_g")) (.n (val% «child_claim_list_digest» "s1#0")))]

/-- The final copies of `child_claim_list_digest`. -/
def ccdTail : List Stmt := [.atom (.copy (.n (val% «child_claim_list_digest» "s2#0")) (.n (val% «child_claim_list_digest» "digest[0]"))), .atom (.copy (.n (val% «child_claim_list_digest» "s2#0[1]")) (.n (val% «child_claim_list_digest» "digest[1]")))]

/-- The nonempty arm before its branch: `list_split`, the hint `child_mono`, `child_mono + g`. -/
def ccE4 : List Stmt :=
  [.call fn_idx% «list_split» [.n (val% «child_claim_list_digest» "n_g")] [.n (val% «child_claim_list_digest» "bigs"), .n (val% «child_claim_list_digest» "groups"), .n (val% «child_claim_list_digest» "rest")],
    .atom (.hint (.witness "child_mono" (.stack [.n (val% «child_claim_list_digest» "mono")]))),
    .atom (.const (.n (val% «child_claim_list_digest» "s1.e.s2#0")) (word 2 0)), .atom (.add (.n (val% «child_claim_list_digest» "s1.e.s2#1")) (.n (val% «child_claim_list_digest» "mono")) (.n (val% «child_claim_list_digest» "s1.e.s2#0")))]

/-- The gap walk's arm. -/
def ccMonoArm : List Stmt :=
  [.call fn_idx% «child_claim_list_mono» [.n (val% «child_claim_list_digest» "entries_ptr"), .n (val% «child_claim_list_digest» "region"), .n (val% «child_claim_list_digest» "base"), .n (val% «child_claim_list_digest» "limit_g"), .n (val% «child_claim_list_digest» "bigs"), .n (val% «child_claim_list_digest» "groups"), .n (val% «child_claim_list_digest» "rest")] [.n (val% «child_claim_list_digest» "d0@1"), .n (val% «child_claim_list_digest» "d1@1")],
    .atom (.copy (.n (val% «child_claim_list_digest» "digest[0]")) (.n (val% «child_claim_list_digest» "d0@1"))), .atom (.copy (.n (val% «child_claim_list_digest» "digest[1]")) (.n (val% «child_claim_list_digest» "d1@1")))]

/-- The walk by hinted indices' arm. -/
def ccAnyArm : List Stmt :=
  [.call fn_idx% «child_claim_list_any» [.n (val% «child_claim_list_digest» "entries_ptr"), .n (val% «child_claim_list_digest» "region"), .n (val% «child_claim_list_digest» "base"), .n (val% «child_claim_list_digest» "limit_g"), .n (val% «child_claim_list_digest» "bigs"), .n (val% «child_claim_list_digest» "groups"), .n (val% «child_claim_list_digest» "rest")] [.n (val% «child_claim_list_digest» "d0@2"), .n (val% «child_claim_list_digest» "d1@2")],
    .atom (.copy (.n (val% «child_claim_list_digest» "digest[0]")) (.n (val% «child_claim_list_digest» "d0@2"))), .atom (.copy (.n (val% «child_claim_list_digest» "digest[1]")) (.n (val% «child_claim_list_digest» "d1@2")))]

/-- The nonempty arm. -/
def ccElse : List Stmt := ccE4 ⧺ [.ite (.n (val% «child_claim_list_digest» "s1.e.s2#1")) ccMonoArm ccAnyArm]

theorem ccd_body : Fn.body fn% «child_claim_list_digest» =
    ccdHead ++ .ite (.n (val% «child_claim_list_digest» "s1#1")) cc25Zero ccElse :: (ccdTail ⧺ [.ret [.n (val% «child_claim_list_digest» "s2#0"), .n (val% «child_claim_list_digest» "s2#0[1]")]]) := by
  rw [child_claim_list_digest_shape]; rfl

theorem cc25Zero_straight : cc25Zero.all Main.Stmt.straight = true := by decide +kernel

theorem cc25Zero_parts : cc25Zero.filterMap Main.Stmt.allocSz = [] ∧
    cc25Zero.filterMap Main.Stmt.addrS = [] ∧ cc25Zero.filterMap Main.Stmt.callS = [] ∧
    cc25Zero.filterMap B1.Stmt.loadS = [] ∧ cc25Zero.all isAtomS = true := by decide +kernel

theorem ccd_loop : coreProgram.loop fn_idx% «child_claim_list_digest» = false := by
  rw [Program.loop_of_find? find_child_claim_list_digest]; decide +kernel

theorem ccd_param (σ : Val) : (Fn.params fn% «child_claim_list_digest»).map σ =
    [σ (.n (val% «child_claim_list_digest» "entries_ptr")), σ (.n (val% «child_claim_list_digest» "region")), σ (.n (val% «child_claim_list_digest» "base")), σ (.n (val% «child_claim_list_digest» "limit_g")), σ (.n (val% «child_claim_list_digest» "n_g"))] := rfl

/-- A straight run, then a branch between straight arms, falls through. -/
theorem walk_pre_ite (σ : Val) (z n : List Stmt) (hz : z.all Main.Stmt.straight = true)
    (hn : n.all Main.Stmt.straight = true) (c : V) : ∀ pre : List Stmt,
    pre.all Main.Stmt.straight = true →
    walk σ (pre ⧺ [.ite c z n]) =
      .fall (pre.flatMap (Main.slEvs σ) ++ .inK c :: (if σ c = 0 then z else n).flatMap (Main.slEvs σ))
  | [], _ => by
    rw [List.nil_append, walk, walk1, walk]
    by_cases h : σ c = 0
    · simp only [h, ↓reduceIte, walk_straight_fall σ z hz, Out.pre, Out.seq, List.flatMap_nil,
        List.nil_append, List.append_nil, List.singleton_append]
    · simp only [h, ↓reduceIte, walk_straight_fall σ n hn, Out.pre, Out.seq, List.flatMap_nil,
        List.nil_append, List.append_nil, List.singleton_append]
  | s :: pre, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.cons_append, walk, walk_pre_ite σ z n hz hn c pre h.2, Main.walk1_straight σ s h.1,
      Out.seq, Out.pre, List.flatMap_cons, List.append_assoc]

/-! ## The empty list -/

/-- The empty list's run, evaluated. -/
noncomputable def ccZEval : List Stmt := ccdHead ⧺ cc25Zero ⧺ fillH 15 25 ⧺ ccdTail

/-- **The empty list's run, evaluated**: in order, no store, no side condition. -/
noncomputable def cczOk : Bool :=
  (chk 5 ccZEval).isSome && (storesOf 5 ccZEval).isEmpty &&
    (atomsIn ccZEval).all (fun a => !needsSide a)

theorem ccz_ok : cczOk = true := by decide +kernel

/-- The empty list's valuation. -/
noncomputable def cczσ (rd : Reader) (args : List E) : Val :=
  B1.Val.ofArgs (ev rd (fun _ => 0) args ccZEval)

variable {rd : Reader}

/-- **The empty list's valuation**: its atoms hold, it returns the empty string's digest. -/
theorem ccz_core (entries region base limit : E) :
    let σ := cczσ rd [entries, region, base, limit, gen ^ 0]
    (∀ a ∈ atomsIn ccZEval, a.Holds rd σ) ∧
      [σ (.n (val% «child_claim_list_digest» "entries_ptr")), σ (.n (val% «child_claim_list_digest» "region")), σ (.n (val% «child_claim_list_digest» "base")), σ (.n (val% «child_claim_list_digest» "limit_g")), σ (.n (val% «child_claim_list_digest» "n_g"))] = [entries, region, base, limit, gen ^ 0] ∧
      σ (.n (val% «child_claim_list_digest» "s1#1")) = 0 ∧ σ (.n (val% «child_claim_list_digest» "s1#1")) = gen ^ 0 + gen ^ 0 ∧
      [σ (.n (val% «child_claim_list_digest» "s2#0")), σ (.n (val% «child_claim_list_digest» "s2#0[1]"))] = digestCells (keccak256 (cellsBytes [])) := by
  intro σ
  have hz1 := cc25z_ok
  have hb1 := ccz_ok
  simp only [cc25ZOk, Bool.and_eq_true, decide_eq_true_eq] at hz1
  simp only [cczOk, Bool.and_eq_true] at hb1
  obtain ⟨⟨⟨-, hzc⟩, hz13⟩, hz14⟩ := hz1
  obtain ⟨⟨b12, b13⟩, b15⟩ := hb1
  have c5 : Stmt.atom (.const (.n (val% «child_claim_list_digest» "s1#0")) (word 1 0)) ∈ ccdHead := by simp [ccdHead]
  have a6 : Stmt.atom (.add (.n (val% «child_claim_list_digest» "s1#1")) (.n (val% «child_claim_list_digest» "n_g")) (.n (val% «child_claim_list_digest» "s1#0"))) ∈ ccdHead := by simp [ccdHead]
  have t36 : Stmt.atom (.copy (.n (val% «child_claim_list_digest» "s2#0")) (.n (val% «child_claim_list_digest» "digest[0]"))) ∈ ccdTail := by simp [ccdTail]
  have t37 : Stmt.atom (.copy (.n (val% «child_claim_list_digest» "s2#0[1]")) (.n (val% «child_claim_list_digest» "digest[1]"))) ∈ ccdTail := by simp [ccdTail]
  obtain ⟨c', hchk⟩ := Option.isSome_iff_exists.mp b12
  let args : List E := [entries, region, base, limit, gen ^ 0]
  obtain ⟨-, -, hgs⟩ := ev_spec rd (fun _ => 0) ccZEval args hchk
  rw [show args.length = 5 from rfl, List.isEmpty_iff.mp b13] at hgs
  have hg : ∀ a ∈ atomsIn ccZEval, Good rd [] (fun _ => 0) σ a := fun a ha =>
    hgs _ (cl_atom_mem ha)
  have hns : ∀ a ∈ atomsIn ccZEval, needsSide a = false := by
    intro a ha
    have := List.all_eq_true.mp b15 a ha
    simpa using this
  have hat : ∀ a ∈ atomsIn ccZEval, a.Holds rd σ :=
    atoms_holds hg fun a ha hn => absurd hn (by simp [hns a ha])
  have mH : ∀ s ∈ ccdHead, s ∈ ccZEval := fun s hs => by unfold ccZEval; simp [hs]
  have mZ : ∀ s ∈ cc25Zero, s ∈ ccZEval := fun s hs => by unfold ccZEval; simp [hs]
  have mT : ∀ s ∈ ccdTail, s ∈ ccZEval := fun s hs => by unfold ccZEval; simp [hs]
  have hatZ : ∀ a ∈ atomsIn cc25Zero, a.Holds rd σ := fun a ha =>
    hat a (cl_mem_atoms (mZ _ (cl_atom_mem ha)))
  have par : ∀ i (hi : i < 5), σ (.n i) = args.getD i 0 := fun i hi =>
    ev_params rd _ (l := args) hchk (by simp [args]; omega)
  have v5 : σ (.n (val% «child_claim_list_digest» "s1#0")) = word 1 0 := hat _ (cl_mem_atoms (mH _ c5))
  have v6 : σ (.n (val% «child_claim_list_digest» "s1#1")) = σ (.n (val% «child_claim_list_digest» "n_g")) + σ (.n (val% «child_claim_list_digest» "s1#0")) := hat _ (cl_mem_atoms (mH _ a6))
  have v36 : σ (.n (val% «child_claim_list_digest» "s2#0")) = σ (.n (val% «child_claim_list_digest» "digest[0]")) := hat _ (cl_mem_atoms (mT _ t36))
  have v37 : σ (.n (val% «child_claim_list_digest» "s2#0[1]")) = σ (.n (val% «child_claim_list_digest» "digest[1]")) := hat _ (cl_mem_atoms (mT _ t37))
  have v6' : σ (.n (val% «child_claim_list_digest» "s1#1")) = gen ^ 0 + gen ^ 0 := by
    rw [v6, v5, par 4 (by omega), word_one, pow_zero]; rfl
  have h60 : σ (.n (val% «child_claim_list_digest» "s1#1")) = 0 := by rw [v6']; exact e_add_eq_zero_iff.mpr rfl
  have hd := chain_final hzc rfl hatZ (pre := []) (n := 0) rfl
    (fun c => (cellsOfState_zero false c).symm)
  rw [hz13, hz14, show List.take (cc25ZSpec.len / 16) (cc25ZSpec.vals σ) = [] by
    simp [cc25ZSpec], List.nil_append] at hd
  refine ⟨hat, ?_, h60, v6', ?_⟩
  · rw [par 0 (by omega), par 1 (by omega), par 2 (by omega), par 3 (by omega), par 4 (by omega)]
    rfl
  · rw [v36, v37, digestCells, ← hd]

/-! ## The honest shape -/

/-- `child_claim_list_digest`'s words that end its callees' loops (`n = 136a + 17b + c`): the count
at `v4`; when `n ≠ 0`, `list_split`'s returns `g^a`, `g^b`, `g^c` at `v26`, `v27`, `v28`, the hint
`child_mono = 0` at `v29` (the walk by hinted indices). -/
def ccQ (n : ℕ) (σ : Val) : Prop :=
  σ (.n (val% «child_claim_list_digest» "n_g")) = gen ^ n ∧ (n ≠ 0 → σ (.n (val% «child_claim_list_digest» "bigs")) = gen ^ (n / 136) ∧ σ (.n (val% «child_claim_list_digest» "groups")) = gen ^ (n % 136 / 17) ∧
    σ (.n (val% «child_claim_list_digest» "rest")) = gen ^ (n % 17) ∧ σ (.n (val% «child_claim_list_digest» "mono")) = 0)

/-- `child_claim_list_digest`'s calls: none for the empty list; `list_split`,
`child_claim_list_any`. -/
def ccCalls (n : ℕ) (_ : Val) : List Call :=
  if n = 0 then [] else
    [⟨fn_idx% «list_split», [.n (val% «child_claim_list_digest» "n_g")], [.n (val% «child_claim_list_digest» "bigs"), .n (val% «child_claim_list_digest» "groups"), .n (val% «child_claim_list_digest» "rest")], true⟩,
      ⟨fn_idx% «child_claim_list_any», [.n (val% «child_claim_list_digest» "entries_ptr"), .n (val% «child_claim_list_digest» "region"), .n (val% «child_claim_list_digest» "base"), .n (val% «child_claim_list_digest» "limit_g"), .n (val% «child_claim_list_digest» "bigs"), .n (val% «child_claim_list_digest» "groups"), .n (val% «child_claim_list_digest» "rest")], [.n (val% «child_claim_list_digest» "d0@2"), .n (val% «child_claim_list_digest» "d1@2")], true⟩]

/-- No `HeapBuf` of its own: `child_claim_list_any` places the chain buffer. -/
def ccBufs (_ : ℕ) (_ : Val) : List ℕ := []

/-- `child_claim_list_any`'s tree of honest shape. -/
def ccTs (n : ℕ) : List (Tree → Prop) := [fun _ => True, anyHonest n]

end
end LeanVM.Guest.B1.Digest

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd
open LeanVM.Guest.B1 (CompleteAtD CompleteAtDT CompleteAtDTB KidsDTB kidsFromInT_of_kidsDTB
  kidsBoundL Returns Kid DisjL Within regionsOk_of LowDef)
open LeanVM.Guest.B1.Main (Layout MemL RegionL memL_append)
open LeanVM.Guest.B1.Da (exists_of_length_succ)
open LeanVM.Guest.Budget (NodeHonest)

@[expose] public section

/-! ## The honest shape -/

/-- `ccQ n` with the hint `child_mono = h`. -/
def ccQH (n : ℕ) (h : E) (σ : Val) : Prop :=
  σ (.n (val% «child_claim_list_digest» "n_g")) = gen ^ n ∧ (n ≠ 0 → σ (.n (val% «child_claim_list_digest» "bigs")) = gen ^ (n / 136) ∧ σ (.n (val% «child_claim_list_digest» "groups")) = gen ^ (n % 136 / 17) ∧
    σ (.n (val% «child_claim_list_digest» "rest")) = gen ^ (n % 17) ∧ σ (.n (val% «child_claim_list_digest» "mono")) = h)

/-- The walk's call: `child_claim_list_mono` or `child_claim_list_any`. -/
def ccWalkCall (mono : Bool) : Call :=
  if mono then ⟨fn_idx% «child_claim_list_mono», [.n (val% «child_claim_list_digest» "entries_ptr"), .n (val% «child_claim_list_digest» "region"), .n (val% «child_claim_list_digest» "base"), .n (val% «child_claim_list_digest» "limit_g"), .n (val% «child_claim_list_digest» "bigs"), .n (val% «child_claim_list_digest» "groups"), .n (val% «child_claim_list_digest» "rest")],
      [.n (val% «child_claim_list_digest» "d0@1"), .n (val% «child_claim_list_digest» "d1@1")], true⟩
  else ⟨fn_idx% «child_claim_list_any», [.n (val% «child_claim_list_digest» "entries_ptr"), .n (val% «child_claim_list_digest» "region"), .n (val% «child_claim_list_digest» "base"), .n (val% «child_claim_list_digest» "limit_g"), .n (val% «child_claim_list_digest» "bigs"), .n (val% «child_claim_list_digest» "groups"), .n (val% «child_claim_list_digest» "rest")], [.n (val% «child_claim_list_digest» "d0@2"), .n (val% «child_claim_list_digest» "d1@2")], true⟩

/-- `child_claim_list_digest`'s calls on either walk. -/
def ccCallsM (mono : Bool) (n : ℕ) (_ : Val) : List Call :=
  if n = 0 then [] else [⟨fn_idx% «list_split», [.n (val% «child_claim_list_digest» "n_g")], [.n (val% «child_claim_list_digest» "bigs"), .n (val% «child_claim_list_digest» "groups"), .n (val% «child_claim_list_digest» "rest")], true⟩, ccWalkCall mono]

/-- The walk's tree of honest shape. -/
def ccTsM (mono : Bool) (n : ℕ) : List (Tree → Prop) :=
  [fun _ => True, if mono then monoHonest n else anyHonest n]

/-- **`child_claim_list_digest`'s honest shape** on `n` claims, the walk `mono`, the hint `h`. -/
def ccHonestH (n : ℕ) (mono : Bool) (h : E) : Tree → Prop :=
  NodeHonest coreProgram fn_idx% «child_claim_list_digest» (ccQH n h) (ccCallsM mono n) (ccBufs n)
    (ccTsM mono n)

theorem ccQ_eq (n : ℕ) : ccQ n = ccQH n 0 := rfl

theorem ccCalls_eq (n : ℕ) : ccCalls n = ccCallsM false n := by
  funext σ; simp [ccCalls, ccCallsM, ccWalkCall]

theorem ccTs_eq (n : ℕ) : ccTs n = ccTsM false n := by simp [ccTs, ccTsM]

/-- `child_claim_list_digest`'s honest shape at the hint `0` is `ccHonestH` on the walk by hinted
indices. -/
theorem nodeHonest_cc_eq (n : ℕ) :
    NodeHonest coreProgram fn_idx% «child_claim_list_digest» (ccQ n) (ccCalls n) (ccBufs n) (ccTs n) =
      ccHonestH n false 0 := by
  rw [ccHonestH, ccQ_eq, ccCalls_eq, ccTs_eq]

/-! ## The nonempty list -/

/-- The nonempty list's valuation at the hint `h`. -/
noncomputable def ccEσH (eP rg L n : ℕ) (base : E) (D : Digest256) (h : E) : Val :=
  B1.Val.ofArgs [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ n, word 1 0, gen ^ n + word 1 0,
    0, 0, 0, 0, 0, 0, (digestHalves D).1, (digestHalves D).2,
    gen ^ (n / 136), gen ^ (n % 136 / 17), gen ^ (n % 17), h, word 2 0, h + word 2 0,
    (digestHalves D).1, (digestHalves D).2,
    (digestHalves D).1, (digestHalves D).2, (digestHalves D).1, (digestHalves D).2]

/-- `child_claim_list_digest`'s callees on a nonempty list, on either walk. -/
def ccKidsM (Lin : Main.Layout) (eP rg L n : ℕ) (base : E) (D : Digest256) (mono : Bool) :
    List Kid :=
  [⟨fn_idx% «list_split», true, [gen ^ n], [], Returns [gen ^ (n / 136), gen ^ (n % 136 / 17), gen ^ (n % 17)]⟩,
    ⟨if mono then fn_idx% «child_claim_list_mono» else fn_idx% «child_claim_list_any», true, [gen ^ eP, gen ^ rg,
      base, gen ^ L, gen ^ (n / 136), gen ^ (n % 136 / 17), gen ^ (n % 17)], Lin,
      Returns (digestCells D)⟩]

/-- The arm a hint takes. -/
def ccArm (mono : Bool) : List Stmt := if mono then ccMonoArm else ccAnyArm

/-! ## Within bounds -/

/-- `list_split` on `g^n`, within its static bound. -/
theorem list_split_nB (fs : FnId → ℕ) (cert : FnId → V → ℕ) {κ n : ℕ} (hκ : 20 ≤ κ)
    (hn : n < claimBig * bigFramesCap) {Bls : ℕ}
    (hT : TotalLe coreProgram fs fn_idx% «list_split» (fun _ => Bls)) :
    CompleteAtDTB fs cert κ fn_idx% «list_split» [] [gen ^ n]
      (Returns [gen ^ (n / 136), gen ^ (n % 136 / 17), gen ^ (n % 17)]) (fun _ => True) Bls := by
  simp only [claimBig, bigFramesCap] at hn
  have := list_split_completeAtDTB fs cert (a := n / 136) (b := n % 136 / 17) (c := n % 17) hκ
    (by simp [bigFramesCap]; omega) (by simp [bigGroups]; omega) (by simp [claimGroup]; omega) hT
  rwa [show claimBig * (n / 136) + claimGroup * (n % 136 / 17) + n % 17 = n by
    simp [claimBig, claimGroup]; omega] at this

/-- **`child_claim_list_digest`'s words** on `n` claims, on the walk `mono`. -/
def ccBM (fs : FnId → ℕ) (SB : FnId → ℕ) (mono : Bool) (n : ℕ) : ℕ :=
  if n = 0 then fs fn_idx% «child_claim_list_digest» else
    fs fn_idx% «child_claim_list_digest» + (SB fn_idx% «list_split» + ((if mono then monoB fs n else anyB fs n) + 0))

/-- The empty list on any hint: the shape at `0` claims names no hint and no callee. -/
theorem ccHonestH_zero {mono : Bool} {h : E} {t : Tree} (ht : ccHonestH 0 false 0 t) :
    ccHonestH 0 mono h t := by
  obtain ⟨σ, ks, rfl, hQ, hc, -, -⟩ := ht
  have e : ∀ m, ccCallsM m 0 σ = [] := fun m => by simp [ccCallsM]
  refine ⟨σ, ks, rfl, ⟨hQ.1, fun h0 => absurd rfl h0⟩, fun fn es vs hf hw => ?_, ?_, ?_⟩
  · rw [hc fn es vs hf hw, e, e]
  · rw [e]; exact Nat.zero_le _
  · rw [e]; trivial

end
end LeanVM.Guest.B1.Digest
