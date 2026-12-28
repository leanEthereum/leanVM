/-
  LeanVM.Guest.B1.LeanPcs.MergeSound

  `merge_lean_pcs_statements` is sound, its claim hashes read off the memory, from what it takes
  of `lean_pcs_statement`.
-/

module

public import LeanVM.Guest.B1.LeanPcs.MergeInterface
public import LeanVM.Guest.B1.LeanPcs.Roles
import LeanVM.Guest.B1.Common.MemSize
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Guest.B1.LeanPcs.Walk
import LeanVM.Protocol.LeanPcs.Shake
import LeanVM.Core.Lemmas
import LeanVM.Core.Value.Bits
import LeanVM.Core.Value.FieldBits

/-!
# `merge_lean_pcs_statements`, soundly

The merge's body hints `g^(a - 1)`, `g^(b - 1)`, two offsets and two marks, runs its loop over the
`a + b` claim hashes, which leaves each hash's five lanes, each in `K`, at its place in the buffer
`hl` (`mergeLoop_lanes`), then calls `lean_pcs_statement` three times: on the first statement's
hashes and its slot, on the second's and its slot, and on all of them and the merge's slot. What the
merge takes of `lean_pcs_statement` is its role (`StatementRole`, `Roles.lean`), on every memory
image a grind can run on; `mergeSoundW_of` gives `MergeSoundW mergeHashesOf` from it.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile (Bytes)
open LeanVM.Node (toList_bytesVector)
open LeanVM.Guest.B1.Whir (FnIs osParams)
open LeanVM.Guest.B1.Digest (MemOk rc_sound markE claimCells)
open LeanVM.Guest.Fast (logGT)
open _root_.LeanPcs (ClaimHash statementOfHashes maxClaimsPerStatement digestOfBytes)

@[expose] public section

variable {rd : Reader}

/-! ## A hash's lanes -/

/-- **Five words of `K` at `p`**: a claim hash's lanes, as the merge's loop stores them. -/
def LanesInK (rd : Reader) (p : E) : Prop := ∀ i < 5, ∃ w, IsInK w ∧ LoadHolds rd p i w

/-- **The hash read off five words of `K` lies at their place.** -/
theorem hashAt_laneHash {p : E} (h : LanesInK rd p) : HashAt rd p (laneHash rd p).toList := by
  have hl : (((List.range 5).map fun i ↦ (memRead rd p i).c0.lane).flatMap wordBytes).length = 40 := by
    simp [wordBytes, Function.comp_def]
  have hb : (laneHash rd p).toList =
      ((List.range 5).map fun i ↦ (memRead rd p i).c0.lane).flatMap wordBytes := by
    rw [laneHash, ← List.flatMap_map, toList_bytesVector hl.ge, List.take_of_length_le hl.le]
  intro k hk
  have hk5 : k < 5 := by simpa [digestLanes] using hk
  obtain ⟨w, hw, hlw⟩ := h k hk5
  have e : (digestLanes (digestOfBytes (laneHash rd p).toList))[k] = w := by
    simp only [digestLanes, List.getElem_map, Vector.getElem_toList, digestOfBytes,
      Vector.getElem_ofFn, hb, littleEndianLane_flatMap_wordBytes]
    rw [List.getD_eq_getElem _ _ (by simpa using hk5), List.getElem_map, List.getElem_range,
      memRead_of_load hlw]
    exact (eq_ofK_limb hw).symm
  exact (congrArg (LoadHolds rd p k) e).mpr hlw

/-! ## The statement of a list of claim hashes -/

/-- **The statement `lean_pcs_statement` writes, of claim hashes whose lanes it reads**, in the
form `MergeOut` states. -/
theorem statement_of_role {hl slot ksel : E} {k : ℕ} (hR : StatementHashOut rd hl slot ksel)
    (hk : ksel = gen ^ (k - 1)) (h1 : 1 ≤ k) (h255 : k ≤ leanPcsMaxClaims) {hs : List ClaimHash}
    (hlen : hs.length = k)
    (hat : ∀ c, c < k → LanesInK rd (hashPtr hl c) ∧ hs[c]? = some (laneHash rd (hashPtr hl c))) :
    ∃ st, statementOfHashes hs = some st ∧ ReadsAt rd slot (leanPcsWritten st) := by
  have hl : (hs.map (·.toList)).length = k := by rw [List.length_map, hlen]
  obtain ⟨st, hst⟩ := statementOfBytes_isSome (hashes := hs.map (·.toList)) (by omega)
    (by rw [hl]; simp only [leanPcsMaxClaims] at h255; exact h255)
  refine ⟨st, hst, ?_⟩
  rw [leanPcsWritten_of hst]
  refine hR.reads (by rw [hl]; exact hk) (by omega) (by omega) (fun x hx ↦ ?_) fun c hc ↦ ?_
  · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    exact Vector.length_toList
  · obtain ⟨hL, he⟩ := hat c (by omega)
    obtain ⟨_, he'⟩ := List.getElem?_eq_some_iff.mp he
    rw [List.getElem_map, he']
    exact hashAt_laneHash hL

/-! ## The loop over the claim hashes -/

/-- **The loop over the claim hashes leaves each hash's lanes, in `K`, at its place**: a run from the
counter `g^j` to `g^m` stores hashes `j` to `m - 1`. -/
theorem mergeLoop_lanes {hl : E} {m : ℕ} (hm : m < 2 ^ 32) :
    ∀ j, j < m → coreProgram.Rel rd fn_idx% «merge_lean_pcs_statements_loop0» [gen ^ j, gen ^ m, hl] [] →
      ∀ c, j ≤ c → c < m → LanesInK rd (hashPtr hl c) := by
  refine loop_calls (A := fun j ↦ [gen ^ j, gen ^ m, hl]) (P := fun c ↦ LanesInK rd (hashPtr hl c))
    fun j hj hrel ↦ ?_
  obtain ⟨fn, hf, hps, hb⟩ := mergeLoop_body
  obtain ⟨σ, hp, hh⟩ := (rel_iff_sem hf _ _).mp hrel
  rw [hps] at hp
  obtain ⟨e0, e1, e2⟩ : σ (.n 0) = gen ^ j ∧ σ (.n 1) = gen ^ m ∧ σ (.n 2) = hl := by
    simpa [osParams, List.range_succ] using hp
  rw [hb] at hh
  simp only [mergeLoopBody, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil,
    true_and] at hh
  obtain ⟨⟨k3, k4⟩, ⟨k5, k6⟩, ⟨k7, -⟩, e8, e9, e10, e11, l3, l4, l5, l6, l7, e12, e13, e14, e15,
    e16, -, hnext, -⟩ := hh
  refine ⟨?_, fun hlt ↦ ?_⟩
  · -- the hash at the counter
    have hp11 : σ (.n 11) = hashPtr hl j := by
      rw [e11, e10, e9, e8, e0, e2, hashPtr,
        gen_pow_five j]
    rw [← hp11]
    intro i hi
    rcases i with _ | _ | _ | _ | _ | i
    · exact ⟨_, k3, l3⟩
    · exact ⟨_, k4, l4⟩
    · exact ⟨_, k5, l5⟩
    · exact ⟨_, k6, l6⟩
    · exact ⟨_, k7, l7⟩
    · omega
  · -- the next iteration
    have hne : σ (.n 14) ≠ 0 := by
      rw [e14, e13, e12, e0, e1, word_gen, ← pow_succ]
      exact gen_pow_add_ne (by omega) (by omega) (by omega)
    have h := hnext hne
    rw [e16, e15, e0, e1, e2, word_gen, ← pow_succ] at h
    exact h

/-! ## The merge -/

/-- The lanes of hashes `a` on lie `5 a` words further. -/
theorem hashPtr_add (hl : E) (a c : ℕ) : hashPtr (hl * gen ^ (5 * a)) c = hashPtr hl (a + c) := by
  rw [hashPtr, hashPtr, mul_assoc, ← pow_add, Nat.mul_add]

/-- **An input of a merge, from its checks**: the offset's range check against `last_g`, the slot
`table · off`, the hinted mark's range check against `child_marks`, the mark cell `MARK · mark`
stored at the slot, and the statement written over the slot's cells. -/
theorem mergeInputAt_of (hM : MemOk rd) {table lastG marks off slotp mcell mark y1 t1 u1 y2 t2 u2 : E}
    {hs : List ClaimHash}
    (r1 : LoadHolds rd off 0 t1 ∧ lastG = off * y1 ∧ LoadHolds rd y1 0 u1)
    (hsl : slotp = table * off)
    (r2 : LoadHolds rd marks 0 t2 ∧ mark = marks * y2 ∧ LoadHolds rd y2 0 u2)
    (hmc : mcell = markE * mark) (hld : LoadHolds rd slotp 5 mcell)
    (hst : ∃ st, statementOfHashes hs = some st ∧ ReadsAt rd slotp (leanPcsWritten st)) :
    MergeInputAt rd table lastG marks hs := by
  obtain ⟨st, hst, hrd⟩ := hst
  obtain ⟨e, e', he, he', hoff, hlast⟩ := Digest.rc_sound hM r1
  obtain ⟨c, c', hc, hc', hmk, hmark⟩ := Digest.rc_sound hM r2
  rw [hsl, hoff] at hld hrd
  rw [hmc, hmark] at hld
  exact ⟨st, e, e + e', c, c + c', hst, by omega, by omega, by omega, by omega, hlast, hmk, hld, hrd⟩

/-- **`merge_lean_pcs_statements` is sound, its claim hashes read off the memory**
(`mergeHashesOf`), from what it takes of `lean_pcs_statement` on every memory image a grind can run
on. -/
theorem mergeSoundW_of (hR : ∀ rd, GrindImage rd → StatementRole rd (coreProgram.Rel rd)) :
    MergeSoundW mergeHashesOf := by
  intro κ L hκ rd hrd C hle σ hb hpre
  obtain ⟨fn, hfind, hps, hbody⟩ := merge_body
  obtain rfl : fn = fn% «merge_lean_pcs_statements» :=
    Option.some.inj (hfind.symm.trans (find% «merge_lean_pcs_statements»))
  rw [hbody] at hb
  rw [hps] at hpre
  obtain ⟨hwt, -⟩ : WinTabs rd (σ (.n 4)) ∧ SplitTabs rd (σ (.n 4)) := by
    simpa [osParams, List.range_succ, MergePre] using hpre
  -- the memory holds the window table, so it has at least `2^8` words
  have hκ8 : 8 ≤ κ := by
    subst hrd
    have hs := mem_size hκ L (p := σ (.n 4)) (n := 2 ^ 8) (by norm_num) (fun j hj ↦ ⟨_, hwt j hj⟩)
    by_contra hlt
    have : 2 ^ κ < 2 ^ 8 := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hG : GrindImage rd := ⟨κ, hκ8, hκ, L, hrd⟩
  have hM : MemOk rd := ⟨κ, by omega, hκ, L, hrd⟩
  have hRd := hR rd hG
  simp only [mergeBody, mergeInputT, rcT, holdsList_append, Stmt.HoldsList, Stmt.Holds, Atom.Holds,
    List.map_cons, List.map_nil, true_and, and_true] at hb
  obtain ⟨-, -, -, -, e19, e20, e21, -, -, e26, e27, -, -, -, e32, e33, e34, -, hloop, e35, e36,
    e37, e38, e39, e40, rc1, e44, rc2, e48, e49, ld49, call1, rc3, e53, rc4, e57, e58, ld58, call2,
    call3⟩ := hb
  -- the counts, from the three statements' checks
  obtain ⟨-, hS1⟩ := hRd _ _ _ _ _ (hle _ _ _ call1) hwt
  obtain ⟨-, hS2⟩ := hRd _ _ _ _ _ (hle _ _ _ call2) hwt
  obtain ⟨-, hS3⟩ := hRd _ _ _ _ _ (hle _ _ _ call3) hwt
  obtain ⟨a, ha1, ha, hσ5, -⟩ := id hS1
  obtain ⟨b, hb1, hb, hσ6, -⟩ := id hS2
  obtain ⟨k, hk1, hk, hσ11, -⟩ := id hS3
  simp only [leanPcsMaxClaims] at ha hb hk
  have hboth : σ (.n 21) = gen ^ (a + b - 1) := by
    rw [e21, e20, e19, hσ5, hσ6, word_gen, ← pow_add, ← pow_succ]
    congr 1
    omega
  obtain rfl : k = a + b := by
    have := gen_pow_inj (by omega) (by omega) (hσ11.symm.trans hboth)
    omega
  -- the loop over the `a + b` hashes
  have hlanes : ∀ c < a + b, LanesInK rd (hashPtr (σ (.n 31)) c) := by
    have hn : σ (.n 27) = gen ^ (a + b) := by
      rw [e27, e26, hboth, word_gen, ← pow_succ]
      congr 1
      omega
    have hne : σ (.n 33) ≠ 0 := by
      rw [e33, e32, hn, word_one, ← pow_zero gen]
      exact gen_pow_add_ne (by omega) (by omega) (by omega)
    have h := hle _ _ _ (hloop hne)
    rw [e34, hn, word_one, ← pow_zero gen] at h
    exact fun c hc ↦ mergeLoop_lanes (by omega) 0 (by omega) h c (Nat.zero_le _) hc
  -- the hashes the merge read
  have hcounts : logGT (σ (.n 5)) maxClaimsPerStatement + 1 = a ∧
      logGT (σ (.n 6)) maxClaimsPerStatement + 1 = b := by
    rw [hσ5, hσ6, logGT_gen_pow (by simp only [maxClaimsPerStatement]; omega) (by decide),
      logGT_gen_pow (by simp only [maxClaimsPerStatement]; omega) (by decide)]
    omega
  have hH : mergeHashesOf rd σ =
      ((List.range a).map fun c ↦ laneHash rd (hashPtr (σ (.n 31)) c),
        (List.range b).map fun c ↦ laneHash rd (hashPtr (σ (.n 31)) (a + c))) := by
    unfold mergeHashesOf
    dsimp only
    rw [hcounts.1, hcounts.2]
    rfl
  have hsecond : σ (.n 40) = σ (.n 31) * gen ^ (5 * a) := by
    rw [e40, e39, e38, e37, e36, e35, hσ5, word_gen, ← pow_succ, Nat.sub_add_cancel ha1,
      gen_pow_five a]
  rw [hH]
  refine ⟨?_, ?_, ?_⟩
  · -- the merged statement, of all `a + b` hashes
    refine statement_of_role hS3 hboth (by omega) hk (by simp)
      fun c hc ↦ ⟨hlanes c hc, ?_⟩
    rcases Nat.lt_or_ge c a with hca | hca
    · rw [List.getElem?_append_left (by simpa using hca)]
      simp [hca]
    · rw [List.getElem?_append_right (by simpa using hca)]
      simp only [List.length_map, List.length_range, List.getElem?_map,
        List.getElem?_range (show c - a < b by omega), Option.map_some, Nat.add_sub_cancel' hca]
  · -- the first statement
    exact mergeInputAt_of hM rc1 e44 rc2 (by rw [e49, e48]) ld49
      (statement_of_role hS1 hσ5 ha1 ha (by simp)
        fun c hc ↦ ⟨hlanes c (by omega), by simp [hc]⟩)
  · -- the second statement, its hashes `5 a` words on
    refine mergeInputAt_of hM rc3 e53 rc4 (by rw [e58, e57]) ld58
      (statement_of_role hS2 hσ6 hb1 hb (by simp) fun c hc ↦ ?_)
    rw [hsecond, hashPtr_add]
    exact ⟨hlanes (a + c) (by omega), by simp [hc]⟩

end
end LeanVM.Guest.B1.LeanPcs
