/-
  LeanVM.Guest.B1.Digest.ClaimLastTok

  The last claims' `KECCAK`s of a valid `claim_list_digest` tree of honest shape are exact given their tokens: the
  digest they return is the list's, their message the list's last claims.
-/

module

public import LeanVM.Guest.B1.Digest.ClaimPops
public import LeanVM.Guest.B1.Digest.ClaimListKeccak
public import LeanVM.Guest.B1.Tables.KeccakT
import LeanVM.Guest.B1.Digest.Lists
import LeanVM.Guest.B1.Common.MutePops
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Memory.Straight
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.claim_list_digest
import LeanVM.Guest.Data.ValNames.claim_list_chain
import LeanVM.Guest.Data.ValNames.«claim_list_tail__L»
import LeanVM.KernelRfl
import Mathlib.Tactic.Ring

/-!
# The last claims' digest

A list of `n` claims' cells `cells` at `g^eP` hashes as whole blocks `clPre n cells` (its frames before the last),
then `claim_list_last__L{k}_L{f}` hashes the last `k = n % CLAIM_GROUP` claims continuing them and returns the
digest. On a valid tree of honest shape whose memory holds `cells` and which returns the list's digest:

* `clLast_tok`: the last node's message is its claims' cells (`lastLoadsOk`: each is a load from its block at its
  offset) and its returned words are the digest, so its `KECCAK`s are exact given its tokens (`LastTok`, the state
  after `pre`);
* `tail_tok`, `ch_tok`, `cl_tok`: the dispatch, the chain and the list pass the digest down by copies, the block
  pointer by `claim_list_chain`'s products; the loops and `list_split` have no last node (`clAvoid_ok`).

`claim_list_digest_completeAtTBK`: `claim_list_digest_completeAtTB` with this.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.Budget (NodeHonest)
open LeanVM.Guest.B1 (flEvs KeccakTokFn InL coverIn subIn avoidIn keccakTokFn_avoid LowDef CompleteAtDTB Returns)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {rdm : Reader}

/-! ## The last claims' message -/

/-- `v` is the word at `b·g^i`: loaded there, or a copy of a value loaded there. -/
def loadedAt (as : List Atom) (v b : V) (i : ℕ) : Bool :=
  as.any (atomEqb · (.load v b i)) || as.any fun a => match a with
    | .copy d s => decide (d = v) && as.any (atomEqb · (.load s b i))
    | _ => false

theorem loadedAt_sound {as : List Atom} {v b : V} {i : ℕ} (h : loadedAt as v b i = true) {σ : Val}
    (hat : ∀ a ∈ as, a.Holds rdm σ) : LoadHolds rdm (σ b) i (σ v) := by
  simp only [loadedAt, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨a, ha, he⟩ | ⟨a, ha, hc⟩
  · have hh := hat a ha
    rw [atomEqb_sound he] at hh
    exact hh
  · cases a with
    | copy d s =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hc
      obtain ⟨rfl, a', ha', he⟩ := hc
      have hh := hat a' ha'
      rw [atomEqb_sound he] at hh
      have hcp : σ d = σ s := hat _ ha
      rw [hcp]
      exact hh
    | _ => simp at hc

/-- **A last claims' function's message is loaded**: its body atoms then a return, its parameters two, its
`m` message cells loaded from its second parameter at their offsets. -/
noncomputable def lastLoadsOk (fn : Fn) (m : ℕ) : Bool :=
  match atomsRet fn.body, fn.params with
  | some (as, _), [_, b] => (lastSpec fn m).msg.length == m &&
      (List.range m).all fun i => match (lastSpec fn m).msg.getD i none with
        | some v => loadedAt as v b i
        | none => false
  | _, _ => false

theorem clLast_loadsOk :
    (List.range claimGroup).all (fun k => (List.range 2).all fun f => lastLoadsOk (clLastFn k f) (claimCells * k)) =
      true := by
  decide +kernel

/-- **The message of a last claims' node is the words its block holds.** -/
theorem lastLoads_vals {fn : Fn} {m : ℕ} (h : lastLoadsOk fn m = true) {σ : Val}
    (hat : ∀ as vs, atomsRet fn.body = some (as, vs) → ∀ a ∈ as, a.Holds rdm σ) {sp p : E}
    (hp : fn.params.map σ = [sp, p]) {xs : List E} (hxs : ReadsAt rdm p xs) (hl : xs.length = m) :
    (lastSpec fn m).vals σ = xs := by
  unfold lastLoadsOk at h
  split at h
  · rename_i as vs b0 b has hpar
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨hlen, hall⟩ := h
    rw [hpar] at hp
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    have hv : ReadsAt rdm p ((lastSpec fn m).vals σ) := by
      intro i hi
      have hi' : i < m := by simpa [ChainSpec.vals, hlen] using hi
      have hc := hall i hi'
      split at hc
      · rename_i v hv
        have hh := loadedAt_sound hc (hat as vs has)
        have hm : (lastSpec fn m).msg[i]'(by simpa [ChainSpec.vals] using hi) = some v := by
          rw [← hv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [ChainSpec.vals] using hi)]
          rfl
        simp only [ChainSpec.vals, List.getElem_map, hm, srcVal]
        rw [← hp.2]
        exact hh
      · exact absurd hc (by simp)
    exact readsAt_unique hv hxs (by simp [ChainSpec.vals, hlen, hl])
  · exact absurd h (by simp)

/-! ## The functions -/

theorem clLast_find {k f : ℕ} (hk : k < claimGroup) :
    coreProgram.find? (clLastIdx k f + 1) = some (clLastFn k f) := by
  have h := clLast_famOk
  simp only [lastFamOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h0⟩, -⟩ := h
  exact find_of_idx (by unfold clLastIdx lastFamIdx; split <;> omega)

/-- `claim_list_tail__L{f}`'s arm `k` is `claim_list_last__L{k}_L{f}`. -/
theorem clNames_idx : ∀ k < claimGroup, ∀ f < 2, clNames.getD (claimGroup * f + k) 0 = clLastIdx k f + 1 := by
  decide +kernel

theorem clLastIdx_inj : ∀ k < claimGroup, ∀ f < 2, ∀ k' < claimGroup, ∀ f' < 2,
    clLastIdx k f + 1 = clLastIdx k' f' + 1 → k = k' ∧ f = f' := by
  intro k hk f hf k' hk' f' hf' h
  have hg : claimGroup = 17 := rfl
  simp only [clLastIdx, lastFamIdx] at h
  split_ifs at h <;> omega

/-- No last claims' function is the list's, its chain or a tail. -/
theorem clLast_ne : ∀ k < claimGroup, ∀ f < 2, fn_idx% «claim_list_digest» ≠ clLastIdx k f + 1 ∧
    fn_idx% «claim_list_chain» ≠ clLastIdx k f + 1 ∧ fn_idx% «claim_list_tail__L0» ≠ clLastIdx k f + 1 ∧
    fn_idx% «claim_list_tail__L1» ≠ clLastIdx k f + 1 := by
  decide +kernel

/-- The frame loops and `list_split`: they call only each other, none a last claims' function. -/
abbrev clAvoidL : List ℕ := [idx% «claim_list_chain_loop0», idx% «claim_list_chain_loop1»,
  idx% «claim_list_chain_loop2», idx% «list_split»]

theorem clAvoid_ok : coverIn clAvoidL = true ∧ subIn clAvoidL clAvoidL = true ∧
    (List.range claimGroup).all (fun k => (List.range 2).all fun f => avoidIn (clLastIdx k f + 1) clAvoidL) =
      true := by
  decide +kernel

theorem clAvoid_in : InL clAvoidL fn_idx% «claim_list_chain_loop0» ∧ InL clAvoidL fn_idx% «claim_list_chain_loop1» ∧
    InL clAvoidL fn_idx% «claim_list_chain_loop2» ∧ InL clAvoidL fn_idx% «list_split» := by
  have hl : ∀ i ∈ clAvoidL, i < coreProgram.length := by
    intro i hi; rw [coreProgram_length]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> decide
  exact ⟨⟨_, List.mem_cons_self, hl _ List.mem_cons_self, rfl⟩,
    ⟨_, by simp, hl _ (by simp), rfl⟩, ⟨_, by simp, hl _ (by simp), rfl⟩, ⟨_, by simp, hl _ (by simp), rfl⟩⟩

/-! ## The tokens -/

/-- **A last claims' node's tokens**, continuing the whole blocks `pre`: its first token names the state after
them, its others its states. -/
def LastTok (k f : ℕ) (pre : List UInt8) (rd : Reader) (σ : Val) : Prop :=
  InitR rd ((clLastSpec k f).init.map σ) (absorbChunks (pre.length / rate) zeroState pre) ∧
    (clLastSpec k f).Tokens rd σ (absorbChunks (pre.length / rate) zeroState pre)

/-- **Every last claims' node of `t` is exact given its tokens**, continuing `pre`. -/
def LastTokAll (pre : List UInt8) (t : Tree) : Prop :=
  ∀ k < claimGroup, ∀ f < 2, KeccakTokFn (LastTok k f pre) t (clLastIdx k f + 1)

/-- A tree with no last claims' node. -/
theorem lastTokAll_avoid {t : Tree} {args rets : List E} (hv : t.Valid coreProgram rdm args rets)
    (hn : InL clAvoidL t.name) (pre : List UInt8) : LastTokAll pre t := by
  obtain ⟨hM, hLM, hL⟩ := clAvoid_ok
  intro k hk f hf
  have := List.all_eq_true.mp (List.all_eq_true.mp hL k (List.mem_range.mpr hk)) f (List.mem_range.mpr hf)
  exact keccakTokFn_avoid hM hLM this hv hn

/-- A callee, entered or not, with no last claims' node. -/
theorem lastTokAll_kid {c : Prop} [Decidable c] {t : Tree} {args rets : List E} {X : Prop}
    (hv : if c then t.Valid coreProgram rdm args rets else (∃ g σ', t = .phantom g σ') ∧ X)
    (hn : InL clAvoidL t.name) (pre : List UInt8) : LastTokAll pre t := by
  split at hv
  · exact lastTokAll_avoid hv hn pre
  · obtain ⟨⟨g, σ', rfl⟩, -⟩ := hv
    exact fun _ _ _ _ => Tree.every_phantom

/-- A node of none of them, its callees' last claims' nodes exact given their tokens. -/
theorem lastTokAll_node {g : FnId} {σ : Val} {bufs : List ℕ} {ks : List Tree} {pre : List UInt8}
    (hg : ∀ k < claimGroup, ∀ f < 2, g ≠ clLastIdx k f + 1)
    (hk : ∀ k < claimGroup, ∀ f < 2, Tree.EveryKids (fun g σ => g = clLastIdx k f + 1 → ∀ rd,
      LastTok k f pre rd σ → KeccakExactAt coreProgram rd g σ) ks) :
    LastTokAll pre (.node g σ bufs ks) := fun k hk' f hf =>
  Tree.every_node.mpr ⟨fun he => absurd he (hg k hk' f hf), hk k hk' f hf⟩

/-! ## The last claims -/

/-- **A valid last claims' node of `k` claims at `g^e` returning the digest of `pre` and them** is exact given its
tokens. -/
theorem clLast_tok {k f : ℕ} (hk : k < claimGroup) (hf : f < 2) {t : Tree} {sp : E} {e : ℕ} {xs : List E}
    {pre : List UInt8} (hpre : pre.length % rate = 0) (hn : t.name = clLastIdx k f + 1)
    (hv : t.Valid coreProgram rdm [sp, gen ^ e] (digestCells (keccak256 (pre ++ cellsBytes xs))))
    (hr : ReadsAt rdm (gen ^ e) xs) (hl : xs.length = claimCells * k) : LastTokAll pre t := by
  have hok := List.all_eq_true.mp (List.all_eq_true.mp clLast_loadsOk k (List.mem_range.mpr hk)) f
    (List.mem_range.mpr hf)
  obtain ⟨as, vs, has⟩ : ∃ as vs, atomsRet (clLastFn k f).body = some (as, vs) := by
    unfold lastLoadsOk at hok
    split at hok
    · exact ⟨_, _, by assumption⟩
    · exact absurd hok (by simp)
  cases t with
  | phantom => exact hv.elim
  | node g σ bufs ks =>
    obtain rfl : g = clLastIdx k f + 1 := hn
    obtain ⟨fn', hf', hp, es, vs', hw, hr', hes, hkv⟩ := hv
    rw [clLast_find hk] at hf'
    cases hf'
    have hw' : walk σ (clLastFn k f).body = .ret (as.map Ev.atom) vs := by
      rw [atomsRet_eq has, vp_walk_atoms]
      simp [walk, walk1, Out.seq, Out.pre]
    have hw0 := hw
    rw [hw'] at hw0
    obtain ⟨rfl, rfl⟩ := Out.ret.inj hw0
    rw [vp_calls_atoms] at hkv
    obtain rfl : ks = [] := by
      cases ks with
      | nil => rfl
      | cons _ _ => exact hkv.elim
    have hat : ∀ as' vs'', atomsRet (clLastFn k f).body = some (as', vs'') → ∀ a ∈ as', a.Holds rdm σ := by
      intro as' vs'' h a ha
      rw [has] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact hes (.atom a) (List.mem_map_of_mem ha)
    have hvals : (clLastSpec k f).vals σ = xs := lastLoads_vals hok hat hp hr hl
    intro k' hk' f' hf'
    refine Tree.every_node.mpr ⟨fun he rd htok => ?_, by rw [Tree.EveryKids]; trivial⟩
    obtain ⟨rfl, rfl⟩ := clLastIdx_inj k hk f hf k' hk' f' hf' he
    rw [← he]
    exact claim_list_last_keccakExact hk hf hw hes (n := pre.length / rate)
      (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hpre)).symm htok.1 htok.2
      (by rw [hr', hvals])

/-! ## The tails -/

/-- **A valid `claim_list_tail__L{f}` on `[sp, g^e, g^r]` returning the digest of `pre` and the `r` claims at
`g^e`**: its last claims' node is exact given its tokens. -/
theorem tail_tok {f r : ℕ} (hf : f < 2) (hr : r < claimGroup) {tf : FnId} {fn : Fn}
    (hfd : coreProgram.find? tf = some fn) (hpar : fn.params = tlPar) (hbody : fn.body = tlBody f)
    (htf : ∀ k < claimGroup, ∀ f' < 2, tf ≠ clLastIdx k f' + 1) {t : Tree} {sp : E} {e : ℕ} {xs : List E}
    {pre : List UInt8} (hpre : pre.length % rate = 0) (hn : t.name = tf)
    (hv : t.Valid coreProgram rdm [sp, gen ^ e, gen ^ r] (digestCells (keccak256 (pre ++ cellsBytes xs))))
    (hrd : ReadsAt rdm (gen ^ e) xs) (hl : xs.length = claimCells * r) : LastTokAll pre t := by
  cases t with
  | phantom _ _ => exact hv.elim
  | node g σ bufs ks =>
    obtain rfl : g = tf := hn
    obtain ⟨fn', hf', hp, es, vs, hw, hret, hes, hk⟩ := hv
    rw [hfd] at hf'
    obtain rfl := Option.some.inj hf'
    rw [hpar] at hp
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨-, h1, h2⟩ := hp
    have hw2 := walk_dispatch σ []
      [.atom (.copy (.n (valf% «claim_list_tail» "s1#0")) (.n (valf% «claim_list_tail» "s0#0"))),
      .atom (.copy (.n (valf% «claim_list_tail» "s1#0[1]")) (.n (valf% «claim_list_tail» "s0#0[1]")))] rfl rfl
      (.n (valf% «claim_list_tail» "rest")) ((clNames.drop (claimGroup * f)).take claimGroup)
      [.n (valf% «claim_list_tail» "state"), .n (valf% «claim_list_tail» "blk")]
      [.n (valf% «claim_list_tail» "s0#0"), .n (valf% «claim_list_tail» "s0#0[1]")]
      [.n (valf% «claim_list_tail» "s1#0"), .n (valf% «claim_list_tail» "s1#0[1]")] (i := r)
      (by rcases (by omega : f = 0 ∨ f = 1) with rfl | rfl <;> simp [clNames] <;> omega)
      (by rcases (by omega : f = 0 ∨ f = 1) with rfl | rfl <;> simp [clNames])
      (by rw [h2, gen_pow_eq_ofK])
    rw [hbody, tlBody, hw2] at hw
    obtain ⟨rfl, rfl⟩ := Out.ret.inj hw
    have c0 : σ (.n (valf% «claim_list_tail» "s1#0")) = σ (.n (valf% «claim_list_tail» "s0#0")) :=
      hes (.atom (.copy (.n (valf% «claim_list_tail» "s1#0")) (.n (valf% «claim_list_tail» "s0#0")))) (by simp [slEvs])
    have c1 : σ (.n (valf% «claim_list_tail» "s1#0[1]")) = σ (.n (valf% «claim_list_tail» "s0#0[1]")) :=
      hes (.atom (.copy (.n (valf% «claim_list_tail» "s1#0[1]")) (.n (valf% «claim_list_tail» "s0#0[1]"))))
        (by simp [slEvs])
    simp only [List.map_cons, List.map_nil] at hret
    obtain ⟨k, rfl⟩ : ∃ k, ks = [k] := by
      match ks, hk with
      | [k], _ => exact ⟨k, rfl⟩
    obtain ⟨hnk, hvk, -⟩ := hk
    simp only [ite_true] at hvk
    have hvk' : k.Valid coreProgram rdm
        [σ (.n (valf% «claim_list_tail» "state")), σ (.n (valf% «claim_list_tail» "blk"))]
        [σ (.n (valf% «claim_list_tail» "s0#0")), σ (.n (valf% «claim_list_tail» "s0#0[1]"))] := hvk
    rw [h1, ← c0, ← c1, hret] at hvk'
    have hkl := clLast_tok hr hf hpre (by rw [hnk, tl_names f hf r hr, clNames_idx r hr f hf]) hvk' hrd hl
    exact lastTokAll_node htf fun k' hk' f' hf' => by
      rw [Tree.EveryKids, Tree.EveryKids]
      exact ⟨hkl k' hk' f' hf', trivial⟩

/-! ## The chain -/

/-- **The whole blocks before a list's last claims**: its frames' cells. -/
noncomputable def clPre (n : ℕ) (cells : List E) : List UInt8 :=
  cellsBytes (cells.take (claimCells * (claimBig * bigsOf n + claimGroup * groupsOf n)))

theorem clPre_rate (n : ℕ) {cells : List E} (hl : cells.length = claimCells * n) : (clPre n cells).length % rate = 0 := by
  have hn' : n = claimBig * bigsOf n + claimGroup * groupsOf n + n % claimGroup := by
    simp only [bigsOf, groupsOf, claimBig, claimGroup]; omega
  have hle : claimCells * (claimBig * bigsOf n + claimGroup * groupsOf n) ≤ cells.length := by
    rw [hl]; exact Nat.mul_le_mul_left _ (by omega)
  rw [clPre, length_cellsBytes, List.length_take, Nat.min_eq_left hle]
  simp only [claimCells, claimBig, claimGroup, rate]
  omega

theorem clPre_append (n : ℕ) (cells : List E) :
    clPre n cells ++ cellsBytes (cells.drop (claimCells * (claimBig * bigsOf n + claimGroup * groupsOf n))) =
      cellsBytes cells := by
  rw [clPre, ← cellsBytes_append, List.take_append_drop]

/-- `claim_list_chain` returns its tail's digest, by copies. -/
theorem ch_copies :
    (atomsIn chSel0).any (isCopyAt (.n (val% «claim_list_chain» "s12#0")) (.n (val% «claim_list_chain» "s5#0"))) ∧
    (atomsIn chSel0).any (isCopyAt (.n (val% «claim_list_chain» "s12#0[1]"))
      (.n (val% «claim_list_chain» "s5#0[1]"))) ∧
    (atomsIn chSel0).any (isCopyAt (.n (val% «claim_list_chain» "s5#0")) (.n (val% «claim_list_chain» "d0@1"))) ∧
    (atomsIn chSel0).any (isCopyAt (.n (val% «claim_list_chain» "s5#0[1]")) (.n (val% «claim_list_chain» "d1@1"))) ∧
    (atomsIn chSel1).any (isCopyAt (.n (val% «claim_list_chain» "s12#0")) (.n (val% «claim_list_chain» "s5#0"))) ∧
    (atomsIn chSel1).any (isCopyAt (.n (val% «claim_list_chain» "s12#0[1]"))
      (.n (val% «claim_list_chain» "s5#0[1]"))) ∧
    (atomsIn chSel1).any (isCopyAt (.n (val% «claim_list_chain» "s5#0")) (.n (val% «claim_list_chain» "d0@2"))) ∧
    (atomsIn chSel1).any (isCopyAt (.n (val% «claim_list_chain» "s5#0[1]")) (.n (val% «claim_list_chain» "d1@2"))) ∧
    (atomsIn chSel2).any (isCopyAt (.n (val% «claim_list_chain» "s12#0")) (.n (val% «claim_list_chain» "s5#0"))) ∧
    (atomsIn chSel2).any (isCopyAt (.n (val% «claim_list_chain» "s12#0[1]"))
      (.n (val% «claim_list_chain» "s5#0[1]"))) ∧
    (atomsIn chSel2).any (isCopyAt (.n (val% «claim_list_chain» "s5#0")) (.n (val% «claim_list_chain» "d0@3"))) ∧
    (atomsIn chSel2).any (isCopyAt (.n (val% «claim_list_chain» "s5#0[1]")) (.n (val% «claim_list_chain» "d1@3"))) := by
  decide +kernel

/-- A run whose atoms hold copying `x` to `y` and `y` to `z`: `σ x = σ z`. -/
theorem copy2 {l : List Stmt} {σ : Val} (h : ∀ e ∈ l.flatMap (flEvs σ), e.Holds rdm σ) {x y z : V}
    (h1 : (atomsIn l).any (isCopyAt x y) = true) (h2 : (atomsIn l).any (isCopyAt y z) = true) : σ x = σ z :=
  (copy_sound h1 (atoms_hold_of h)).trans (copy_sound h2 (atoms_hold_of h))

/-- **A valid `claim_list_chain` tree of honest shape on the `n` claims `cells` at `g^eP`, returning their digest**:
its last claims' node is exact given its tokens, continuing `clPre n cells`. -/
theorem ch_tok {n eP : ℕ} (hn : n < 2 ^ 23) {t : Tree} {as cells : List E} (hl : cells.length = claimCells * n)
    (hrd : ReadsAt rdm (gen ^ eP) cells)
    (hv : t.Valid coreProgram rdm (gen ^ eP :: as) (digestCells (keccak256 (cellsBytes cells))))
    (hH : chHonest n t) : LastTokAll (clPre n cells) t := by
  obtain ⟨σ, ks, rfl, hQ, hcs, -, -⟩ := hH
  obtain ⟨hb, hg, hr, -, h1, h0⟩ := hQ
  obtain ⟨fn', hf', hp, es, vs, hw, hret, hes, hk⟩ := hv
  rw [ch_find] at hf'
  obtain rfl := Option.some.inj hf'
  have hw' := hw
  rw [ch_walk] at hw'
  obtain ⟨rfl, rfl⟩ := Out.ret.inj hw'
  rw [hcs _ _ _ ch_find hw] at hk
  simp only [List.map_cons, List.map_nil] at hret
  have h0e : σ (.n (val% «claim_list_chain» "entries_ptr")) = gen ^ eP := by
    rw [ch_params] at hp
    exact (List.cons.inj hp).1
  obtain ⟨c0, c1, c2, c3, m0, m1⟩ := chPre_atoms
  obtain ⟨y0, y0', y1, y1', z0, z0', z1, z1', w0, w0', w1, w1'⟩ := ch_copies
  obtain ⟨t0p, t0b, t1p, t1b⟩ := tail_shape
  set a := bigsOf n with ha
  set b := groupsOf n with hb'
  set r := n % claimGroup with hr'
  have hn' : n = claimBig * a + claimGroup * b + r := by
    simp only [ha, hb', hr', bigsOf, groupsOf, claimBig, claimGroup]; omega
  have hr17 : r < claimGroup := Nat.mod_lt _ (by norm_num)
  have hpre : ∀ a' ∈ atomsIn chPre, a'.Holds rdm σ := by
    have hsub : ∀ l : List Stmt, (∀ e ∈ l.flatMap (flEvs σ), e.Holds rdm σ) → ∀ l', l = chPre ++ l' →
        ∀ a' ∈ atomsIn chPre, a'.Holds rdm σ := fun l h l' e a' ha' => by
      subst e
      exact atoms_hold_of (l := chPre ++ l') h a' (by rw [atomsIn_append]; exact List.mem_append_left _ ha')
    split_ifs at hes
    · exact hsub _ hes _ rfl
    · exact hsub _ hes _ rfl
    · exact hsub _ hes _ rfl
  have hC : σ chC = 0 ↔ a = 0 := by
    rw [add_sound c1 hpre, const_sound c0 hpre]
    exact one_add_ne hb (by simp only [ha, bigsOf]; omega)
  have htail : σ (.n (val% «claim_list_chain» "tail")) =
      gen ^ (eP + claimCells * (claimBig * a + claimGroup * b)) := by
    rw [mono_sound hpre 40, (List.isPerm_iff.mp m1).map σ |>.prod_eq]
    simp only [List.map_cons, List.map_append, List.map_replicate, List.prod_cons, List.prod_append,
      List.prod_replicate, h0e, hb, hg, ← pow_mul, ← pow_add]
    exact congrArg (HPow.hPow gen) (by ring)
  -- the tail, on the list's last claims
  have htl : ∀ (f : ℕ) (k : Tree) (tf : FnId) (fn : Fn) (d0 d1 : V), f < 2 → coreProgram.find? tf = some fn →
      fn.params = tlPar → fn.body = tlBody f → (∀ k < claimGroup, ∀ f' < 2, tf ≠ clLastIdx k f' + 1) →
      k.name = tf → [σ d0, σ d1] = digestCells (keccak256 (cellsBytes cells)) →
      k.Valid coreProgram rdm [σ (.n (val% «claim_list_chain» "last")), σ (.n (val% «claim_list_chain» "tail")),
        σ (.n (val% «claim_list_chain» "rest"))] [σ d0, σ d1] → LastTokAll (clPre n cells) k := by
    intro f k tf fn d0 d1 hf hfd hpar hbody htf hkn hd hkv
    rw [htail, hr, hd, ← clPre_append n cells] at hkv
    refine tail_tok hf hr17 hfd hpar hbody htf (clPre_rate n hl) hkn hkv (readsAt_dropG hrd _) ?_
    rw [List.length_drop, hl]
    simp only [claimCells, claimBig, claimGroup] at hn' ⊢
    omega
  refine lastTokAll_node (fun k hk f hf => (clLast_ne k hk f hf).2.1) fun kk hkk ff hff => ?_
  by_cases ha0 : a = 0
  · have hC0 : σ chC = 0 := hC.mpr ha0
    rw [ite_eq_left hC0] at hes
    have hz : ∀ a' ∈ atomsIn chZpre, a'.Holds rdm σ := by
      have hsub : ∀ z : List Stmt, (∀ e ∈ (chPre ++ .ite chC [] [] :: (chZpre ++ z)).flatMap (flEvs σ),
          e.Holds rdm σ) → ∀ a' ∈ atomsIn chZpre, a'.Holds rdm σ := fun z h a' ha' =>
        atoms_hold_of h a' (by
          rw [atomsIn_append, show atomsIn (Stmt.ite chC [] [] :: (chZpre ++ z)) = atomsIn chZpre ++ atomsIn z by
            rw [← atomsIn_append]; rfl]
          exact List.mem_append_right _ (List.mem_append_left _ ha'))
      split_ifs at hes
      · exact hsub (.ite chC2 [] [] :: (chZ1 ++ chPost)) hes
      · exact hsub (.ite chC2 [] [] :: (chZ2 ++ chPost)) hes
    have hC2 : σ chC2 = 0 ↔ b = 0 := by
      rw [add_sound c3 hz, const_sound c2 hz]
      exact one_add_ne hg (by simp only [hb', groupsOf]; omega)
    by_cases hb0 : b = 0
    · rw [ite_eq_left (hC2.mpr hb0)] at hes
      simp only [chCalls, ← ha, ← hb', ha0, hb0, ↓reduceIte] at hk
      obtain ⟨k, rfl⟩ : ∃ k, ks = [k] := by
        have := kidsValid_len hk
        simp only [List.length_cons, List.length_nil] at this
        match ks, this with
        | [k], _ => exact ⟨k, rfl⟩
      obtain ⟨hkn, hkv, -⟩ := hk
      simp only [ite_true] at hkv
      rw [Tree.EveryKids, Tree.EveryKids]
      refine ⟨htl 1 k _ _ _ _ (by norm_num) tail_find1 t1p t1b (fun k hk f hf => (clLast_ne k hk f hf).2.2.2) hkn
        ?_ hkv kk hkk ff hff, trivial⟩
      rw [← copy2 hes y0 y1, ← copy2 hes y0' y1', hret]
    · rw [ite_eq_right (fun h => hb0 (hC2.mp h))] at hes
      simp only [chCalls, ← ha, ← hb', ha0, hb0, ↓reduceIte] at hk
      obtain ⟨k1, k2, rfl⟩ : ∃ k1 k2, ks = [k1, k2] := by
        have := kidsValid_len hk
        simp only [List.length_cons, List.length_nil] at this
        match ks, this with
        | [k1, k2], _ => exact ⟨k1, k2, rfl⟩
      obtain ⟨hn1, hv1, hn2, hv2, -⟩ := hk
      simp only [ite_true] at hv2
      rw [Tree.EveryKids, Tree.EveryKids, Tree.EveryKids]
      refine ⟨lastTokAll_kid hv1 (by rw [hn1]; exact clAvoid_in.1) _ kk hkk ff hff,
        htl 0 k2 _ _ _ _ (by norm_num) tail_find0 t0p t0b (fun k hk f hf => (clLast_ne k hk f hf).2.2.1) hn2
          ?_ hv2 kk hkk ff hff, trivial⟩
      rw [← copy2 hes z0 z1, ← copy2 hes z0' z1', hret]
  · have hC0 : σ chC ≠ 0 := fun h => ha0 (hC.mp h)
    rw [ite_eq_right hC0] at hes
    simp only [chCalls, ← ha, ← hb', ha0, ↓reduceIte] at hk
    obtain ⟨k1, k2, k3, rfl⟩ : ∃ k1 k2 k3, ks = [k1, k2, k3] := by
      have := kidsValid_len hk
      simp only [List.length_cons, List.length_nil] at this
      match ks, this with
      | [k1, k2, k3], _ => exact ⟨k1, k2, k3, rfl⟩
    obtain ⟨hn1, hv1, hn2, hv2, hn3, hv3, -⟩ := hk
    simp only [ite_true] at hv3
    rw [Tree.EveryKids, Tree.EveryKids, Tree.EveryKids, Tree.EveryKids]
    refine ⟨lastTokAll_kid hv1 (by rw [hn1]; exact clAvoid_in.2.1) _ kk hkk ff hff,
      lastTokAll_kid hv2 (by rw [hn2]; exact clAvoid_in.2.2.1) _ kk hkk ff hff,
      htl 0 k3 _ _ _ _ (by norm_num) tail_find0 t0p t0b (fun k hk f hf => (clLast_ne k hk f hf).2.2.1) hn3
        ?_ hv3 kk hkk ff hff, trivial⟩
    rw [← copy2 hes w0 w1, ← copy2 hes w0' w1', hret]

/-! ## The list -/

/-- `claim_list_digest`'s test `n_g + 1` and the copies returning the chain's digest. -/
theorem cd_copies :
    (atomsIn cdSel0).any (isConstAt (.n (val% «claim_list_digest» "s1#0")) 1 0) ∧
    (atomsIn cdSel0).any (isAddAt cdC (.n (val% «claim_list_digest» "n_g")) (.n (val% «claim_list_digest» "s1#0"))) ∧
    (atomsIn cdSel1).any (isCopyAt (.n (val% «claim_list_digest» "s3#0")) (.n (val% «claim_list_digest» "s0#0"))) ∧
    (atomsIn cdSel1).any (isCopyAt (.n (val% «claim_list_digest» "s3#0[1]"))
      (.n (val% «claim_list_digest» "s0#0[1]"))) ∧
    (atomsIn cdSel1).any (isCopyAt (.n (val% «claim_list_digest» "s0#0")) (.n (val% «claim_list_digest» "d0"))) ∧
    (atomsIn cdSel1).any (isCopyAt (.n (val% «claim_list_digest» "s0#0[1]")) (.n (val% «claim_list_digest» "d1"))) := by
  decide +kernel

/-- **A valid `claim_list_digest` tree of honest shape on the `n` claims `cells` at `g^eP`, returning their
digest**: its last claims' node is exact given its tokens, continuing `clPre n cells`. -/
theorem cl_tok {n eP : ℕ} (hn : n < 2 ^ 23) {t : Tree} {cells : List E} (hl : cells.length = claimCells * n)
    (hrd : ReadsAt rdm (gen ^ eP) cells)
    (hv : t.Valid coreProgram rdm [gen ^ eP, gen ^ n] (digestCells (keccak256 (cellsBytes cells))))
    (hH : NodeHonest coreProgram fn_idx% «claim_list_digest» (clQ n) (clCalls n) (clBufs n) (clTs n) t) :
    LastTokAll (clPre n cells) t := by
  obtain ⟨σ, ks, rfl, hQ, hcs, -, hT⟩ := hH
  obtain ⟨fn', hf', hp0, es, vs, hw, hret, hes, hk⟩ := hv
  rw [cd_find] at hf'
  obtain rfl := Option.some.inj hf'
  rw [hcs _ es vs cd_find hw] at hk
  have hw' := hw
  rw [cd_walk] at hw'
  obtain ⟨rfl, rfl⟩ := Out.ret.inj hw'
  simp only [List.map_cons, List.map_nil] at hret
  refine lastTokAll_node (fun k hk f hf => (clLast_ne k hk f hf).1) fun kk hkk ff hff => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp only [clCalls, ↓reduceIte] at hk
    cases ks with
    | nil => rw [Tree.EveryKids]; trivial
    | cons _ _ => exact hk.elim
  · obtain ⟨e0, e1, x0, x0', x1, x1'⟩ := cd_copies
    have hC : σ cdC ≠ 0 := by
      intro h
      rw [ite_eq_left h] at hes
      have hat := atoms_hold_of hes
      have := add_sound e1 hat
      rw [h, const_sound e0 hat, hQ.1] at this
      exact absurd ((one_add_ne rfl (by omega)).mp this.symm) (by omega)
    rw [ite_eq_right hC] at hes
    obtain ⟨h12, h13, h14⟩ := hQ.2.1 (by omega)
    have h0 : σ (.n (val% «claim_list_digest» "entries_ptr")) = gen ^ eP := by
      rw [cd_params] at hp0
      exact (List.cons.inj hp0).1
    rw [clCalls, ite_eq_right (by omega)] at hk hT
    obtain ⟨k1, k2, rfl⟩ : ∃ k1 k2, ks = [k1, k2] := by
      have := kidsValid_len hk
      simp only [List.length_cons, List.length_nil] at this
      match ks, this with
      | [k1, k2], _ => exact ⟨k1, k2, rfl⟩
    obtain ⟨hn1', hv1, hn2', hv2, -⟩ := hk
    have hv2' : k2.Valid coreProgram rdm (σ (.n (val% «claim_list_digest» "entries_ptr")) ::
        [σ (.n (val% «claim_list_digest» "n_g")), σ (.n (val% «claim_list_digest» "bigs")),
          σ (.n (val% «claim_list_digest» "groups")), σ (.n (val% «claim_list_digest» "rest"))])
        [σ (.n (val% «claim_list_digest» "d0")), σ (.n (val% «claim_list_digest» "d1"))] := hv2
    rw [h0, ← copy2 hes x0 x1, ← copy2 hes x0' x1', hret] at hv2'
    rw [Tree.EveryKids, Tree.EveryKids, Tree.EveryKids]
    exact ⟨lastTokAll_avoid hv1 (by rw [hn1']; exact clAvoid_in.2.2.2) _ kk hkk ff hff,
      ch_tok hn hl hrd hv2' (hT.2.1 rfl) kk hkk ff hff, trivial⟩

/-! ## Complete -/

/-- **Strengthening by a property of every valid tree satisfying the predicate, on the memories it runs on, at its
returns.** -/
theorem completeAtDTB_and_valid_out {fs : FnId → ℕ} {cert : FnId → V → ℕ} {k : ℕ} {f : FnId} {Lin : Layout}
    {args : List E} {Out : List E → Layout → Prop} {T Q : Tree → Prop} {B : ℕ}
    (h : CompleteAtDTB fs cert k f Lin args Out T B)
    (hQ : ∀ (rd : Reader), LowDef k rd → MemL rd Lin → ∀ (t : Tree) (rets : List E) (Lout : Layout), Out rets Lout →
      t.Valid coreProgram rd args rets → T t → Q t) :
    CompleteAtDTB fs cert k f Lin args Out (fun t => T t ∧ Q t) B := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm =>
    let ⟨t, ⟨hn', hv, hrest⟩, hT⟩ := hr rd hl hm
    ⟨t, ⟨hn', hv, hrest⟩, hT, hQ rd hl (Main.memL_append.mp hm).2 t rets Lout ho hv hT⟩⟩

/-- **`claim_list_digest_completeAtTB`, its last claims' `KECCAK`s exact given their tokens**, continuing
`clPre n cells`. -/
theorem claim_list_digest_completeAtTBK (fs : FnId → ℕ) (cert : FnId → V → ℕ) {Lin : Layout} {eP n : ℕ}
    {cells : List E} (hn : n < 2 ^ 23) (hl : cells.length = claimCells * n)
    (hLe : ∀ rd, MemL rd Lin → ReadsAt rd (gen ^ eP) cells) (hRe : ∀ i < cells.length, RegionL Lin (eP + i))
    {SB SK : FnId → ℕ}
    (hLS : TotalLe coreProgram fs fn_idx% «list_split» (fun _ => SB fn_idx% «list_split»))
    (hL0 : TotalLeOn coreProgram fs fn_idx% «claim_list_chain_loop0» LoopPre (fun a => logG (a.getD 1 0) *
      Main.iterK fs SK fn_idx% «claim_list_chain_loop0» + fs fn_idx% «claim_list_chain_loop0»))
    (hL1 : TotalLeOn coreProgram fs fn_idx% «claim_list_chain_loop1» LoopPre (fun a => logG (a.getD 1 0) *
      Main.iterK fs SK fn_idx% «claim_list_chain_loop1» + fs fn_idx% «claim_list_chain_loop1»))
    (hL2 : TotalLeOn coreProgram fs fn_idx% «claim_list_chain_loop2» LoopPre (fun a => logG (a.getD 1 0) *
      Main.iterK fs SK fn_idx% «claim_list_chain_loop2» + fs fn_idx% «claim_list_chain_loop2»))
    (hT0 : TotalLe coreProgram fs fn_idx% «claim_list_tail__L0» (fun _ => SB fn_idx% «claim_list_tail__L0»))
    (hT1 : TotalLe coreProgram fs fn_idx% «claim_list_tail__L1» (fun _ => SB fn_idx% «claim_list_tail__L1»))
    {d0 d1 : E} (hd : [d0, d1] = digestCells (keccak256 (cellsBytes cells))) :
    CompleteAtDTB fs cert 23 fn_idx% «claim_list_digest» Lin [gen ^ eP, gen ^ n] (Returns [d0, d1])
      (fun t => NodeHonest coreProgram fn_idx% «claim_list_digest» (clQ n) (clCalls n) (clBufs n) (clTs n) t ∧
        LastTokAll (clPre n cells) t)
      (clB fs SB SK n) :=
  completeAtDTB_and_valid_out (claim_list_digest_completeAtTB fs cert hn hl hLe hRe hLS hL0 hL1 hL2 hT0 hT1 hd)
    fun rd _ hLin t rets Lout ho hv hH => by
      obtain ⟨rfl, -⟩ := ho
      rw [hd] at hv
      exact cl_tok hn hl (hLe rd hLin) hv hH

end
end LeanVM.Guest.B1.Digest
