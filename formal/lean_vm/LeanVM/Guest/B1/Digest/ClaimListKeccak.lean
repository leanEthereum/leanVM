/-
  LeanVM.Guest.B1.Digest.ClaimListKeccak

  The `KECCAK`s of the declared claim lists' functions are exact: `claim_list_digest`, `claim_list_chain`, its frame
  loops, `claim_list_last__L*` and `child_claim_list_digest`.
-/

module

public import LeanVM.Guest.B1.Digest.ChainKeccak
public import LeanVM.Guest.B1.Digest.ClaimSpecs
public import LeanVM.Guest.B1.Digest.ClaimDigestPlaced
public import LeanVM.Guest.B1.Digest.ChildDigestPlaced
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«child_claim_list_digest»
import LeanVM.Guest.Data.ValNames.«claim_list_chain»
import LeanVM.Guest.Data.ValNames.«claim_list_chain_loop0»
import LeanVM.Guest.Data.ValNames.«claim_list_chain_loop1»
import LeanVM.Guest.Data.ValNames.«claim_list_chain_loop2»
import LeanVM.Guest.Data.ValNames.«claim_list_digest»

/-!
# The claim lists' chains

A claim list's hash is one sponge over its claims' cells, cut into frames (`ChainKeccak.lean`):

* `claim_list_digest` and `child_claim_list_digest` hash the empty message at `n_g = 1` (`keccakExactAt_empty`);
* `claim_list_chain` starts the sponge with its first big frame (`bigs ≠ 1`) or its first group frame
  (`groups ≠ 1`), both fresh (`keccakExactAt_frames`);
* its loops each hash one frame continuing the token of the record before (`keccakExactAt_loop`);
* `claim_list_last__L{k}_L{f}` hashes the last `k` claims, fresh (`f = 1`) or continuing the last record's token,
  and returns the digest (`keccakExactAt_lastFam`).

Each lemma's hypotheses are its chain's: the state its first token names, its tokens naming its states
(`ChainSpec.Tokens`), and the digest it returns. No `KECCAK` here writes a data word that nothing pins.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value LeanVM.Guest.Value.Keccak

@[expose] public section

/-! ## The empty lists -/

theorem cd_emptyOk : emptyOk (fn% «claim_list_digest») (.n (val% «claim_list_digest» "s1#1"))
    (.n (val% «claim_list_digest» "n_g")) (.n (val% «claim_list_digest» "s1#0")) = true := by decide +kernel

/-- **`claim_list_digest`'s `KECCAK` is exact**: on a node whose path holds on a reader of the memory, returning the
empty string's digest when `n_g = 1`. -/
theorem claim_list_digest_keccakExact {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «claim_list_digest»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (hout : σ (.n (val% «claim_list_digest» "n_g")) = 1 → vs.map σ = digestCells (keccak256 [])) :
    KeccakExactAt coreProgram rd fn_idx% «claim_list_digest» σ :=
  keccakExactAt_empty (coreProgram_find?_at (j := idx% «claim_list_digest») rfl) cd_emptyOk hw hes hout

/-- **A valid `claim_list_digest` node of honest shape is exact** on every table: `clQ` gives the empty list's
returned digest. -/
theorem clHonest_keccakExact {n : ℕ} {t : Tree} {rdm rd : Reader} {args rets : List E}
    (ht : Budget.NodeHonest coreProgram fn_idx% «claim_list_digest» (clQ n) (clCalls n) (clBufs n) (clTs n) t)
    (hv : t.Valid coreProgram rdm args rets) : KeccakExactAt coreProgram rd t.name t.val := by
  obtain ⟨σ, ks, rfl, hQ, -⟩ := ht
  obtain ⟨fn, hf, -, es, vs, hw, -, hes, -⟩ := id hv
  rw [cd_find] at hf
  cases hf
  have hw' := hw
  rw [cd_walk] at hw'
  cases hw'
  exact claim_list_digest_keccakExact hw hes fun h1 => hQ.2.2 h1

theorem ccd_emptyOk : emptyOk (fn% «child_claim_list_digest») (.n (val% «child_claim_list_digest» "s1#1"))
    (.n (val% «child_claim_list_digest» "n_g")) (.n (val% «child_claim_list_digest» "s1#0")) = true := by decide +kernel

/-- **`child_claim_list_digest`'s `KECCAK` is exact**: on a node whose path holds on a reader of the memory,
returning the empty string's digest when `n_g = 1`. -/
theorem child_claim_list_digest_keccakExact {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «child_claim_list_digest»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (hout : σ (.n (val% «child_claim_list_digest» "n_g")) = 1 → vs.map σ = digestCells (keccak256 [])) :
    KeccakExactAt coreProgram rd fn_idx% «child_claim_list_digest» σ :=
  keccakExactAt_empty (coreProgram_find?_at (j := idx% «child_claim_list_digest») rfl) ccd_emptyOk hw hes hout

/-- **A valid `child_claim_list_digest` node of honest shape is exact** on every table: `ccQH` gives the empty
list's returned digest. -/
theorem ccHonestH_keccakExact {n : ℕ} {mono : Bool} {h : E} {t : Tree} {rdm rd : Reader} {args rets : List E}
    (ht : ccHonestH n mono h t) (hv : t.Valid coreProgram rdm args rets) :
    KeccakExactAt coreProgram rd t.name t.val := by
  obtain ⟨σ, ks, rfl, hQ, -⟩ := ht
  obtain ⟨fn, hf, -, es, vs, hw, -, hes, -⟩ := id hv
  rw [cc_find] at hf
  cases hf
  have hw' := hw
  rw [cc_walk] at hw'
  cases hw'
  exact child_claim_list_digest_keccakExact hw hes fun h1 => hQ.2.2 h1

/-! ## The first frame -/

theorem clc_framesOk :
    framesOk (fn% «claim_list_chain») (.n (val% «claim_list_chain» "s6#1")) (.n (val% «claim_list_chain» "s6.e.s0#1"))
      (.n (val% «claim_list_chain» "bigs")) (.n (val% «claim_list_chain» "groups"))
      (.n (val% «claim_list_chain» "s6#0")) (.n (val% «claim_list_chain» "s6.e.s0#0")) = true := by decide +kernel

/-- **`claim_list_chain`'s `KECCAK`s are exact**: its first big frame's tokens name its states when `bigs ≠ 1`,
else its first group frame's when `groups ≠ 1`, each from the zero state. -/
theorem claim_list_chain_keccakExact {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «claim_list_chain»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (hbig : σ (.n (val% «claim_list_chain» "bigs")) ≠ 1 → (bigSpec (fn% «claim_list_chain»)).Tokens rd σ zeroState)
    (hgrp : σ (.n (val% «claim_list_chain» "bigs")) = 1 → σ (.n (val% «claim_list_chain» "groups")) ≠ 1 → (grpSpec
      (fn% «claim_list_chain»)).Tokens rd σ zeroState) :
    KeccakExactAt coreProgram rd fn_idx% «claim_list_chain» σ :=
  keccakExactAt_frames (coreProgram_find?_at (j := idx% «claim_list_chain») rfl) clc_framesOk hw hes hbig hgrp

/-! ## The frame loops -/

theorem cll0_loopOk : frameLoopOk (fn% «claim_list_chain_loop0»)
    (.n (val% «claim_list_chain_loop0» "s1.i7:claim_frame.s1.i0:chain_blocks.s0.e.s0#1")) = true := by decide +kernel
theorem cll1_loopOk : frameLoopOk (fn% «claim_list_chain_loop1»)
    (.n (val% «claim_list_chain_loop1» "s1.i10:claim_frame.s1.i0:chain_blocks.s0.e.s0#1")) = true := by decide +kernel
theorem cll2_loopOk : frameLoopOk (fn% «claim_list_chain_loop2»)
    (.n (val% «claim_list_chain_loop2» "s1.i7:claim_frame.s1.i0:chain_blocks.s0.e.s0#1")) = true := by decide +kernel

/-- **`claim_list_chain_loop0`'s `KECCAK`s are exact**: continuing the state `S` its loaded token names. -/
theorem claim_list_chain_loop0_keccakExact {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «claim_list_chain_loop0»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    {S : KeccakState} (hS : rd.TokenOf
      (σ (.n (val% «claim_list_chain_loop0» "s1.i7:claim_frame.s1.i0:chain_blocks.s0.e.s0#1"))) S)
    (htok : (loopSpec (fn% «claim_list_chain_loop0»)).Tokens rd σ S) :
    KeccakExactAt coreProgram rd fn_idx% «claim_list_chain_loop0» σ :=
  keccakExactAt_loop (coreProgram_find?_at (j := idx% «claim_list_chain_loop0») rfl) cll0_loopOk hw hes hS htok

/-- **`claim_list_chain_loop1`'s `KECCAK`s are exact**: continuing the state `S` its loaded token names. -/
theorem claim_list_chain_loop1_keccakExact {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «claim_list_chain_loop1»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    {S : KeccakState} (hS : rd.TokenOf
      (σ (.n (val% «claim_list_chain_loop1» "s1.i10:claim_frame.s1.i0:chain_blocks.s0.e.s0#1"))) S)
    (htok : (loopSpec (fn% «claim_list_chain_loop1»)).Tokens rd σ S) :
    KeccakExactAt coreProgram rd fn_idx% «claim_list_chain_loop1» σ :=
  keccakExactAt_loop (coreProgram_find?_at (j := idx% «claim_list_chain_loop1») rfl) cll1_loopOk hw hes hS htok

/-- **`claim_list_chain_loop2`'s `KECCAK`s are exact**: continuing the state `S` its loaded token names. -/
theorem claim_list_chain_loop2_keccakExact {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «claim_list_chain_loop2»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    {S : KeccakState} (hS : rd.TokenOf
      (σ (.n (val% «claim_list_chain_loop2» "s1.i7:claim_frame.s1.i0:chain_blocks.s0.e.s0#1"))) S)
    (htok : (loopSpec (fn% «claim_list_chain_loop2»)).Tokens rd σ S) :
    KeccakExactAt coreProgram rd fn_idx% «claim_list_chain_loop2» σ :=
  keccakExactAt_loop (coreProgram_find?_at (j := idx% «claim_list_chain_loop2») rfl) cll2_loopOk hw hes hS htok

/-! ## The last claims -/

/-- `claim_list_last__L{k}_L{f}`'s index. -/
abbrev clLastIdx (k f : ℕ) : ℕ := lastFamIdx idx% «claim_list_last__L0_L1» idx% «claim_list_last__L0_L0» k f

/-- `claim_list_last__L{k}_L{f}`. -/
noncomputable abbrev clLastFn (k f : ℕ) : Fn := lastFamFn idx% «claim_list_last__L0_L1» idx% «claim_list_last__L0_L0» k f

/-- `claim_list_last__L{k}_L{f}`'s chain: the hash of its `k` claims' cells. -/
noncomputable abbrev clLastSpec (k f : ℕ) : ChainSpec := lastSpec (clLastFn k f) (claimCells * k)

theorem clLast_famOk :
    lastFamOk idx% «claim_list_last__L0_L1» idx% «claim_list_last__L0_L0» claimGroup claimCells = true := by
  decide +kernel

/-- **`claim_list_last__L{k}_L{f}`'s `KECCAK`s are exact**, `k < CLAIM_GROUP`: continuing the state after the whole
blocks `pre` (named by the record's token, `pre = []` when fresh), its tokens naming its states, returning the
digest of `pre` and its claims' cells. -/
theorem claim_list_last_keccakExact {k f : ℕ} (hk : k < claimGroup) (hf : f < 2) {rdm rd : Reader} {σ : Val}
    {es : List Ev} {vs : List V} (hw : walk σ (clLastFn k f).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    {pre : List UInt8} {n : ℕ} (hpre : pre.length = rate * n)
    (hS : InitR rd ((clLastSpec k f).init.map σ) (absorbChunks n zeroState pre))
    (htok : (clLastSpec k f).Tokens rd σ (absorbChunks n zeroState pre))
    (hout : vs.map σ = digestCells (keccak256 (pre ++ cellsBytes ((clLastSpec k f).vals σ)))) :
    KeccakExactAt coreProgram rd (clLastIdx k f + 1) σ :=
  keccakExactAt_lastFam clLast_famOk hk hf hw hes hpre hS htok hout

end
end LeanVM.Guest.B1.Digest
