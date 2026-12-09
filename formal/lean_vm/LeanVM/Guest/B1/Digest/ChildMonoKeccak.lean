/-
  LeanVM.Guest.B1.Digest.ChildMonoKeccak

  The `KECCAK`s of `child_claim_list_mono`, its frame loops and `child_claim_list_mono_last__L*` are exact.
-/

module

public import LeanVM.Guest.B1.Digest.ChainKeccak
public import LeanVM.Guest.B1.Digest.ClaimSpecs
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«child_claim_list_mono»
import LeanVM.Guest.Data.ValNames.«child_claim_list_mono_loop0»
import LeanVM.Guest.Data.ValNames.«child_claim_list_mono_loop1»
import LeanVM.Guest.Data.ValNames.«child_claim_list_mono_loop2»

/-!
# A child's claim list by a gap walk

`child_claim_list_mono` hashes the claims it reads along a gap walk of this node's table in the claim list's sponge:
its first frame fresh (`keccakExactAt_frames`), each loop's frame continuing the record before
(`keccakExactAt_loop`), `child_claim_list_mono_last__L{k}_L{f}` the last `k` claims and the digest
(`keccakExactAt_lastFam`).

Each lemma's hypotheses are its chain's (`ChainKeccak.lean`): the state its first token names, its tokens naming
its states (`ChainSpec.Tokens`), and the digest it returns. No `KECCAK` here writes a data word that nothing pins.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value LeanVM.Guest.Value.Keccak

@[expose] public section

/-! ## The first frame -/

theorem ccm_framesOk :
    framesOk (fn% «child_claim_list_mono») (.n (val% «child_claim_list_mono» "s4#1"))
      (.n (val% «child_claim_list_mono» "s4.e.s0#1")) (.n (val% «child_claim_list_mono» "bigs"))
      (.n (val% «child_claim_list_mono» "groups")) (.n (val% «child_claim_list_mono» "s4#0"))
      (.n (val% «child_claim_list_mono» "s4.e.s0#0")) = true := by decide +kernel

/-- **`child_claim_list_mono`'s `KECCAK`s are exact**: its first big frame's tokens name its states when `bigs ≠ 1`,
else its first group frame's when `groups ≠ 1`, each from the zero state. -/
theorem child_claim_list_mono_keccakExact {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «child_claim_list_mono»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (hbig : σ (.n (val% «child_claim_list_mono» "bigs")) ≠ 1 →
      (bigSpec (fn% «child_claim_list_mono»)).Tokens rd σ zeroState)
    (hgrp : σ (.n (val% «child_claim_list_mono» "bigs")) = 1 → σ (.n (val% «child_claim_list_mono» "groups")) ≠ 1 →
      (grpSpec (fn% «child_claim_list_mono»)).Tokens rd σ zeroState) :
    KeccakExactAt coreProgram rd fn_idx% «child_claim_list_mono» σ :=
  keccakExactAt_frames (coreProgram_find?_at (j := idx% «child_claim_list_mono») rfl) ccm_framesOk hw hes hbig hgrp

/-! ## The frame loops -/

theorem ccml0_loopOk : frameLoopOk (fn% «child_claim_list_mono_loop0»)
    (.n (val% «child_claim_list_mono_loop0» "s2.i2:mono_frame.s4.i0:chain_blocks.s0.e.s0#0")) = true :=
    by decide +kernel
theorem ccml1_loopOk : frameLoopOk (fn% «child_claim_list_mono_loop1»)
    (.n (val% «child_claim_list_mono_loop1» "s2.i2:mono_frame.s4.i0:chain_blocks.s0.e.s0#0")) = true :=
    by decide +kernel
theorem ccml2_loopOk : frameLoopOk (fn% «child_claim_list_mono_loop2»)
    (.n (val% «child_claim_list_mono_loop2» "s2.i2:mono_frame.s4.i0:chain_blocks.s0.e.s0#0")) = true :=
    by decide +kernel

/-- **`child_claim_list_mono_loop0`'s `KECCAK`s are exact**: continuing the state `S` its loaded token names. -/
theorem child_claim_list_mono_loop0_keccakExact {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «child_claim_list_mono_loop0»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    {S : KeccakState} (hS : rd.TokenOf
      (σ (.n (val% «child_claim_list_mono_loop0» "s2.i2:mono_frame.s4.i0:chain_blocks.s0.e.s0#0"))) S)
    (htok : (loopSpec (fn% «child_claim_list_mono_loop0»)).Tokens rd σ S) :
    KeccakExactAt coreProgram rd fn_idx% «child_claim_list_mono_loop0» σ :=
  keccakExactAt_loop (coreProgram_find?_at (j := idx% «child_claim_list_mono_loop0») rfl) ccml0_loopOk hw hes hS htok

/-- **`child_claim_list_mono_loop1`'s `KECCAK`s are exact**: continuing the state `S` its loaded token names. -/
theorem child_claim_list_mono_loop1_keccakExact {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «child_claim_list_mono_loop1»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    {S : KeccakState} (hS : rd.TokenOf
      (σ (.n (val% «child_claim_list_mono_loop1» "s2.i2:mono_frame.s4.i0:chain_blocks.s0.e.s0#0"))) S)
    (htok : (loopSpec (fn% «child_claim_list_mono_loop1»)).Tokens rd σ S) :
    KeccakExactAt coreProgram rd fn_idx% «child_claim_list_mono_loop1» σ :=
  keccakExactAt_loop (coreProgram_find?_at (j := idx% «child_claim_list_mono_loop1») rfl) ccml1_loopOk hw hes hS htok

/-- **`child_claim_list_mono_loop2`'s `KECCAK`s are exact**: continuing the state `S` its loaded token names. -/
theorem child_claim_list_mono_loop2_keccakExact {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «child_claim_list_mono_loop2»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    {S : KeccakState} (hS : rd.TokenOf
      (σ (.n (val% «child_claim_list_mono_loop2» "s2.i2:mono_frame.s4.i0:chain_blocks.s0.e.s0#0"))) S)
    (htok : (loopSpec (fn% «child_claim_list_mono_loop2»)).Tokens rd σ S) :
    KeccakExactAt coreProgram rd fn_idx% «child_claim_list_mono_loop2» σ :=
  keccakExactAt_loop (coreProgram_find?_at (j := idx% «child_claim_list_mono_loop2») rfl) ccml2_loopOk hw hes hS htok

/-! ## The last claims -/

/-- `child_claim_list_mono_last__L{k}_L{f}`'s index. -/
abbrev ccmLastIdx (k f : ℕ) : ℕ := lastFamIdx idx% «child_claim_list_mono_last__L0_L1» idx% «child_claim_list_mono_last__L0_L0» k f

/-- `child_claim_list_mono_last__L{k}_L{f}`. -/
noncomputable abbrev ccmLastFn (k f : ℕ) : Fn := lastFamFn idx% «child_claim_list_mono_last__L0_L1» idx% «child_claim_list_mono_last__L0_L0» k f

/-- `child_claim_list_mono_last__L{k}_L{f}`'s chain: the hash of its `k` claims' cells. -/
noncomputable abbrev ccmLastSpec (k f : ℕ) : ChainSpec := lastSpec (ccmLastFn k f) (claimCells * k)

theorem ccmLast_famOk :
    lastFamOk idx% «child_claim_list_mono_last__L0_L1» idx% «child_claim_list_mono_last__L0_L0» claimGroup claimCells = true := by
  decide +kernel

/-- **`child_claim_list_mono_last__L{k}_L{f}`'s `KECCAK`s are exact**, `k < CLAIM_GROUP`: continuing the state after the
whole blocks `pre` (named by the record's token, `pre = []` when fresh), its tokens naming its states, returning the
digest of `pre` and its claims' cells. -/
theorem child_claim_list_mono_last_keccakExact {k f : ℕ} (hk : k < claimGroup) (hf : f < 2) {rdm rd : Reader}
    {σ : Val} {es : List Ev} {vs : List V} (hw : walk σ (ccmLastFn k f).body = .ret es vs)
    (hes : ∀ e ∈ es, e.Holds rdm σ) {pre : List UInt8} {n : ℕ} (hpre : pre.length = rate * n)
    (hS : InitR rd ((ccmLastSpec k f).init.map σ) (absorbChunks n zeroState pre))
    (htok : (ccmLastSpec k f).Tokens rd σ (absorbChunks n zeroState pre))
    (hout : vs.map σ = digestCells (keccak256 (pre ++ cellsBytes ((ccmLastSpec k f).vals σ)))) :
    KeccakExactAt coreProgram rd (ccmLastIdx k f + 1) σ :=
  keccakExactAt_lastFam ccmLast_famOk hk hf hw hes hpre hS htok hout

end
end LeanVM.Guest.B1.Digest
