/-
  Rv64mcFaithful.ProofF.Shared.Lemmas.Transcript

  **The transcript and proof representations' lemmas, announced** (review wt2-contracts R1-6). This module will hold
  them; until they land (from wave T2's `next_scalar` proof, whose private versions exist), other tracks must not
  write private copies: state what you need against these names and take them as hypotheses if you cannot wait. The
  statements below are the ones that will land, up to argument order (`env`, `M`, `M'` implicit).

  * `ProofAtH.keep (h : ProofAtH env M q pf bs) (hf : FrameW W M M') (hq : ∀ x, q.toNat / 8 * 8 ≤ x.toNat →
    x.toNat < q.toNat + GenF.Layouts.Proof.byteSize → ¬ W x) (hbs : ∀ b ∈ bs, ∀ x : Word, b.addr / 8 * 8 ≤ x.toNat →
    x.toNat < b.addr + b.size → ¬ W x) : ProofAtH env M' q pf bs`: kept under a frame missing the `Proof`'s 48
    bytes and every block it owns (digests are read byte by byte, so from each block's address rounded down).
  * `TranscriptAtH.keep (h : TranscriptAtH env M a t bs) (hf : FrameW W M M') (ha : the transcript's 360 bytes miss
    W) (hq : the `Proof`'s 48 bytes miss W) (hbs : the blocks miss W) : TranscriptAtH env M' a t bs`.
  * `VecAtH.keep (h : VecAtH sz ElemAt M a xs bs) (hf : FrameW W M M') (hhdr : the header's three words miss W)
    (hbs : the blocks of bs miss W) (hel : ∀ p x eb, (∀ o < sz, ¬ W (p + o)) → (eb's blocks miss W) →
    ElemAt M p x eb → ElemAt M' p x eb) : VecAtH sz ElemAt M' a xs bs`: for elements owning blocks (the openings),
    beside `Repr/Vec.lean`'s `PVecAtH.keep`.
  * `TranscriptAtH.of_sponge (h : TranscriptAtH env M a t bs) (hs : SpongeAt M' (a + sponge) s) (ho : M'.getMem
    (a + stream_offset) = BitVec.ofNat 64 o) (hk : M' agrees with M on the proof word, the opening offset, checked,
    the `Proof`'s 48 bytes and the blocks) (hle : o ≤ t.proof.stream.length) : TranscriptAtH env M' a { t with
    sponge := s, streamOffset := o } bs`: the update every transcript method makes.
  * `TranscPre.callee (h : TranscPre env sp a t bs m) (hsp : sp'.toNat ≤ sp.toNat) : TranscPre env sp' a t bs m`:
    a caller's `TranscPre` at its callee's lower stack pointer (`ReadOk`/`DstOk` are monotone in it).
  * `OffFree.mono (h : OffFree env live a n) (hl : ∀ b ∈ live, b ∈ live') : OffFree env live' a n`: after every call
    that adds a block.
  * `TranscSlotPre.next`: the next call's `TranscSlotPre` from a heap-using transcript call's `some` post, bundling
    `TranscPre.callee`, `OffFree.mono` and the post's `proofAddr m' a = proofAddr m a` (with the caller's facts that
    its slot and inputs are kept).
  * `InHeapB.of_canon (hat : AllocAt env.alloc M h live) (hb : b ∈ live) : InHeapB env b` and `OffFree.of_block
    (hb : b ∈ live) (hlo : b.addr ≤ a.toNat) (hhi : a.toNat + n ≤ b.addr + b.size) : OffFree env live a n`: from
    `Canon.block` (every block in use 8-aligned inside the heap).
  * `ESliceH.sub (h : ESliceH env sp ptr len xs M) (hk : k ≤ xs.length) : ESliceH env sp (ptr + BitVec.ofNat 64
    (16 * k)) (BitVec.ofNat 64 (xs.length - k)) (xs.drop k) M`: a sub-slice `&v[k..]`.
  * `SliceEAt.keep (h : SliceEAt env sp M a xs) (hf : FrameW W M M') (ha : the slice's 16 bytes miss W) (he : its
    elements' bytes miss W) : SliceEAt env sp M' a xs`: a slice kept across the stores that build the next entries
    of a slice table.
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Runtime
