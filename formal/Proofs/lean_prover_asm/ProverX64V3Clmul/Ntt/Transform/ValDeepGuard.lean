module

public import ProverX64V3Clmul.Ntt.Transform.ValLinT
public import ProverAsm.Contract.Commit.MerkleStepFoot

/-!
# The deep pass's claims keep the Merkle flags in `Arena` (`hfe` of route (a′) on the deep claim's result)

Route (a′) converts the deep pass's `Same` (`SameAfterCell`: up to worker `0`'s `SCRATCH` cell, then the sink's
`Same`) to the sink's `Same` at the actual claims' results (`JobSpecInLive.of_outside`). For the Merkle sink the
conversion is `merkle_conv`, which needs the result's flags, once allocated, in `Arena` (`hfe`). These lemmas give
`hfe` on the deep claim's result from the guard at the claim's start (`FlagsGuard`, carried as the claims'
readiness by route (i)):

- `FlagsGuard.of_writeWin`: the window's write keeps the guard, the builder's header off the window;
- `FlagsGuard.of_deepTaskEff`: a deep task keeps it (the window's write unless deferred, then the sink's call);
- `FlagsGuard.of_deepClaim`: a deep claim keeps it (`loopEff`), and so its result has `hfe`;
- `deep_merkle_conv`: the conversion `JobSpecInLive.of_outside` takes, on the claims whose start has the guard.

The deep pass's other effects (the window's rows) are not involved: the header is off the window.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder

@[expose] public section

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {a : BitVec 64}
  {MPre : Nat → List K → DataMem → Prop}

/-- **The window's write keeps the guard**, the builder's header off the window (`cx` any context: the header's
words are the same for every context). -/
theorem FlagsGuard.of_writeWin (cx : Ctx) {d : DataMem} (hg : FlagsGuard p Arena d) {w : BitVec 64}
    {numNtts firstRow held : Nat} {f : ProverAsm.Model.Ntt.Buf} (hnw : 8 * (held * numNtts) ≤ 2 ^ 64)
    (hhw : ∀ i < mbBytes, ¬ InRange w (8 * (held * numNtts)) (p + BitVec.ofNat 64 i)) :
    FlagsGuard p Arena (writeWin d w numNtts firstRow held f) :=
  hg.of_hdr cx fun i hi ↦ writeWin_get_off hnw (hhw i hi)

/-- **A deep task keeps the guard**, with the Merkle sink (its flags placed at `a`, `G0` bytes of `Arena`): the
window's write unless deferred, the header off the window; then the sink's call. -/
theorem FlagsGuard.of_deepTaskEff (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (P : ProverAsm.Model.Ntt.Plan)
    {lt firstRow held : Nat} {w : BitVec 64} (defer : Bool) (hnw : 8 * (held * P.numNtts) ≤ 2 ^ 64)
    (hhw : ∀ i < mbBytes, ¬ InRange w (8 * (held * P.numNtts)) (p + BitVec.ofNat 64 i)) (i : Nat) {d : DataMem}
    (hg : FlagsGuard p Arena d) :
    FlagsGuard p Arena (deepTaskEff P lt firstRow held w
      (some (merkleJob p base units uptr N cut lh tabs Arena Free (merkleEff cx p base uptr N cut Arena a) MPre))
      defer i d) := by
  unfold deepTaskEff
  dsimp only [merkleJob]
  refine FlagsGuard.of_merkleEff hL hfa _ _ ?_
  split
  · exact hg
  · exact FlagsGuard.of_writeWin cx hg hnw hhw

/-- **A deep claim keeps the guard** (its tasks in order, `loopEff`): the result's flags, once allocated, are in
`Arena` when the claim's start's are (`hfe` of route (a′) on the deep claim's result). -/
theorem FlagsGuard.of_deepClaim (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (P : ProverAsm.Model.Ntt.Plan)
    {lt firstRow held : Nat} {w : BitVec 64} (defer : Bool) (hnw : 8 * (held * P.numNtts) ≤ 2 ^ 64)
    (hhw : ∀ i < mbBytes, ¬ InRange w (8 * (held * P.numNtts)) (p + BitVec.ofNat 64 i)) (c : Claim)
    {d : DataMem} (hg : FlagsGuard p Arena d) :
    FlagsGuard p Arena (loopEff (deepTaskEff P lt firstRow held w
      (some (merkleJob p base units uptr N cut lh tabs Arena Free (merkleEff cx p base uptr N cut Arena a) MPre))
      defer) c d) :=
  loopEff_keep (fun i _ h ↦ FlagsGuard.of_deepTaskEff hL hfa P defer hnw hhw i h) c d hg

/-- **The deep pass's `Same` converts to the Merkle sink's at a claim's result** (`JobSpecInLive.of_outside`'s
`hconv`, route (a′)): from `d'` `MerkleSame` as the claim's result and `d` equal to `d'` but on bytes `C` of the
scratch cells `Free` (worker `0`'s `SCRATCH` cell), `d` is `MerkleSame` as the result, for a claim whose start has
the flags in `Arena` (`hfe` by `FlagsGuard.of_deepClaim`). -/
theorem deep_merkle_conv (hL : Layout p base uptr N cut Arena Free) (hAF : ∀ q, Arena q → ¬ Free q)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (P : ProverAsm.Model.Ntt.Plan)
    {lt firstRow held : Nat} {w : BitVec 64} (defer : Bool) (hnw : 8 * (held * P.numNtts) ≤ 2 ^ 64)
    (hhw : ∀ i < mbBytes, ¬ InRange w (8 * (held * P.numNtts)) (p + BitVec.ofNat 64 i))
    {C : BitVec 64 → Prop} (hC : ∀ q, C q → Free q) (c : Claim) {d0 : DataMem} (hg : FlagsGuard p Arena d0)
    {d d' : DataMem} (hdd : SameOutside d d' C)
    (hb : MerkleSame p Arena Free d' (loopEff (deepTaskEff P lt firstRow held w
      (some (merkleJob p base units uptr N cut lh tabs Arena Free (merkleEff cx p base uptr N cut Arena a) MPre))
      defer) c d0)) :
    MerkleSame p Arena Free d (loopEff (deepTaskEff P lt firstRow held w
      (some (merkleJob p base units uptr N cut lh tabs Arena Free (merkleEff cx p base uptr N cut Arena a) MPre))
      defer) c d0) :=
  merkle_conv cx hL hAF hC (FlagsGuard.of_deepClaim hL hfa P defer hnw hhw c hg) hdd hb

end

end

end ProverX64V3Clmul.Ntt.Transform
