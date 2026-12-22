module

public import ProverAsm.Contract.Commit.MerkleSink
public import ProverAsm.Runtime.MerkleSiteRepL
public import ProverAsm.Heavy

/-!
# The Merkle sink absorbs, from the site's simulation

The Merkle site's machine instance (`merkle_obligations`) runs a claim's steps `cstep` from the claims'
states `l0`, simulating the model (`hs : cx.SimulatesL (RepL …) cstep`). The sink's call on the block
from row `first` is the one-block claim of block `first / 2^b` (`blockClaim`). Memory represents the
builder `st` and the blocks `done` (`SimRep`) when, with some claims' states, it represents the dispatch's
start with the blocks `done` begun (`RepL … (st, cx.pcsOf done)`), every claim of blocks not done still at
its first state. Then the sink absorbs (`sinkAbsorbs_sim`): `merkle_absorb_done` on the block's claim,
the block not done read from the flags (`MerkleFlagsOk`) and the block inside the tree from `Fits`.
-/

namespace ProverAsm.Contract.Commit.Merkle

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics ProverAsm.Runtime ProverAsm.Statement.Commit
  ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder

@[expose] public section

/-- The claim of the one block `β`. -/
def blockClaim (β : Nat) : Claim := ⟨β, β + 1, 0⟩

theorem claimBlocks_blockClaim (β : Nat) : Ctx.claimBlocks 0 (blockClaim β) = [β] := by
  simp [Ctx.claimBlocks, claimTasks, blockClaim]

section
variable {L : Type} {cx : Ctx} {p base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
  {d0 : DataMem} {Arena Free : BitVec 64 → Prop} {Out : (Nat → AbsorbPc) → BitVec 64 → Option UInt8}
  {OutFlags : (Nat → AbsorbPc) → Nat → Option UInt8} {Loc : (Claim → L) → (Nat → AbsorbPc) → Prop}
  {cstep : Claim → Nat → DataMem × L → DataMem × L}

/-- **Memory represents `st` and `done` for the simulation**: with some claims' states it represents the
dispatch's start with the blocks `done` begun, every claim whose blocks are not done at its first state. -/
def SimRep (cx : Ctx) (p base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat) (d0 : DataMem)
    (Arena Free : BitVec 64 → Prop) (Out : (Nat → AbsorbPc) → BitVec 64 → Option UInt8)
    (OutFlags : (Nat → AbsorbPc) → Nat → Option UInt8) (Loc : (Claim → L) → (Nat → AbsorbPc) → Prop)
    (l0 : Claim → L) (d : DataMem) (st : Builder) (done : Nat → Bool) : Prop :=
  ∃ ls, RepL p base uptr N cut d0 Arena Free Out OutFlags Loc (d, ls) (st, cx.pcsOf done) ∧
    ∀ c, (∀ β ∈ Ctx.claimBlocks 0 c, done β = false) → ls c = l0 c

/-- **A block the flags do not mark is not done**: with the flags of `n` blocks of `2^b` leaves out of
`2^h`, block `first / 2^b` of a fitting block that is not `MerkleDone` is not done. -/
theorem not_done_of_flags {n : Nat} (hF : MerkleFlagsOk cx p base uptr N cut d0 Arena Free Out OutFlags Loc n)
    {d : DataMem} {ls : Claim → L} {st : Builder} {done : Nat → Bool}
    (hR : RepL p base uptr N cut d0 Arena Free Out OutFlags Loc (d, ls) (st, cx.pcsOf done))
    (hL : mbLeaves p d = 2 ^ cx.sh.h) (hn : n * 2 ^ cx.sh.b = 2 ^ cx.sh.h) {first : Nat}
    (hβ : first / 2 ^ cx.sh.b < n) (hnd : ¬ MerkleDone p d first) : done (first / 2 ^ cx.sh.b) = false := by
  obtain ⟨hon, hoff⟩ := hF d ls st done hR
  by_cases ho : OnceDone p d
  · obtain ⟨-, hlen, hbytes⟩ := hon ho
    have hlen' : flagsLen p d = n := hlen.2
    have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hβ
    have hidx : flagIndex p d first = first / 2 ^ cx.sh.b := by
      unfold flagIndex
      rw [hL, hlen', ← hn, Nat.mul_div_cancel_left _ hn0]
    cases hd : done (first / 2 ^ cx.sh.b)
    · rfl
    · refine absurd ⟨ho, by rw [hidx, hlen']; exact hβ, ?_⟩ hnd
      rw [hidx, hbytes _ hβ, hd]
      decide
  · exact hoff ho |>.2 _

/-- **The Merkle sink absorbs, from the site's simulation**: a job whose block effect is its block's
claim's steps (`heff`), whose done blocks and fitting blocks are the site's (`MerkleDone`, `MerkleFits`),
on a tree of `2^h` leaves (`hL`) with `n` flags (`MerkleFlagsOk`, `hn`) and the block rows the transform
hands it hashing to the site's rows (`hrows`), absorbs for `SimRep`. -/
theorem sinkAbsorbs_sim
    (hs : cx.SimulatesL (RepL p base uptr N cut d0 Arena Free Out OutFlags Loc) cstep) (l0 : Claim → L)
    {n : Nat} (hF : MerkleFlagsOk cx p base uptr N cut d0 Arena Free Out OutFlags Loc n)
    (hn : n * 2 ^ cx.sh.b = 2 ^ cx.sh.h) {j : SinkJob}
    (heff : ∀ first xs d, j.eff first xs d =
      (runSteps (Ctx.mStepsL cstep 0 (blockClaim (first / 2 ^ cx.sh.b)))
        (d, l0 (blockClaim (first / 2 ^ cx.sh.b)))).1)
    (hdone : ∀ d f, j.Done d f ↔ MerkleDone p d f) (hfits : ∀ k f w d, j.Fits k f w d ↔ MerkleFits p k f w d)
    (hL : ∀ d, j.Inv d → mbLeaves p d = 2 ^ cx.sh.h)
    {rowsOf : List K → List (List UInt8)} {blk : Nat → List K}
    (hrows : ∀ β, rowsOf (blk (β * 2 ^ cx.sh.b)) = cx.rows β) :
    SinkAbsorbs cx.π j (SimRep cx p base uptr N cut d0 Arena Free Out OutFlags Loc l0) cx.sh.b rowsOf blk := by
  intro d st done first hI hND hFit hR
  obtain ⟨ls, hR, hl⟩ := hR
  rw [hdone] at hND
  rw [hfits] at hFit
  obtain ⟨-, hdv, hle, -, -⟩ := hFit
  rw [hL d hI] at hle
  generalize hβ : first / 2 ^ cx.sh.b = β
  have hpb : 0 < 2 ^ cx.sh.b := Nat.two_pow_pos _
  have hfirst : first = β * 2 ^ cx.sh.b := by rw [← hβ, Nat.div_mul_cancel hdv]
  have hG : 2 ^ cx.sh.h = cx.G0 * 2 ^ cx.sh.b := by
    show 2 ^ cx.sh.h = 2 ^ (cx.sh.h - cx.sh.b) * 2 ^ cx.sh.b
    rw [← Nat.pow_add, Nat.sub_add_cancel cx.sh.b_le_h]
  have hβG : β < cx.G0 := by
    rw [hfirst, hG] at hle
    have : (β + 1) * 2 ^ cx.sh.b ≤ cx.G0 * 2 ^ cx.sh.b := by rw [Nat.succ_mul]; omega
    have := Nat.le_of_mul_le_mul_right this hpb
    omega
  have hnG : n = cx.G0 := by
    rw [hG] at hn; exact Nat.eq_of_mul_eq_mul_right hpb hn
  have hd : done β = false := by
    rw [← hβ]; exact not_done_of_flags hF hR (hL d hI) hn (by rw [hβ, hnG]; exact hβG) hND
  have hl0 : ls (blockClaim β) = l0 (blockClaim β) :=
    hl _ fun β' hβ' => by rw [claimBlocks_blockClaim, List.mem_singleton] at hβ'; rw [hβ']; exact hd
  have h := merkle_absorb_done hs l0 0 (blockClaim β) hR hl0 fun β' hβ' => by
    rw [claimBlocks_blockClaim, List.mem_singleton] at hβ'; rw [hβ']; exact ⟨hβG, hd⟩
  rw [claimBlocks_blockClaim] at h
  have e2 : (fun t => done t || decide (t ∈ [β])) = fun g => done g || g == β := by
    funext t; simp only [List.mem_singleton]; rfl
  rw [e2] at h
  have hm : j.eff first (blk first) d =
      (runSteps (Ctx.mStepsL cstep 0 (blockClaim β)) (d, l0 (blockClaim β))).1 := by rw [heff, hβ]
  have habs : st.absorb cx.π first (rowsOf (blk first)) = st.absorb cx.π (β * 2 ^ cx.sh.b) (cx.rows β) := by
    rw [hfirst, hrows]
  rw [hm, habs]
  refine ⟨_, h, fun c hc => ?_⟩
  · -- the other claims keep their first state
    by_cases hcb : c = blockClaim β
    · subst hcb
      have := hc β (by rw [claimBlocks_blockClaim]; exact List.mem_singleton_self _)
      simp at this
    · rw [ite_eq_right hcb]
      exact hl c fun β' hβ' => by
        have := hc β' hβ'
        simp only [Bool.or_eq_false_iff] at this
        exact this.1

end

#guard_axioms sinkAbsorbs_sim

end

end ProverAsm.Contract.Commit.Merkle
