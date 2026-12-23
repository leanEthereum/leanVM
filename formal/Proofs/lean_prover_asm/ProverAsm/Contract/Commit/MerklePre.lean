module

public import ProverAsm.Contract.Commit.MerkleSinkSim
public import ProverAsm.Runtime.MerkleInst.Simulates
public import ProverAsm.Bus.X64.Coarsen.Kit

/-!
# The Merkle sink's per-call precondition

`SinkJob.Pre` for the Merkle builder (`MerklePre`, the user-approved decision 1): a call on the block
from row `f`, handed the rows `xs`, needs `xs` to be the block's finished rows (`blk f`) and memory that,
with every claim at its first state, represents the start of a dispatch (`Ctx.MPreL` of the site's
representation `MerkleInst.Rep` from some start memory `d0`). The start memory is existential: a
dispatch's start is the memory the window's dispatch begins from, and the fragment writes between two
windows (`d0` fixes only the nodes not written yet and the bytes outside the builder, `Arena`, `Free`
and the flags' pointer). The job's `Free` is empty and its `Arena` the start runtime's changeable memory
but the builder's and the table's blocks; both are `merkleJob`'s parameters, which the fragment's
instance (`JInst`) fixes.

- `merklePre_of_simRep`: any memory the sink's lemmas represent (`SimRep`) meets every block's `Pre`
  (`repSteps_sim`'s `hpre`);
- `merklePre_same`: the site's renaming of the flags' block keeps `Pre` (`merkle_readySame`'s `hPre`);
- `merkleJob_steps`: the job with the claims' effect (`merkleEff`, one block's claim from the claims'
  first state) meets `SinkJob.Steps`, which `TransformSpec` takes.
-/

namespace ProverAsm.Contract.Commit.Merkle

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
  ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle
  ProverAsm.Model.Merkle.Builder

@[expose] public section

/-- **The Merkle sink's per-call precondition**, for the block from row `f` handed the rows `xs`: they are
the block's finished rows `blk f`, and memory, with every claim at its first state, represents a
dispatch's start (`Ctx.MPreL`): from some start memory `d0`, the builder's nodes and counters those of
a run of the absorbs' steps with no task mid-block, the bytes outside the builder, `Arena`, `Free` and
the flags' pointer `d0`'s but for the `Once` word and the flags' count, and the flags, once allocated, a
block of `Arena` that marks the blocks begun (`RepL`). -/
def MerklePre (cx : Ctx) (p base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat)
    (Arena Free : BitVec 64 → Prop) (blk : Nat → List K) (f : Nat) (xs : List K) (d : DataMem) : Prop :=
  xs = blk f ∧ ∃ d0, Ctx.MPreL cx (Rep cx p base uptr N cut d0 Arena Free 0) l0 d

/-- **The Merkle sink's effect** on the block from row `f`: the steps of its one-block claim
(`blockClaim (f / 2^b)`) from the claims' first state, the flags placed at `fa`. -/
noncomputable def merkleEff (cx : Ctx) (p base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat)
    (Arena : BitVec 64 → Prop) (fa : DataMem → BitVec 64) (f : Nat) (_ : List K) (d : DataMem) : DataMem :=
  (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena fa) 0 (blockClaim (f / 2 ^ cx.sh.b)))
    (d, l0 (blockClaim (f / 2 ^ cx.sh.b)))).1

/-- The tree's `G0` blocks of `2^b` leaves are its `2^h` leaves. -/
theorem G0_mul (cx : Ctx) : cx.G0 * 2 ^ cx.sh.b = 2 ^ cx.sh.h := by
  show 2 ^ (cx.sh.h - cx.sh.b) * 2 ^ cx.sh.b = 2 ^ cx.sh.h
  rw [← Nat.pow_add, Nat.sub_add_cancel cx.sh.b_le_h]

/-- A `usize` reads as its value. -/
theorem wordOf_of_usizeAt {d : DataMem} {a : BitVec 64} {v : Nat} (h : UsizeAt d a v) :
    wordOf d a 8 = v :=
  (wordAt_of_digits (n := 8) (h.1.trans_eq (by decide)) fun i hi ↦ by
    rw [ProverAsm.Bus.X64.Coarsen.bytes_of_usizeAt h i hi]
    simp only [NativeRustcX64.Sym.byteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1, Nat.pow_mul]).2

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
  {lh : LeafHasher} {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop}
  {d0 : DataMem}

/-! ## The header words the invariant fixes -/

theorem inv_leaves {d : DataMem} (hi : MerkleInv p base units uptr N cut lh tabs Arena Free d) :
    mbLeaves p d = N :=
  wordOf_of_usizeAt hi.2.1.progLeaves

theorem inv_cut {d : DataMem} (hi : MerkleInv p base units uptr N cut lh tabs Arena Free d) :
    mbCutW p d = cut :=
  wordOf_of_usizeAt hi.2.1.progCut

theorem inv_rows {d : DataMem} (hi : MerkleInv p base units uptr N cut lh tabs Arena Free d) :
    mbRows p d = lh.rowBytes :=
  wordOf_of_usizeAt hi.2.1.leaves.1

/-! ## A dispatch's start -/

/-- **A run whose tasks each stand at a first step or are done holds no group**, so it starts a
dispatch (`Ctx.Pre`). -/
theorem pre_pcsOf {st : Builder} {done B0 B : Nat → Bool} {C : Nat → Nat} {φ : Nat → Nat → GS}
    (hR : cx.Run (st, cx.pcsOf done) B0 C B φ) : cx.Pre (st, cx.pcsOf done) := by
  have hq : Quiescent φ := by
    intro s g t h
    cases hφ : φ s g with
    | pend => rw [hφ] at h; exact h.elim
    | arr => rw [hφ] at h; exact h.elim
    | held t' =>
      rw [hφ] at h
      have ht : t' = t := h
      subst ht
      have e : cx.pcsOf done t' = _ := hR.inv.held s g t' hφ
      unfold Ctx.pcsOf at e
      split at e <;> exact AbsorbPc.noConfusion e
    | climbed t' =>
      rw [hφ] at h
      have ht : t' = t := h
      subst ht
      have e : cx.pcsOf done t' = _ := hR.inv.climbed s g t' hφ
      unfold Ctx.pcsOf at e
      split at e <;> exact AbsorbPc.noConfusion e
  exact ⟨B, φ, hR.restart hq⟩

/-- With the tasks at a first step or done, no claim holds a block: the claims' first states fix the
places. -/
theorem loc_l0 (done : Nat → Bool) : Loc 0 l0 (cx.pcsOf done) :=
  ⟨fun _ _ _ h ↦ by simp [l0] at h, fun t _ ↦ by unfold Ctx.pcsOf; split <;> simp [AtStart]⟩

/-- **Memory that represents a dispatch's start with the blocks `done` begun**, with some claims'
states, represents it with every claim at its first state. -/
theorem mpre_of_rep {d : DataMem} {ls : Claim → MLoc} {st : Builder} {done : Nat → Bool}
    (hR : Rep cx p base uptr N cut d0 Arena Free 0 (d, ls) (st, cx.pcsOf done)) :
    Ctx.MPreL cx (Rep cx p base uptr N cut d0 Arena Free 0) l0 d := by
  obtain ⟨h1, h2, h3, h4, -, B0, C, B, φ, hrun⟩ := hR
  unfold Ctx.MPreL
  exact ⟨(st, cx.pcsOf done), ⟨h1, h2, h3, h4, loc_l0 done, B0, C, B, φ, hrun⟩, pre_pcsOf hrun⟩

/-- **A dispatch's start is a memory the sink's lemmas represent** (`SimRep`): the builder a run with
no task mid-block reaches, and its blocks begun. -/
theorem simRep_of_mpre {d : DataMem} (h : Ctx.MPreL cx (Rep cx p base uptr N cut d0 Arena Free 0) l0 d) :
    ∃ st done, SimRep cx p base uptr N cut d0 Arena Free (Out cx p d0) OutFlags (Loc 0) l0 d st done := by
  obtain ⟨⟨st, pcs⟩, hR, B0, φ, hrun⟩ := h
  have hq := hrun.quiescent fun _ ↦ Or.inl rfl
  have hx : pcs = cx.pcsOf B0 := funext fun t ↦ hrun.pcs_eq hq t
  subst hx
  exact ⟨st, B0, l0, hR, fun _ _ ↦ rfl⟩

/-- **Memory the sink's lemmas represent meets every block's `Pre`** that some memory meets (the rows are
the block's either way): `repSteps_sim`'s `hpre`. -/
theorem merklePre_of_simRep {blk : Nat → List K} {g : Nat} {d d' : DataMem} {st : Builder}
    {done : Nat → Bool}
    (h : SimRep cx p base uptr N cut d0 Arena Free (Out cx p d0) OutFlags (Loc 0) l0 d' st done)
    (hp : MerklePre cx p base uptr N cut Arena Free blk g (blk g) d) :
    MerklePre cx p base uptr N cut Arena Free blk g (blk g) d' := by
  obtain ⟨ls, hR, -⟩ := h
  exact ⟨hp.1, d0, mpre_of_rep hR⟩

/-! ## The site's renaming keeps `Pre` -/

/-- The flags' pointer is no node or counter: it is in the header. -/
theorem not_inBuilder_of_ptrWord (hL : Layout p base uptr N cut Arena Free) {q : BitVec 64}
    (hp : PtrWord p q) : ¬ InBuilder base uptr N cut q := by
  intro hq
  have hk : (q - (p + BitVec.ofNat 64 mbFlagsPtr)).toNat < 8 := hp
  rw [eq_add_of_inRange hp, add_ofNat_add] at hq
  exact (hL.hdr _ (by unfold mbBytes; unfold mbFlagsPtr at hk ⊢; omega)).1 hq

/-- **The site's renaming keeps the sink's `Pre`** (`merkle_readySame`'s `hPre`), the builder's nodes
and counters off `Arena` and the flags' pointer (`Layout`) and off `Free`: they and the bytes outside
`Arena` read the same, and the flags' block is in `Arena` in both. -/
theorem merklePre_same (hL : Layout p base uptr N cut Arena Free)
    (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q) {blk : Nat → List K} {f : Nat} {xs : List K}
    {a b : DataMem} (h : MerkleSame p Arena Free a b)
    (hp : MerklePre cx p base uptr N cut Arena Free blk f xs a) :
    MerklePre cx p base uptr N cut Arena Free blk f xs b := by
  obtain ⟨hxs, d0, x, ⟨hm, hout, hptr, hfl, hloc, hrun⟩, hpre⟩ := hp
  have hB : ∀ q, InBuilder base uptr N cut q → a.get? q = b.get? q := fun q hq ↦
    h.outside q (fun ha ↦ hL.arena q ha hq) (hF q hq) (fun hp ↦ not_inBuilder_of_ptrWord hL hp hq)
  refine ⟨hxs, d0, x, ⟨⟨hm.numLeaves_eq, hm.cut_eq, fun j i hin k hk ↦ ?_, fun j u hin k hk ↦ ?_⟩,
    fun q h1 h2 h3 h4 ↦ ?_, fun i hi ↦ ?_, fun ho ↦ ?_, hloc, hrun⟩, hpre⟩
  · rw [← hB _ (.inl ⟨j, i, hin, inRange_add hk⟩)]; exact hm.nodes_eq j i hin k hk
  · rw [← hB _ (.inr ⟨j, u, hin, inRange_add hk⟩)]; exact hm.units_eq j u hin k hk
  · rw [← h.outside q h2 h3 h4]; exact hout q h1 h2 h3 h4
  · rw [← h.ptrMapped i hi]; exact hptr i hi
  · have ho' : OnceDone p a := h.once_iff.mpr ho
    obtain ⟨hnw, har, hby⟩ := hfl ho'
    have hin : FlagsIn p Arena b := (h.flagsIn ho').mp ⟨hnw, har⟩
    refine ⟨hin.1, hin.2, fun i hi ↦ ?_⟩
    rw [← h.len_eq] at hi
    rw [← h.flags ho' i hi]; exact hby i hi

/-! ## The job's steps -/

/-- **In memory the sink's lemmas represent, a block is done exactly when it is one of the tree's `G0`
blocks and begun**: its flag reads the representation's (`MerkleFlagsOk`). -/
theorem merkleDone_iff_begun (hL : Layout p base uptr N cut Arena Free) {d : DataMem}
    {ls : Claim → MLoc} {st : Builder} {done : Nat → Bool}
    (hR : Rep cx p base uptr N cut d0 Arena Free 0 (d, ls) (st, cx.pcsOf done))
    (hlv : mbLeaves p d = 2 ^ cx.sh.h) (g : Nat) :
    MerkleDone p d g ↔ g / 2 ^ cx.sh.b < cx.G0 ∧ done (g / 2 ^ cx.sh.b) = true := by
  have hF := flagsOk (cx := cx) (d0 := d0) (Loc := Loc 0) hL.hdr
  by_cases hlt : g / 2 ^ cx.sh.b < cx.G0
  · rw [merkleDone_iff hF hR hlv (G0_mul cx) hlt]
    exact ⟨fun h ↦ ⟨hlt, h⟩, fun h ↦ h.2⟩
  · refine ⟨fun ⟨ho, hidx, _⟩ ↦ absurd ?_ hlt, fun h ↦ absurd h.1 hlt⟩
    obtain ⟨-, hlen, -⟩ := (hF d ls st done hR).1 ho
    have hlen' : flagsLen p d = cx.G0 := hlen.2
    have e : flagIndex p d g = g / 2 ^ cx.sh.b := by
      unfold flagIndex
      rw [hlv, hlen', ← G0_mul cx, Nat.mul_div_cancel_left _ (show 0 < cx.G0 from Nat.two_pow_pos _)]
    rw [e, hlen'] at hidx
    exact hidx

/-- **The Merkle sink's job meets `SinkJob.Steps`**, its effect the claims' (`merkleEff`, the flags placed
in `Arena` by `fa`) and its `Pre` `MerklePre`, for a builder laid out as the steps need (`Layout`), of
`N = 2^h` leaves, the bytes its invariant reads none of the `Once` word and the flags' count (`F`), the
rows `blk` hands each block hashing to the model's (`hrows`) and `2^b` rows of `rowBytes` bytes each
(`hlen`). A call that the job takes is on a block of the tree's size `2^b` (`Fits` and `hlen`): it
represents the model's absorb of the block (`sinkAbsorbs_sim`), which keeps the invariant
(`repSteps_sim`), the blocks done, the others' fit (the header words the invariant fixes) and their
`Pre` (a dispatch's start with one more block begun). -/
theorem merkleJob_steps {fa : DataMem → BitVec 64} {blk : Nat → List K}
    {rowsOf : List K → List (List UInt8)} (hL : Layout p base uptr N cut Arena Free)
    (hfa : ∀ d, NoWrap (fa d) cx.G0 ∧ ∀ i < cx.G0, Arena (fa d + BitVec.ofNat 64 i))
    (hN : N = 2 ^ cx.sh.h) (hFR : ∀ q, MerkleInst.F p q → ¬ MerkleRead p units N tabs q)
    (hrows : ∀ β, rowsOf (blk (β * 2 ^ cx.sh.b)) = cx.rows β)
    (hlen : ∀ f, 8 * (blk f).length = 2 ^ cx.sh.b * lh.rowBytes) (hrb : 0 < lh.rowBytes) :
    (merkleJob p base units uptr N cut lh tabs Arena Free (merkleEff cx p base uptr N cut Arena fa)
      (MerklePre cx p base uptr N cut Arena Free blk)).Steps := by
  intro k f xs d hdvk hI hP hND hFit
  obtain ⟨hxs, d0, hM⟩ := hP
  subst hxs
  have hFit' : MerkleFits p k f (blk f).length d := hFit
  have hk : k = cx.sh.b := by
    have h1 := hFit'.1
    rw [hlen, inv_rows hI] at h1
    exact (Nat.pow_right_injective (le_refl 2) (Nat.eq_of_mul_eq_mul_right hrb h1)).symm
  subst hk
  obtain ⟨st, done, hSR⟩ := simRep_of_mpre hM
  have hs := simulates (d0 := d0) (first := 0) hL hfa
  have hF := flagsOk (cx := cx) (d0 := d0) (Loc := Loc 0) hL.hdr
  have hlv : ∀ d, MerkleInv p base units uptr N cut lh tabs Arena Free d → mbLeaves p d = 2 ^ cx.sh.h :=
    fun _ h ↦ (inv_leaves h).trans hN
  have hA := sinkAbsorbs_sim hs heldOk l0 hF (G0_mul cx)
    (j := merkleJob p base units uptr N cut lh tabs Arena Free (merkleEff cx p base uptr N cut Arena fa)
      (MerklePre cx p base uptr N cut Arena Free blk))
    (fun _ _ _ ↦ rfl) (fun _ _ ↦ Iff.rfl) (fun _ _ _ _ ↦ Iff.rfl) hlv hrows d st done f hI hND hFit hSR
  obtain ⟨hI', -⟩ := repSteps_sim hs heldOk l0 hF (G0_mul cx) (fun _ _ _ ↦ rfl) (fun _ ↦ Iff.rfl)
    (fun _ _ ↦ Iff.rfl) (fun _ _ _ _ ↦ Iff.rfl) hlv (outOk cx p d0) hFR hrows
    (fun d _ _ _ _ _ _ _ ↦ eff_kept cx p base uptr N cut Arena fa 0 _ d)
    (fun _ _ _ _ _ h hp ↦ merklePre_of_simRep h hp) d st done f hdvk hI ⟨rfl, d0, hM⟩ hND hFit hSR
  obtain ⟨ls', hR', -⟩ := hA
  obtain ⟨ls, hR, -⟩ := hSR
  have hd := merkleDone_iff_begun hL hR (hlv d hI)
  have hd' := merkleDone_iff_begun hL hR' (hlv _ hI')
  refine ⟨hI', fun g hg ↦ ?_, fun g ys hdg hne ↦ ⟨fun hnd hg' ↦ ?_, fun n hfg ↦ ?_, fun hpg ↦ ?_⟩⟩
  · obtain ⟨h1, h2⟩ := (hd g).mp hg
    exact (hd' g).mpr ⟨h1, by simp [h2]⟩
  · obtain ⟨h1, h2⟩ := (hd' g).mp hg'
    simp only [Bool.or_eq_true, beq_iff_eq] at h2
    rcases h2 with h2 | h2
    · exact hnd ((hd g).mpr ⟨h1, h2⟩)
    · exact hne (by rw [← Nat.div_mul_cancel hdg, h2, Nat.div_mul_cancel hdvk])
  · obtain ⟨a1, a2, a3, -, a5⟩ := (hfg : MerkleFits p cx.sh.b g n d)
    refine ⟨?_, a2, ?_, fun ho ↦ ?_, ?_⟩
    · rw [inv_rows hI']; rwa [inv_rows hI] at a1
    · rw [hlv _ hI']; rwa [hlv d hI] at a3
    · obtain ⟨-, hlen', -⟩ := (hF _ _ _ _ hR').1 ho
      rw [show flagsLen p _ = cx.G0 from hlen'.2, hlv _ hI', ← G0_mul cx,
        Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    · rw [inv_cut hI']; rwa [inv_cut hI] at a5
  · exact ⟨hpg.1, d0, mpre_of_rep hR'⟩

end

end

#guard_axioms merklePre_of_simRep
#guard_axioms merklePre_same
#guard_axioms merkleJob_steps

end ProverAsm.Contract.Commit.Merkle
