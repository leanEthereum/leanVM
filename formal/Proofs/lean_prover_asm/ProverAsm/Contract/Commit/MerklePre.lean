module

public import ProverAsm.Contract.Commit.MerkleSinkSim
public import ProverAsm.Runtime.MerkleInst.Simulates
public import ProverAsm.Runtime.MerkleInst.Congr
public import ProverAsm.Bus.X64.Kit

/-!
# The Merkle sink's per-call precondition

`SinkJob.Pre` for the Merkle builder (`MerklePre`, the user-approved decision 1): a call on the block
from row `f`, handed the rows `xs`, needs `xs` to be the block's finished rows (`blk f`) and memory that
represents (`MerkleInst.Rep`, from some start memory `d0`) a run of the absorbs' steps in which the
block is at its first step and every task outside the block's window (`wt` blocks) is at its first step or
done. The claims' states are the canonical ones the places fix (`canonLs`: task `t` held by the one-block
claim of `t` when it is neither at its first step nor done). Inside the window, other claims may be
mid-block: the pool's other claims keep a claim's readiness, step by step (`ReadySteps`). The start memory
is existential: the fragment writes between two windows.

- `rep_canon`: every representation with some claims' states is one with the canonical states;
- `atStart_det`: memory fixes which tasks are at their first step, whatever the representation;
- `merkleDone_iff_at`: a block is done exactly when its task is past its first step;
- `eff_rep`: the effect of the call on a block at its first step represents the model's absorb of it;
- `merklePre_same`: the site's renaming keeps `Pre`;
- `merkleJob_steps`: the job with the claims' effect (`merkleEff`) meets `SinkJob.Steps`;
- `mpre_of_quiet`: a quiet representation is a dispatch's start (`Ctx.MPreL`); `MerkleAdmissible.quiet_of_window`: a window's readiness is one.
-/

namespace ProverAsm.Contract.Commit.Merkle

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
  ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle
  ProverAsm.Model.Merkle.Builder

@[expose] public section

open Classical in
/-- **The claims' states the places fix**: task `t` held by its one-block claim when it is neither at its
first step nor done, no other. -/
noncomputable def canonLs (pcs : Nat → AbsorbPc) : Claim → MLoc := fun c t ↦
  if c = blockClaim t ∧ ¬ AtStart (pcs t) ∧ pcs t ≠ .done then some (pcs t) else none

/-- **The Merkle sink's per-call precondition**, for the block from row `f` handed the rows `xs`, in
windows of `wt` blocks: they are the block's finished rows `blk f`, and memory represents, from some
start memory `d0`, a run with the block at its first step and every task outside the block's window at
its first step or done, the claims' states the canonical ones. -/
def MerklePre (cx : Ctx) (p base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat)
    (Arena Free : BitVec 64 → Prop) (wt : Nat) (blk : Nat → List K) (f : Nat) (xs : List K)
    (d : DataMem) : Prop :=
  xs = blk f ∧ ∃ d0 x, Rep cx p base uptr N cut d0 Arena Free 0 (d, canonLs x.2) x ∧
    AtStart (x.2 (f / 2 ^ cx.sh.b)) ∧
    ∀ t, t / wt ≠ f / 2 ^ cx.sh.b / wt → AtStart (x.2 t) ∨ x.2 t = .done

/-- **The Merkle sink's effect** on the block from row `f`: the steps of its one-block claim
(`blockClaim (f / 2^b)`) from the claims' first state, the flags placed at `a`. -/
noncomputable def merkleEff (cx : Ctx) (p base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat)
    (Arena : BitVec 64 → Prop) (a : BitVec 64) (f : Nat) (_ : List K) (d : DataMem) : DataMem :=
  (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) 0 (blockClaim (f / 2 ^ cx.sh.b)))
    (d, l0 (blockClaim (f / 2 ^ cx.sh.b)))).1

/-- The tree's `G0` blocks of `2^b` leaves are its `2^h` leaves. -/
theorem G0_mul (cx : Ctx) : cx.G0 * 2 ^ cx.sh.b = 2 ^ cx.sh.h := by
  show 2 ^ (cx.sh.h - cx.sh.b) * 2 ^ cx.sh.b = 2 ^ cx.sh.h
  rw [← Nat.pow_add, Nat.sub_add_cancel cx.sh.b_le_h]

/-- A `usize` reads as its value. -/
theorem wordOf_of_usizeAt {d : DataMem} {a : BitVec 64} {v : Nat} (h : UsizeAt d a v) :
    wordOf d a 8 = v :=
  (wordAt_of_digits (n := 8) (h.1.trans_eq (by decide)) fun i hi ↦ by
    rw [ProverAsm.Bus.X64.bytes_of_usizeAt h i hi]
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

/-! ## Representations -/

/-- Every task is at its first step or done: no claim holds one. -/
def Quiet (pcs : Nat → AbsorbPc) : Prop := ∀ t, AtStart (pcs t) ∨ pcs t = .done

/-- With every task at its first step or done, the claims' first states fix the places. -/
theorem loc_l0 {first : Nat} {pcs : Nat → AbsorbPc} (hq : Quiet pcs) : Loc first l0 pcs :=
  ⟨fun _ _ _ h ↦ by simp [l0] at h, fun t _ ↦ hq t⟩

/-- **Every representation is one with the canonical claims' states.** -/
theorem rep_canon {first : Nat} {d : DataMem} {ls : Claim → MLoc} {x : MerkleConf}
    (hR : Rep cx p base uptr N cut d0 Arena Free first (d, ls) x) :
    Rep cx p base uptr N cut d0 Arena Free 0 (d, canonLs x.2) x := by
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := hR
  refine ⟨h1, h2, h3, h4, ⟨fun c t pc h ↦ ?_, fun t hall ↦ ?_⟩, h6⟩
  · simp only [canonLs] at h
    split at h
    · rename_i hc
      obtain ⟨rfl, h0, -⟩ := hc
      cases h
      exact ⟨by rw [claimBlocks_blockClaim]; exact List.mem_singleton_self _, rfl, h0⟩
    · cases h
  · have := hall (blockClaim t)
    simp only [canonLs] at this
    split at this
    · cases this
    · rename_i hc
      by_cases h0 : AtStart (x.2 t)
      · exact .inl h0
      · exact .inr (Classical.byContradiction fun hd ↦ hc ⟨rfl, h0, hd⟩)

/-- The canonical claims' states hold nothing of a task at its first step or done. -/
theorem canonLs_none {pcs : Nat → AbsorbPc} {t : Nat} (h : AtStart (pcs t) ∨ pcs t = .done) (c : Claim) :
    canonLs pcs c t = none := by
  unfold canonLs
  rw [ite_eq_right]
  rintro ⟨-, h0, hd⟩
  exact h.elim h0 hd

/-- A task past the tree's blocks is done, so a task at its first step is one of the tree's. -/
theorem lt_of_atStart {first : Nat} {d : DataMem} {ls : Claim → MLoc} {x : MerkleConf}
    (hR : Rep cx p base uptr N cut d0 Arena Free first (d, ls) x) {t : Nat} (h : AtStart (x.2 t)) :
    t < cx.G0 := by
  obtain ⟨-, -, -, -, -, B0, C, B, φ, hrun⟩ := hR
  refine Nat.lt_of_not_le fun hle ↦ ?_
  rw [hrun.outside t hle] at h
  obtain ⟨_, _, h⟩ := h
  cases h

/-- **Memory fixes which tasks are at their first step**: two representations of one memory, from any
start memories, agree on it. The `Once` word reads whether a block is begun, and once it is, flag `t`
whether task `t` is past its first step. -/
theorem atStart_det (hL : Layout p base uptr N cut Arena Free) {first first' : Nat} {d0' d : DataMem}
    {ls ls' : Claim → MLoc} {x x' : MerkleConf}
    (hR : Rep cx p base uptr N cut d0 Arena Free first (d, ls) x)
    (hR' : Rep cx p base uptr N cut d0' Arena Free first' (d, ls') x') {t : Nat} (ht : t < cx.G0) :
    AtStart (x.2 t) ↔ AtStart (x'.2 t) := by
  have hiff := onceDone_iff hL.hdr hR
  have hiff' := onceDone_iff hL.hdr hR'
  by_cases ho : OnceDone p d
  · have hlen : flagsLen p d = cx.G0 := (len_word hL.hdr hR (hiff.mp ho)).2
    have e := (hR.2.2.2.1 ho).2.2 t (by rw [hlen]; exact ht)
    have e' := (hR'.2.2.2.1 ho).2.2 t (by rw [hlen]; exact ht)
    rw [e] at e'
    simp only [OutFlags, Option.some.injEq] at e'
    by_cases h1 : AtStart (x.2 t) <;> by_cases h2 : AtStart (x'.2 t) <;> simp_all
  · have hb : ¬ Begun cx x.2 := fun h ↦ ho (hiff.mpr h)
    have hb' : ¬ Begun cx x'.2 := fun h ↦ ho (hiff'.mpr h)
    exact ⟨fun _ ↦ Classical.byContradiction fun h ↦ hb' ⟨t, ht, h⟩,
      fun _ ↦ Classical.byContradiction fun h ↦ hb ⟨t, ht, h⟩⟩

/-- **A block is done exactly when its task is past its first step**, in memory that represents a run
of a tree of `2^h` leaves. -/
theorem merkleDone_iff_at (hL : Layout p base uptr N cut Arena Free) {first : Nat} {d : DataMem}
    {ls : Claim → MLoc} {x : MerkleConf} (hR : Rep cx p base uptr N cut d0 Arena Free first (d, ls) x)
    (hlv : mbLeaves p d = 2 ^ cx.sh.h) (g : Nat) :
    MerkleDone p d g ↔ g / 2 ^ cx.sh.b < cx.G0 ∧ ¬ AtStart (x.2 (g / 2 ^ cx.sh.b)) := by
  have hiff := onceDone_iff hL.hdr hR
  have hidx : ∀ (ho : OnceDone p d), flagIndex p d g = g / 2 ^ cx.sh.b ∧ flagsLen p d = cx.G0 := fun ho ↦ by
    have hlen : flagsLen p d = cx.G0 := (len_word hL.hdr hR (hiff.mp ho)).2
    refine ⟨?_, hlen⟩
    unfold flagIndex
    rw [hlv, hlen, ← G0_mul cx, Nat.mul_div_cancel_left _ (show 0 < cx.G0 from Nat.two_pow_pos _)]
  unfold MerkleDone
  constructor
  · rintro ⟨ho, hlt, hb⟩
    obtain ⟨e1, e2⟩ := hidx ho
    rw [e1, e2] at hlt
    rw [e1] at hb
    refine ⟨hlt, fun hs ↦ hb ?_⟩
    rw [(hR.2.2.2.1 ho).2.2 _ (by rw [e2]; exact hlt)]
    simp [OutFlags, hs]
  · rintro ⟨hlt, hs⟩
    have ho : OnceDone p d := hiff.mpr ⟨_, hlt, hs⟩
    obtain ⟨e1, e2⟩ := hidx ho
    refine ⟨ho, by rw [e1, e2]; exact hlt, ?_⟩
    rw [e1, (hR.2.2.2.1 ho).2.2 _ (by rw [e2]; exact hlt)]
    simp [OutFlags, hs]

/-- **A run with every task at its first step or done holds no group**, so it starts a dispatch
(`Ctx.Pre`). -/
theorem pre_of_quiet {x : MerkleConf} {B0 : Nat → Bool} {C : Nat → Nat} {B : Nat → Bool} {φ : Nat → Nat → GS}
    (hR : cx.Run x B0 C B φ) (hq : Quiet x.2) : cx.Pre x := by
  have hQ : Quiescent φ := by
    intro s g t h
    have hnd := hR.holder_not_done h
    rcases hq t with ⟨f, r, e⟩ | e
    · cases hφ : φ s g with
      | pend => rw [hφ] at h; exact h
      | arr => rw [hφ] at h; exact h
      | held t' =>
        rw [hφ] at h
        have ht : t' = t := h
        subst ht
        rw [hR.inv.held s g t' hφ] at e; cases e
      | climbed t' =>
        rw [hφ] at h
        have ht : t' = t := h
        subst ht
        rw [hR.inv.climbed s g t' hφ] at e; cases e
    · exact hnd e
  exact ⟨B, φ, hR.restart hQ fun t hl hB ↦ (hq t).elim (fresh_of_run hR hl) fun e ↦
    absurd (e.symm.trans (hR.fresh t hl hB)).symm (Ctx.freshPc_ne_done _ _)⟩

/-- **A quiet representation is a dispatch's start** (`Ctx.MPreL`), for any `first`. -/
theorem mpre_of_quiet {first first' : Nat} {d : DataMem} {ls : Claim → MLoc} {x : MerkleConf}
    (hR : Rep cx p base uptr N cut d0 Arena Free first (d, ls) x) (hq : Quiet x.2) :
    Ctx.MPreL cx (Rep cx p base uptr N cut d0 Arena Free first') l0 d := by
  obtain ⟨h1, h2, h3, h4, -, B0, C, B, φ, hrun⟩ := hR
  exact ⟨x, ⟨h1, h2, h3, h4, loc_l0 hq, B0, C, B, φ, hrun⟩, pre_of_quiet hrun hq⟩

/-! ## A call on a block at its first step -/

/-- A block's one-block claim holds nothing when the block's task is at its first step. -/
theorem canonLs_blockClaim {pcs : Nat → AbsorbPc} {β : Nat} (hβ : AtStart (pcs β)) :
    canonLs pcs (blockClaim β) = l0 (blockClaim β) := funext fun t ↦ by
  unfold canonLs l0
  rw [ite_eq_right]
  rintro ⟨e, h0, -⟩
  have : t = β := by
    have := congrArg Claim.start e
    simp [blockClaim] at this
    exact this.symm
  subst this
  exact h0 hβ

/-- **The call's effect on a block at its first step represents the model's absorb of it**: from a
canonical representation of `d` with task `β` at its first step, the one-block claim's steps represent the
builder with block `β` absorbed and task `β` done, the claims' states canonical again. -/
theorem eff_rep (hL : Layout p base uptr N cut Arena Free) {a : BitVec 64}
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) {d : DataMem} {x : MerkleConf}
    (hR : Rep cx p base uptr N cut d0 Arena Free 0 (d, canonLs x.2) x) {β : Nat} (hβ : AtStart (x.2 β)) :
    Rep cx p base uptr N cut d0 Arena Free 0
      ((runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) 0 (blockClaim β))
        (d, l0 (blockClaim β))).1, canonLs (fun t ↦ if t ∈ [β] then .done else x.2 t))
      (absorbAll cx.π cx.sh.b cx.rows [β] x.1, fun t ↦ if t ∈ [β] then .done else x.2 t) := by
  have hlt := lt_of_atStart hR hβ
  have hs := simulates (d0 := d0) (first := 0) hL (fa := fun _ ↦ a) fun _ ↦ hfa
  have hl0 := canonLs_blockClaim hβ
  have hfree : ∀ c', c' ≠ blockClaim β → ∀ t ∈ Ctx.claimBlocks 0 (blockClaim β), ¬ held (canonLs x.2 c') t := by
    intro c' hc' t ht hh
    rw [claimBlocks_blockClaim, List.mem_singleton] at ht
    subst ht
    simp [held, canonLs_none (.inl hβ)] at hh
  have hfresh : ∀ β' ∈ Ctx.claimBlocks 0 (blockClaim β),
      x.2 β' = .start (β' * 2 ^ cx.sh.b) (cx.rows β') := fun β' h ↦ by
    rw [claimBlocks_blockClaim, List.mem_singleton] at h
    subst h
    obtain ⟨-, -, -, -, -, B0, C, B, φ, hrun⟩ := hR
    exact fresh_of_run hrun hlt hβ
  have h := merkle_absorb hs heldOk l0 (blockClaim β) hR hl0 hfree hfresh
  rw [claimBlocks_blockClaim] at h
  exact rep_canon h

/-! ## The site's renaming keeps `Pre` -/

/-- The flags' pointer is no node or counter: it is in the header. -/
theorem not_inBuilder_of_ptrWord (hL : Layout p base uptr N cut Arena Free) {q : BitVec 64}
    (hp : PtrWord p q) : ¬ InBuilder base uptr N cut q := by
  intro hq
  have hk : (q - (p + BitVec.ofNat 64 mbFlagsPtr)).toNat < 8 := hp
  rw [eq_add_of_inRange hp, add_ofNat_add] at hq
  exact (hL.hdr _ (by unfold mbBytes; unfold mbFlagsPtr at hk ⊢; omega)).1 hq

/-- **Memory that agrees with `d` but in `Arena`, `Free` and the flags' pointer, the header's bytes
equal and mapped where they were, the flags' block of `Arena` byte for byte, represents what `d`
represents.** -/
theorem rep_of_same (hL : Layout p base uptr N cut Arena Free)
    (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q) {first : Nat} {ls : Claim → MLoc} {x : MerkleConf}
    {a b : DataMem} (h : MerkleSame p Arena Free a b)
    (hR : Rep cx p base uptr N cut d0 Arena Free first (a, ls) x) :
    Rep cx p base uptr N cut d0 Arena Free first (b, ls) x := by
  obtain ⟨hm, hout, hptr, hfl, hloc, hrun⟩ := hR
  have hB : ∀ q, InBuilder base uptr N cut q → a.get? q = b.get? q := fun q hq ↦
    h.outside q (fun ha ↦ hL.arena q ha hq) (hF q hq) (fun hp ↦ not_inBuilder_of_ptrWord hL hp hq)
  refine ⟨⟨hm.numLeaves_eq, hm.cut_eq, fun j i hin k hk ↦ ?_, fun j u hin k hk ↦ ?_⟩,
    fun q h1 h2 h3 h4 ↦ ?_, fun i hi ↦ ?_, fun ho ↦ ?_, hloc, hrun⟩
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

/-- **The site's renaming keeps the sink's `Pre`** (`merkle_readySame`'s `hPre`). -/
theorem merklePre_same (hL : Layout p base uptr N cut Arena Free)
    (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q) {wt : Nat} {blk : Nat → List K} {f : Nat}
    {xs : List K} {a b : DataMem} (h : MerkleSame p Arena Free a b)
    (hp : MerklePre cx p base uptr N cut Arena Free wt blk f xs a) :
    MerklePre cx p base uptr N cut Arena Free wt blk f xs b := by
  obtain ⟨hxs, d0, x, hR, h1, h2⟩ := hp
  exact ⟨hxs, d0, x, rep_of_same hL hF h hR, h1, h2⟩

/-- **The call on a block at its first step keeps every byte the invariant reads**, the bytes it reads none of
the `Once` word and the flags' count (`hFR`). -/
theorem eff_reads (hL : Layout p base uptr N cut Arena Free) {a : BitVec 64}
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i))
    (hFR : ∀ q, MerkleInst.F p q → ¬ MerkleRead p units N tabs q) {d : DataMem} {x : MerkleConf}
    (hR : Rep cx p base uptr N cut d0 Arena Free 0 (d, canonLs x.2) x) {β : Nat} (hβ : AtStart (x.2 β))
    (hI : MerkleInv p base units uptr N cut lh tabs Arena Free d) {q : BitVec 64}
    (hq : MerkleRead p units N tabs q) :
    (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) 0 (blockClaim β))
      (d, l0 (blockClaim β))).1.get? q = d.get? q := by
  have hs := simulates (d0 := d0) (first := 0) hL (fa := fun _ ↦ a) fun _ ↦ hfa
  have hfree : ∀ c', c' ≠ blockClaim β → ∀ t ∈ Ctx.claimBlocks 0 (blockClaim β), ¬ held (canonLs x.2 c') t := by
    intro c' _ t ht hh
    rw [claimBlocks_blockClaim, List.mem_singleton] at ht
    subst ht
    simp [held, canonLs_none (.inl hβ)] at hh
  obtain ⟨h1, h2, h3, -⟩ := hI.1 q (merkleRead_own hq)
  exact merkle_frame hs heldOk l0 _ (outOk cx p d0) hR (canonLs_blockClaim hβ) hfree q
    (merkleRead_not_inBuilder hI hq) h1 h2 h3 fun hf ↦ hFR q hf hq

/-- **The call on a block at its first step keeps the invariant** (`eff_reads`). -/
theorem eff_inv (hL : Layout p base uptr N cut Arena Free) {a : BitVec 64}
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i))
    (hFR : ∀ q, MerkleInst.F p q → ¬ MerkleRead p units N tabs q) {d : DataMem} {x : MerkleConf}
    (hR : Rep cx p base uptr N cut d0 Arena Free 0 (d, canonLs x.2) x) {β : Nat} (hβ : AtStart (x.2 β))
    (hI : MerkleInv p base units uptr N cut lh tabs Arena Free d) :
    MerkleInv p base units uptr N cut lh tabs Arena Free
      (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) 0 (blockClaim β))
        (d, l0 (blockClaim β))).1 :=
  merkle_invFrame (W := fun _ q ↦ ¬ MerkleRead p units N tabs q) base units uptr N cut lh tabs
    (fun _ _ h ↦ h) d _ hI (eff_kept cx p base uptr N cut Arena (fun _ ↦ a) 0 _ d) fun _ hq ↦
      eff_reads hL hfa hFR hR hβ hI (Classical.byContradiction fun h ↦ hq ⟨blockClaim 0, h⟩)

/-! ## The job's steps -/

/-- **The Merkle sink's job meets `SinkJob.Steps`**, its effect the claims' (`merkleEff`, the flags placed
at `a` in `Arena`) and its `Pre` `MerklePre`, for a builder laid out as the steps need (`Layout`), of
`N = 2^h` leaves, the bytes its invariant reads none of the `Once` word and the flags' count (`F`), and
`2^b` rows of `rowBytes` bytes a block (`hlen`). A call the job takes is on a block of the tree's size
`2^b` (`Fits` and `hlen`), at its first step (`Pre`): it represents the model's absorb of the block
(`eff_rep`), which keeps the invariant (the bytes it reads), the blocks done, the other blocks' fit (the
header words the invariant fixes) and their `Pre` (each from its own representation, the call's block in
its window or outside it at its first step). -/
theorem merkleJob_steps {a : BitVec 64} {wt : Nat} {blk : Nat → List K}
    (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i))
    (hN : N = 2 ^ cx.sh.h) (hFR : ∀ q, MerkleInst.F p q → ¬ MerkleRead p units N tabs q)
    (hlen : ∀ f, 8 * (blk f).length = 2 ^ cx.sh.b * lh.rowBytes) (hrb : 0 < lh.rowBytes) :
    (merkleJob p base units uptr N cut lh tabs Arena Free (merkleEff cx p base uptr N cut Arena a)
      (MerklePre cx p base uptr N cut Arena Free wt blk)).Steps := by
  intro k f xs d hdvk hI hP hND hFit
  dsimp only [merkleJob] at hI hP hND hFit ⊢
  obtain ⟨hxs, d0, x, hR, hβ, hout⟩ := hP
  subst hxs
  have hFit' : MerkleFits p k f (blk f).length d := hFit
  have hk : k = cx.sh.b := by
    have h1 := hFit'.1
    rw [hlen, inv_rows hI] at h1
    exact (Nat.pow_right_injective (le_refl 2) (Nat.eq_of_mul_eq_mul_right hrb h1)).symm
  subst hk
  have hlv : ∀ d, MerkleInv p base units uptr N cut lh tabs Arena Free d → mbLeaves p d = 2 ^ cx.sh.h :=
    fun _ h ↦ (inv_leaves h).trans hN
  -- the call represents the model's absorb of block `β` and keeps the invariant
  have hR' := eff_rep hL hfa hR hβ
  have hI' : MerkleInv p base units uptr N cut lh tabs Arena Free (merkleEff cx p base uptr N cut Arena a f (blk f) d) :=
    eff_inv hL hfa hFR hR hβ hI
  have hdone := merkleDone_iff_at hL hR (hlv d hI)
  have hdone' := merkleDone_iff_at hL hR' (hlv _ hI')
  have hβ' : f / 2 ^ cx.sh.b * 2 ^ cx.sh.b = f := Nat.div_mul_cancel hdvk
  refine ⟨hI', fun g hg ↦ ?_, fun g ys hdg hne ↦ ⟨fun hnd hg' ↦ ?_, fun n hfg ↦ ?_, fun hpg ↦ ?_⟩⟩
  · obtain ⟨h1, h2⟩ := (hdone g).mp hg
    refine (hdone' g).mpr ⟨h1, fun h ↦ ?_⟩
    simp only [List.mem_singleton] at h
    split at h
    · obtain ⟨_, _, h⟩ := h; cases h
    · exact h2 h
  · obtain ⟨h1, h2⟩ := (hdone' g).mp hg'
    have hγ : g / 2 ^ cx.sh.b ≠ f / 2 ^ cx.sh.b := fun e ↦
      hne (by rw [← Nat.div_mul_cancel hdg, e, hβ'])
    simp only [List.mem_singleton, hγ, ↓reduceIte] at h2
    exact hnd ((hdone g).mpr ⟨h1, h2⟩)
  · -- the fit: the header words the invariant fixes, and the flags' count once allocated
    obtain ⟨a1, a2, a3, -, a5⟩ := (hfg : MerkleFits p cx.sh.b g n d)
    refine ⟨?_, a2, ?_, fun ho ↦ ?_, ?_⟩
    · rw [inv_rows hI']; rwa [inv_rows hI] at a1
    · rw [hlv _ hI']; rwa [hlv d hI] at a3
    · have hlen' : flagsLen p (merkleEff cx p base uptr N cut Arena a f (blk f) d) = cx.G0 :=
        (len_word hL.hdr hR' ((onceDone_iff hL.hdr hR').mp ho)).2
      rw [hlen', hlv _ hI', ← G0_mul cx, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    · rw [inv_cut hI']; rwa [inv_cut hI] at a5
  · -- `Pre` of another block: from its own representation, the call's task at its first step there too
    obtain ⟨hys, d1, y, hRy, hγ, houty⟩ := hpg
    have hβy : AtStart (y.2 (f / 2 ^ cx.sh.b)) :=
      (atStart_det hL hR hRy (lt_of_atStart hR hβ)).mp hβ
    have hRy' := eff_rep hL hfa hRy hβy
    have hγne : g / 2 ^ cx.sh.b ≠ f / 2 ^ cx.sh.b := fun e ↦
      hne (by rw [← Nat.div_mul_cancel hdg, e, hβ'])
    refine ⟨hys, d1, _, hRy', ?_, fun t ht ↦ ?_⟩
    · simp only [List.mem_singleton, hγne, ↓reduceIte]; exact hγ
    · simp only [List.mem_singleton]
      split
      · exact .inr rfl
      · exact houty t ht

end

end

#guard_axioms rep_canon
#guard_axioms atStart_det
#guard_axioms merkleDone_iff_at
#guard_axioms merklePre_same
#guard_axioms eff_reads
#guard_axioms eff_inv
#guard_axioms merkleJob_steps

end ProverAsm.Contract.Commit.Merkle
