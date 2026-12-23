module

public import ProverAsm.Contract.Commit.MerkleSink
public import ProverAsm.Runtime.MerkleSiteRepL
public import Elf.X64.Sym.Run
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
  {cstep : Claim → Nat → DataMem × L → DataMem × L} {held : L → Nat → Prop}

/-- **Memory represents `st` and `done` for the simulation**: with some claims' states it represents the
dispatch's start with the blocks `done` begun, every claim whose blocks are not done at its first state. -/
def SimRep (cx : Ctx) (p base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat) (d0 : DataMem)
    (Arena Free : BitVec 64 → Prop) (Out : (Nat → AbsorbPc) → BitVec 64 → Option UInt8)
    (OutFlags : (Nat → AbsorbPc) → Nat → Option UInt8) (Loc : (Claim → L) → (Nat → AbsorbPc) → Prop)
    (l0 : Claim → L) (d : DataMem) (st : Builder) (done : Nat → Bool) : Prop :=
  ∃ ls, RepL cx p base uptr N cut d0 Arena Free Out OutFlags Loc (d, ls) (st, cx.pcsOf done) ∧
    ∀ c, (∀ β ∈ Ctx.claimBlocks 0 c, done β = false) → ls c = l0 c

/-- **A block is done exactly when its flag is set**: with the flags of `n` blocks of `2^b` leaves out of
`2^h`, block `first / 2^b` (`first / 2^b < n`) is `MerkleDone` exactly when it is done. -/
theorem merkleDone_iff {n : Nat} (hF : MerkleFlagsOk cx p base uptr N cut d0 Arena Free Out OutFlags Loc n)
    {d : DataMem} {ls : Claim → L} {st : Builder} {done : Nat → Bool}
    (hR : RepL cx p base uptr N cut d0 Arena Free Out OutFlags Loc (d, ls) (st, cx.pcsOf done))
    (hL : mbLeaves p d = 2 ^ cx.sh.h) (hn : n * 2 ^ cx.sh.b = 2 ^ cx.sh.h) {first : Nat}
    (hβ : first / 2 ^ cx.sh.b < n) : MerkleDone p d first ↔ done (first / 2 ^ cx.sh.b) = true := by
  obtain ⟨hon, hoff⟩ := hF d ls st done hR
  by_cases ho : OnceDone p d
  · obtain ⟨-, hlen, hbytes⟩ := hon ho
    have hlen' : flagsLen p d = n := hlen.2
    have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hβ
    have hidx : flagIndex p d first = first / 2 ^ cx.sh.b := by
      unfold flagIndex
      rw [hL, hlen', ← hn, Nat.mul_div_cancel_left _ hn0]
    unfold MerkleDone
    rw [hidx, hlen', hbytes _ hβ]
    cases done (first / 2 ^ cx.sh.b) <;> simp [ho, hβ]
  · rw [(hoff ho).2 _ hβ]
    exact ⟨fun h ↦ absurd h.1 ho, fun h ↦ nomatch h⟩

/-- **A block the flags do not mark is not done.** -/
theorem not_done_of_flags {n : Nat} (hF : MerkleFlagsOk cx p base uptr N cut d0 Arena Free Out OutFlags Loc n)
    {d : DataMem} {ls : Claim → L} {st : Builder} {done : Nat → Bool}
    (hR : RepL cx p base uptr N cut d0 Arena Free Out OutFlags Loc (d, ls) (st, cx.pcsOf done))
    (hL : mbLeaves p d = 2 ^ cx.sh.h) (hn : n * 2 ^ cx.sh.b = 2 ^ cx.sh.h) {first : Nat}
    (hβ : first / 2 ^ cx.sh.b < n) (hnd : ¬ MerkleDone p d first) : done (first / 2 ^ cx.sh.b) = false :=
  Bool.eq_false_iff.mpr fun h ↦ hnd ((merkleDone_iff hF hR hL hn hβ).mpr h)

/-- **The Merkle sink absorbs, from the site's simulation**: a job whose block effect is its block's
claim's steps (`heff`), whose done blocks and fitting blocks are the site's (`MerkleDone`, `MerkleFits`),
on a tree of `2^h` leaves (`hL`) with `n` flags (`MerkleFlagsOk`, `hn`) and the block rows the transform
hands it hashing to the site's rows (`hrows`), absorbs for `SimRep`. -/
theorem sinkAbsorbs_sim
    (hs : cx.SimulatesL (RepL cx p base uptr N cut d0 Arena Free Out OutFlags Loc) held cstep 0)
    (hheld : MerkleHeldOk 0 held Loc) (l0 : Claim → L)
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
  have h := merkle_absorb_done hs hheld l0 (blockClaim β) hR hl0 fun β' hβ' => by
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

/-! ## The site's representation under its `Same` and its `Inv` -/

/-- **The renaming keeps the represented builder**: memory that represents `st` (`RepMem`) and meets the
sink's invariant represents it after the site's `Same`, whose renaming leaves the nodes and counters
(`MerkleOwn`, off `Arena`, `Free` and the flags' pointer) alone. -/
theorem RepMem.same {base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
    {tabs : List (BitVec 64 × List UInt8)} {d0 a b : DataMem} {st : Builder}
    (h : MerkleSame p Arena Free a b) (hi : MerkleInv p base units uptr N cut lh tabs Arena Free a)
    (hr : RepMem base uptr N cut d0 a st) : RepMem base uptr N cut d0 b st where
  numLeaves_eq := hr.numLeaves_eq
  cut_eq := hr.cut_eq
  nodes_eq j i hin k hk := by
    rw [← h.own hi (.inr (.inr (.inr (.inl (.inl ⟨j, i, hin, inRange_add hk⟩)))))]
    exact hr.nodes_eq j i hin k hk
  units_eq j u hin k hk := by
    rw [← h.own hi (.inr (.inr (.inr (.inl (.inr ⟨j, u, hin, inRange_add hk⟩)))))]
    exact hr.units_eq j u hin k hk

/-! ## The other blocks after a call -/

/-- **A call keeps memory mapped** on the memories `Rep` represents: the site's instantiation's obligation
(next to `ClosureMatchesSteps`), which `RepL` does not give. -/
def EffKept (j : SinkJob) (Rep : DataMem → Builder → (Nat → Bool) → Prop) (b : Nat) (blk : Nat → List K) :
    Prop :=
  ∀ d st done first, j.Inv d → ¬ j.Done d first → j.Fits b first (blk first).length d → Rep d st done →
    Kept d (j.eff first (blk first) d)

/-- A byte of the `n` bytes from `o` into a region of `m` bytes from `a` that does not wrap is in it. -/
theorem inRange_sub {a q : BitVec 64} {o n m : Nat} (hnw : NoWrap a m) (hm : o + n ≤ m)
    (h : InRange (a + BitVec.ofNat 64 o) n q) : InRange a m q := by
  unfold NoWrap at hnw
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  have ho : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := Sym.toNat_add_ofNat a o (by omega)
  rw [Sym.inRange_iff (by rw [ho]; omega), ho] at h
  rw [Sym.inRange_iff hnw]
  omega

/-- No byte is in two apart regions that do not wrap. -/
theorem not_inRange_both {a b q : BitVec 64} {n k : Nat} (hap : Apart a n b k) (ha : NoWrap a n)
    (hb : NoWrap b k) (h1 : InRange a n q) (h2 : InRange b k q) : False := by
  rw [Sym.inRange_iff ha] at h1
  rw [Sym.inRange_iff hb] at h2
  unfold Apart at hap
  omega

/-- **A node's or counter's byte is in the nodes' buffer or its level's counters.** -/
theorem inBuilder_regions {base q : BitVec 64} {uptr : Nat → BitVec 64} {N cut K : Nat} (hN : N = 2 ^ K)
    (hb : NoWrap base (32 * nodesLen N cut)) (hu : ∀ j ≤ Nat.log2 N, NoWrap (uptr j) (8 * unitsOf N j))
    (h : InBuilder base uptr N cut q) :
    InRange base (32 * nodesLen N cut) q ∨ ∃ j ≤ Nat.log2 N, InRange (uptr j) (8 * unitsOf N j) q := by
  rcases h with ⟨j, i, ⟨hcj, hjl, hi⟩, hr⟩ | ⟨j, u, ⟨hjl, hu'⟩, hr⟩
  · refine .inl (inRange_sub hb ?_ (by rw [nodeAddr] at hr; exact hr))
    rw [hN, Nat.log2_two_pow] at hjl
    have hcK : cut ≤ K := Nat.le_trans hcj hjl
    have e1 : (2 * N) >>> j = 2 * 2 ^ (K - j) := by
      rw [Nat.shiftRight_eq_div_pow, hN, ← Nat.pow_succ', Nat.pow_div (by omega) (by decide)]
      rw [show K + 1 - j = K - j + 1 by omega, Nat.pow_succ]; omega
    have e2 : (2 * N) >>> cut = 2 * 2 ^ (K - cut) := by
      rw [Nat.shiftRight_eq_div_pow, hN, ← Nat.pow_succ', Nat.pow_div (by omega) (by decide)]
      rw [show K + 1 - cut = K - cut + 1 by omega, Nat.pow_succ]; omega
    have e3 : N >>> j = 2 ^ (K - j) := by
      rw [Nat.shiftRight_eq_div_pow, hN, Nat.pow_div hjl (by decide)]
    have hle : 2 ^ (K - j) ≤ 2 ^ (K - cut) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpos : 0 < 2 ^ (K - j) := Nat.two_pow_pos _
    rw [e3] at hi
    unfold nodesLen
    rw [e1, e2]
    omega
  · refine .inr ⟨j, hjl, inRange_sub (hu j hjl) ?_ (by rw [unitAddr] at hr; exact hr)⟩
    unfold unitsOf
    omega

/-- **The bytes the sink's invariant reads are no node's or counter's.** -/
theorem merkleRead_not_inBuilder {base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
    {lh : LeafHasher} {tabs : List (BitVec 64 × List UInt8)} {d : DataMem} {q : BitVec 64}
    (hi : MerkleInv p base units uptr N cut lh tabs Arena Free d) (hq : MerkleRead p units N tabs q) :
    ¬ InBuilder base uptr N cut q := by
  intro hb
  obtain ⟨-, hat, -, -, hnw, hap⟩ := hi
  obtain ⟨K, hK, -⟩ := hat.pow
  unfold merkleRegions at hnw hap
  have hw0 := hnw _ List.mem_cons_self
  have hw1 := hnw _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hw2 := hnw _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hmC : ∀ j ≤ Nat.log2 N,
      (uptr j, 8 * unitsOf N j) ∈ (List.range (Nat.log2 N + 1)).map fun j ↦ (uptr j, 8 * unitsOf N j) :=
    fun j hj ↦ List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩
  have hmT : ∀ t ∈ tabs, (t.1, t.2.length) ∈ tabs.map fun t ↦ (t.1, t.2.length) :=
    fun t ht ↦ List.mem_map.mpr ⟨t, ht, rfl⟩
  have hwc : ∀ j ≤ Nat.log2 N, NoWrap (uptr j) (8 * unitsOf N j) := fun j hj ↦
    hnw _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (hmC j hj)))))
  have hwt : ∀ t ∈ tabs, NoWrap t.1 t.2.length := fun t ht ↦
    hnw _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (hmT t ht)))))
  obtain ⟨h0r, hap⟩ := List.pairwise_cons.mp hap
  obtain ⟨h1r, hap⟩ := List.pairwise_cons.mp hap
  obtain ⟨h2r, hap⟩ := List.pairwise_cons.mp hap
  obtain ⟨-, -, hct⟩ := List.pairwise_append.mp hap
  have h01 := h0r _ List.mem_cons_self
  have h12 := h1r _ List.mem_cons_self
  have hC0 : ∀ j ≤ Nat.log2 N, Apart p mbBytes (uptr j) (8 * unitsOf N j) := fun j hj ↦
    h0r _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (hmC j hj))))
  have hC2 : ∀ j ≤ Nat.log2 N, Apart units (16 * (Nat.log2 N + 1)) (uptr j) (8 * unitsOf N j) := fun j hj ↦
    h2r _ (List.mem_append_left _ (hmC j hj))
  have hT1 : ∀ t ∈ tabs, Apart base (32 * nodesLen N cut) t.1 t.2.length := fun t ht ↦
    h1r _ (List.mem_cons_of_mem _ (List.mem_append_right _ (hmT t ht)))
  rcases inBuilder_regions hK hw1 hwc hb with hn | ⟨j, hj, hc⟩
  · rcases hq with ⟨i, hi, -, rfl⟩ | ⟨j, hj, hr⟩ | ⟨t, ht, hr⟩
    · exact not_inRange_both h01 hw0 hw1 (inRange_add hi) hn
    · exact not_inRange_both h12 hw1 hw2 hn (inRange_sub hw2 (by omega) hr)
    · exact not_inRange_both (hT1 t ht) hw1 (hwt t ht) hn hr
  · rcases hq with ⟨i, hi, -, rfl⟩ | ⟨j', hj', hr⟩ | ⟨t, ht, hr⟩
    · exact not_inRange_both (hC0 j hj) hw0 (hwc j hj) (inRange_add hi) hc
    · exact not_inRange_both (hC2 j hj) hw2 (hwc j hj) (inRange_sub hw2 (by omega) hr) hc
    · exact not_inRange_both (hct _ (hmC j hj) _ (hmT t ht)) (hwc j hj) (hwt t ht) hc hr

/-- **The Merkle sink's calls keep the other blocks, from the site's simulation**: a job as in
`sinkAbsorbs_sim`, its `Inv` the site's (`MerkleInv`), with `Out` reading the places only at `F`
(`MerkleOutOk`), `F` none of the bytes `Inv` reads, its calls keeping memory mapped (`EffKept`) and its
`Pre` of a block kept by any memory that represents (`hpre`), keeps `Inv` and every other aligned block not
done, fitting and with its `Pre`, on the memories `SimRep` represents. -/
theorem repSteps_sim
    (hs : cx.SimulatesL (RepL cx p base uptr N cut d0 Arena Free Out OutFlags Loc) held cstep 0)
    (hheld : MerkleHeldOk 0 held Loc) (l0 : Claim → L)
    {n : Nat} (hF : MerkleFlagsOk cx p base uptr N cut d0 Arena Free Out OutFlags Loc n)
    (hn : n * 2 ^ cx.sh.b = 2 ^ cx.sh.h) {j : SinkJob} {units : BitVec 64} {lh : LeafHasher}
    {tabs : List (BitVec 64 × List UInt8)}
    (heff : ∀ first xs d, j.eff first xs d =
      (runSteps (Ctx.mStepsL cstep 0 (blockClaim (first / 2 ^ cx.sh.b)))
        (d, l0 (blockClaim (first / 2 ^ cx.sh.b)))).1)
    (hinv : ∀ d, j.Inv d ↔ MerkleInv p base units uptr N cut lh tabs Arena Free d)
    (hdone : ∀ d f, j.Done d f ↔ MerkleDone p d f) (hfits : ∀ k f w d, j.Fits k f w d ↔ MerkleFits p k f w d)
    (hL : ∀ d, j.Inv d → mbLeaves p d = 2 ^ cx.sh.h) {F : BitVec 64 → Prop} (hOut : MerkleOutOk F Out)
    (hFR : ∀ q, F q → ¬ MerkleRead p units N tabs q) {rowsOf : List K → List (List UInt8)}
    {blk : Nat → List K} (hrows : ∀ β, rowsOf (blk (β * 2 ^ cx.sh.b)) = cx.rows β)
    (hkept : EffKept j (SimRep cx p base uptr N cut d0 Arena Free Out OutFlags Loc l0) cx.sh.b blk)
    (hpre : ∀ g d d' st done, SimRep cx p base uptr N cut d0 Arena Free Out OutFlags Loc l0 d' st done →
      j.Pre g (blk g) d → j.Pre g (blk g) d') :
    RepSteps j (SimRep cx p base uptr N cut d0 Arena Free Out OutFlags Loc l0) cx.sh.b blk := by
  intro d st done first _ hI _ hND hFit hR
  have hA := sinkAbsorbs_sim hs hheld l0 hF hn heff hdone hfits hL hrows d st done first hI hND hFit hR
  have hk := hkept d st done first hI hND hFit hR
  obtain ⟨ls, hR, hl⟩ := hR
  have hpb : 0 < 2 ^ cx.sh.b := Nat.two_pow_pos _
  have hfit' := (hfits _ _ _ _).mp hFit
  have hβ : first / 2 ^ cx.sh.b * 2 ^ cx.sh.b = first := Nat.div_mul_cancel hfit'.2.1
  have hlt : first / 2 ^ cx.sh.b < n := by
    have := hfit'.2.2.1; rw [hL d hI, ← hn] at this
    exact Nat.lt_of_mul_lt_mul_right (by rw [hβ]; omega)
  have hd := not_done_of_flags hF hR (hL d hI) hn hlt (mt (hdone _ _).mpr hND)
  have hl0 : ls (blockClaim (first / 2 ^ cx.sh.b)) = l0 (blockClaim (first / 2 ^ cx.sh.b)) :=
    hl _ fun β' hβ' ↦ by
      rw [claimBlocks_blockClaim, List.mem_singleton] at hβ'
      rw [hβ']; exact hd
  -- the block is at its first step, so no claim holds it (`MerkleHeldOk`)
  have hnG : n = cx.G0 := by
    have hG : 2 ^ cx.sh.h = cx.G0 * 2 ^ cx.sh.b := by
      show 2 ^ cx.sh.h = 2 ^ (cx.sh.h - cx.sh.b) * 2 ^ cx.sh.b
      rw [← Nat.pow_add, Nat.sub_add_cancel cx.sh.b_le_h]
    rw [hG] at hn; exact Nat.eq_of_mul_eq_mul_right hpb hn
  have hfree : ∀ c', c' ≠ blockClaim (first / 2 ^ cx.sh.b) →
      ∀ t ∈ Ctx.claimBlocks 0 (blockClaim (first / 2 ^ cx.sh.b)), ¬ held (ls c') t := by
    intro c' _ t ht hh
    rw [claimBlocks_blockClaim, List.mem_singleton] at ht
    subst ht
    refine (hheld _ _ hR.2.2.2.2.1 c' _ hh).2 (first / 2 ^ cx.sh.b * 2 ^ cx.sh.b)
      (cx.rows (first / 2 ^ cx.sh.b)) ?_
    simp [Ctx.pcsOf, hd, Nat.not_le.mpr (hnG ▸ hlt)]
  have hI0 := (hinv d).mp hI
  -- the call keeps every byte `Inv` reads
  have hread : ∀ q, MerkleRead p units N tabs q → (j.eff first (blk first) d).get? q = d.get? q := by
    intro q hq
    obtain ⟨h1, h2, h3, -⟩ := hI0.1 q (merkleRead_own hq)
    rw [heff]
    exact merkle_frame hs hheld l0 _ hOut hR hl0 hfree q (merkleRead_not_inBuilder hI0 hq) h1 h2 h3
      fun hf ↦ hFR q hf hq
  have hI' : j.Inv (j.eff first (blk first) d) :=
    (hinv _).mpr (merkle_invFrame (W := fun _ q ↦ ¬ MerkleRead p units N tabs q) base units uptr N cut lh tabs
      (fun _ _ h ↦ h) d _ hI0 hk fun q hq ↦
        hread q (Classical.byContradiction fun h ↦ hq ⟨blockClaim 0, h⟩))
  refine ⟨hI', fun g hdg hg hndg hfg hpg ↦ ?_⟩
  have hpg' := hpre g _ _ _ _ hA hpg
  obtain ⟨ls', hR', -⟩ := hA
  have hfg' := (hfits _ _ _ _).mp hfg
  have hγ : g / 2 ^ cx.sh.b < n := by
    have := hfg'.2.2.1; rw [hL d hI, ← hn] at this
    exact Nat.lt_of_mul_lt_mul_right (by rw [Nat.div_mul_cancel hdg]; omega)
  have hne : g / 2 ^ cx.sh.b ≠ first / 2 ^ cx.sh.b := fun e ↦
    hg (by rw [← Nat.div_mul_cancel hdg, e, hβ])
  have hdγ := not_done_of_flags hF hR (hL d hI) hn hγ (mt (hdone _ _).mpr hndg)
  have hL' := hL _ hI'
  have hword : ∀ o, o + 8 ≤ mbBytes → (o + 8 ≤ mbFlagsPtr ∨ mbOnce + 8 ≤ o) →
      wordOf (j.eff first (blk first) d) (p + BitVec.ofNat 64 o) 8 = wordOf d (p + BitVec.ofNat 64 o) 8 :=
    fun o ho hp ↦ wordOf_congr fun i hi ↦ by
      rw [add_ofNat_add]
      exact hread _ (.inl ⟨o + i, by omega, by simp only [mbFlagsPtr, mbOnce] at hp ⊢; omega, rfl⟩)
  have hle := hfg'.2.2.1
  rw [hL d hI] at hle
  refine ⟨fun hD ↦ ?_, (hfits _ _ _ _).mpr ⟨?_, hdg, by rw [hL']; exact hle, fun ho ↦ ?_, ?_⟩, hpg'⟩
  · have := (merkleDone_iff hF hR' hL' hn hγ).mp ((hdone _ _).mp hD)
    simp [hdγ, hne] at this
  · rw [show mbRows p _ = mbRows p d from hword mbRowBytes (by decide) (.inl (by decide))]
    exact hfg'.1
  · obtain ⟨-, hlen, -⟩ := ((hF _ _ _ _ hR').1 ho)
    rw [show flagsLen p _ = n from hlen.2, hL', ← hn, Nat.mul_div_cancel _ hpb]
  · rw [show mbCutW p _ = mbCutW p d from hword mbProgCut (by decide) (.inr (by decide))]
    exact hfg'.2.2.2.2

end

#guard_axioms sinkAbsorbs_sim
#guard_axioms repSteps_sim

end

end ProverAsm.Contract.Commit.Merkle
