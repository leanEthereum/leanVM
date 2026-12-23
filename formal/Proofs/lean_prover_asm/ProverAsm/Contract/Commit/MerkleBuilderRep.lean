module

public import ProverAsm.Contract.Commit.MerklePre
public import ProverAsm.Commit.X64.Absorb.ASink

/-!
# The site's representation is `absorb`'s builder

Memory that meets the Merkle sink's invariant (`MerkleInv`, the builder's nodes' buffer at `np` and units'
slices at `up`) and represents a configuration `x` of the absorbs' run (`MerkleInst.Rep`, level `j`'s counters
at `uptr j = ups[j]`) holds `x`'s builder as `absorb`'s contract states it (`builderAt_of_rep`): the header from
`MerkleAt`, the nodes and counters from `RepMem`, the `OnceLock` from the places (`once_word`, `len_word`) and
the flags' block (`RepL`'s flags clause). The flags are `flagsOf`: allocated exactly when the `Once` word says so.
-/

namespace ProverAsm.Contract.Commit.Merkle

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
  ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle

@[expose] public section

/-- **The flags the builder at `p` holds in `d`**: its flags' pointer and count once the `Once` word is
complete, none before. -/
noncomputable def flagsOf (p : BitVec 64) (d : DataMem) : Option (BitVec 64 × Nat) :=
  open Classical in if OnceDone p d then some (flagsPtr p d, flagsLen p d) else none

section
variable {cx : Ctx} {p np up : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {d0 d : DataMem} {first : Nat}
  {ls : Claim → MLoc} {x : Conf} {ups : List (BitVec 64)}

/-- The builder's `OnceLock` from the places: `INCOMPLETE` before a block is begun, else the flags'
pointer, the tree's `G0` flags, and the flags mapped. -/
theorem once_of_rep (hL : Layout p np uptr N cut Arena Free)
    (hR : Rep cx p np uptr N cut d0 Arena Free first (d, ls) x) :
    match flagsOf p d with
    | none => WordAt d (off p 304) 4 3
    | some (f, n) => WordAt d (off p 304) 4 0 ∧ UsizeAt d (off p 288) f.toNat ∧ UsizeAt d (off p 296) n ∧
        Mapped d f n := by
  have hw := once_word hL.hdr hR
  have hiff := onceDone_iff hL.hdr hR
  unfold flagsOf
  by_cases ho : OnceDone p d
  · rw [ite_eq_left ho]
    have hb := hiff.mp ho
    simp only [hb, ↓reduceIte] at hw
    have hl := len_word hL.hdr hR hb
    have hlen : flagsLen p d = cx.G0 := hl.2
    have hwp : wordOf d (p + BitVec.ofNat 64 mbFlagsPtr) 8 < 2 ^ 64 :=
      Nat.lt_of_lt_of_le (wordOf_lt_pow d _ 8) (by decide)
    refine ⟨hw, ?_, ?_, fun i hi ↦ ?_⟩
    · have hpw : WordAt d (p + BitVec.ofNat 64 mbFlagsPtr) 8 (wordOf d (p + BitVec.ofNat 64 mbFlagsPtr) 8) :=
        ⟨fun i hi ↦ by rw [add_ofNat_add]; exact hR.2.2.1 i hi, rfl⟩
      have e : (flagsPtr p d).toNat = wordOf d (p + BitVec.ofNat 64 mbFlagsPtr) 8 := by
        unfold flagsPtr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwp]
      rw [e]
      exact ProverAsm.Bus.X64.usizeAt_of_wordAt hpw hwp
    · rw [hlen]
      exact ProverAsm.Bus.X64.usizeAt_of_wordAt hl (Nat.lt_of_lt_of_le (G0_lt cx) (by decide))
    · rw [(hR.2.2.2.1 ho).2.2 i hi]; rfl
  · rw [ite_eq_right ho]
    have hb : ¬ Begun cx x.2 := fun h ↦ ho (hiff.mpr h)
    simp only [hb, ↓reduceIte] at hw
    exact hw

/-- **The site's representation is `absorb`'s builder**: memory that meets the sink's invariant over the
nodes' buffer `np` and the units' slices `up` and represents `x`, level `j`'s counters at `ups[j]`, holds
`x`'s builder with the flags `flagsOf`, its counters below `2^64` (`hu`). -/
theorem builderAt_of_rep (hL : Layout p np uptr N cut Arena Free)
    (hI : MerkleInv p np up uptr N cut lh tabs Arena Free d)
    (hR : Rep cx p np uptr N cut d0 Arena Free first (d, ls) x) (hlh : cx.lh = lh)
    (hlen : ups.length = Nat.log2 N + 1) (huptr : ∀ j (hj : j < ups.length), uptr j = ups[j])
    (hu : ∀ j u, InUnits N j u → x.1.units j u < 2 ^ 64) :
    BuilderAt d p cx.sh.lanes x.1 np up ups (flagsOf p d) := by
  obtain ⟨hown, hM, -, -, hnw, -⟩ := hI
  have hrep := hR.1
  obtain ⟨B0, C, B, φ, hrun⟩ := hR.2.2.2.2.2
  obtain rfl : x.1.numLeaves = N := hrep.numLeaves_eq
  obtain rfl : x.1.cut = cut := hrep.cut_eq
  have hnwN : NoWrap np (32 * nodesLen x.1.numLeaves x.1.cut) :=
    hnw _ (List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨hrun.inv.lanes, hM.pow, hM.cut_le, hrun.inv.leaves ▸ hlh ▸ hM.leaves, hM.vec, hM.baseAt,
    hM.numLeaves, hM.cutAt, hM.progLeaves, hM.progCut, hnwN, fun i hi ↦ ?_, fun j i v hcj hjl hiw hv ↦ ?_,
    hM.unitsAt, hlen ▸ hM.unitsLen, hlen, fun j hj ↦ ?_, once_of_rep hL hR⟩
  · -- the nodes' buffer is the builder's own memory
    exact (hown _ (.inr (.inr (.inl (inRange_add hi))))).2.2.2
  · -- a node the builder holds is in its slot
    intro k hk
    rw [ProverAsm.Commit.X64.Finish.length_digestBytes] at hk
    have hb := hrep.nodes_eq j i ⟨hcj, hjl, hiw⟩ k hk
    rw [hv] at hb
    dsimp only at hb
    rw [ProverAsm.Commit.X64.Absorb.nodeAddr_eq np hcj] at hb
    rw [hb, ProverAsm.Commit.X64.Absorb.site_digestBytes v hk, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [ProverAsm.Commit.X64.Finish.length_digestBytes]; exact hk),
      Option.getD_some]
  · -- level `j`'s counters
    have hjl : j ≤ Nat.log2 x.1.numLeaves := by omega
    have hcnt : unitsOf x.1.numLeaves j = unitCount x.1 j := by
      simp only [unitsOf, unitCount, Builder.width, show unitNodes = unitSize from rfl]
    obtain ⟨l0, l8⟩ := hM.levels j hjl
    rw [add_ofNat_add] at l8
    refine ⟨by rw [← huptr j hj]; exact l0, by rw [← hcnt]; exact l8, fun u hu' ↦ ?_⟩
    have hin : InUnits x.1.numLeaves j u := ⟨hjl, by rw [← hcnt] at hu'; exact hu'⟩
    have hlt := hu j u hin
    refine ProverAsm.Bus.X64.usizeAt_of_wordAt (wordAt_of_digits (Nat.lt_of_lt_of_le hlt (by decide))
      fun k hk ↦ ?_) hlt
    rw [← huptr j hj]
    exact hrep.units_eq j u hin k hk

end

end

#guard_axioms once_of_rep
#guard_axioms builderAt_of_rep

end ProverAsm.Contract.Commit.Merkle
