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
  {ls : Claim → MLoc} {x : MerkleConf} {ups : List (BitVec 64)}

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

/-- **A run's counters are below `2^64`**: level `L s + H s`'s count a multiple `2^(K s - H s) ≤ 2^9` of the
arrived groups, at most `R s ≤ 2^10`, every other level's `0`. -/
theorem units_lt_of_run {x' : MerkleConf} {B0 : Nat → Bool}
    {C : Nat → Nat} {B : Nat → Bool} {φ : Nat → Nat → GS} (hrun : cx.Run x' B0 C B φ) (j u : Nat) :
    x'.1.units j u < 2 ^ 64 := by
  by_cases hs : ∃ s, cx.sh.IsStage s ∧ ¬ cx.sh.Top s ∧ j = cx.sh.L s + cx.sh.H s
  · obtain ⟨s, h1, h2, rfl⟩ := hs
    rw [hrun.inv.count s u h1 h2]
    have hc := Ctx.cnt_le (cx := cx) φ s u
    have hH := (Shape.H_le (sh := cx.sh) s).2
    have hR : cx.sh.R s ≤ 2 ^ 10 :=
      Nat.pow_le_pow_right (by decide) (by rw [Shape.K_succ]; omega)
    have hK : 2 ^ (cx.sh.K s - cx.sh.H s) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
    calc _ ≤ 2 ^ 9 * 2 ^ 10 := Nat.mul_le_mul hK (hc.trans hR)
      _ < 2 ^ 64 := by decide
  · rw [hrun.inv.count0 j u fun s h1 h2 e ↦ hs ⟨s, h1, h2, e⟩]
    exact Nat.two_pow_pos _

/-- The places with the tasks `l` done. -/
def donePcs (l : List Nat) (pcs : Nat → AbsorbPc) : Nat → AbsorbPc :=
  fun t ↦ if t ∈ l then .done else pcs t

/-- **The sink's calls on distinct blocks at their first step represent their absorbs**: from a canonical
representation of `d`, which meets the invariant, the calls on the blocks from the rows `bs` (tasks
`f / 2^b`, distinct, each at its first step) represent the builder with those blocks absorbed in order and
their tasks done, keep the invariant and every byte it reads. -/
theorem sinkRun_canon (hL : Layout p np uptr N cut Arena Free) {a : BitVec 64}
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i))
    (hFR : ∀ q, MerkleInst.F p q → ¬ MerkleRead p up N tabs q) (Nc start numNtts k : Nat)
    (lane : Nat → Array K) :
    ∀ (bs : List Nat) (d : DataMem) (x : MerkleConf), Rep cx p np uptr N cut d0 Arena Free 0 (d, canonLs x.2) x →
      MerkleInv p np up uptr N cut lh tabs Arena Free d → (bs.map (· / 2 ^ cx.sh.b)).Nodup →
      (∀ f ∈ bs, AtStart (x.2 (f / 2 ^ cx.sh.b))) →
      Rep cx p np uptr N cut d0 Arena Free 0
          (sinkRun (merkleEff cx p np uptr N cut Arena a) Nc start numNtts k lane bs d,
            canonLs (donePcs (bs.map (· / 2 ^ cx.sh.b)) x.2))
          (Builder.absorbAll cx.π cx.sh.b cx.rows (bs.map (· / 2 ^ cx.sh.b)) x.1,
            donePcs (bs.map (· / 2 ^ cx.sh.b)) x.2) ∧
        MerkleInv p np up uptr N cut lh tabs Arena Free
          (sinkRun (merkleEff cx p np uptr N cut Arena a) Nc start numNtts k lane bs d) ∧
        ∀ q, MerkleRead p up N tabs q →
          (sinkRun (merkleEff cx p np uptr N cut Arena a) Nc start numNtts k lane bs d).get? q = d.get? q
  | [], d, x, hR, hI, _, _ => by
    have e : donePcs [] x.2 = x.2 := funext fun t ↦ by simp [donePcs]
    simp only [List.map_nil, e]
    exact ⟨hR, hI, fun _ _ ↦ rfl⟩
  | f :: bs, d, x, hR, hI, hnd, hst => by
    have hβ := hst f List.mem_cons_self
    have hR1 := eff_rep hL hfa hR hβ
    have hI1 := eff_inv hL hfa hFR hR hβ hI
    rw [List.map_cons, List.nodup_cons] at hnd
    have hst1 : ∀ f' ∈ bs, AtStart ((donePcs [f / 2 ^ cx.sh.b] x.2) (f' / 2 ^ cx.sh.b)) := fun f' hf' ↦ by
      have hne : f' / 2 ^ cx.sh.b ≠ f / 2 ^ cx.sh.b := fun e ↦
        hnd.1 (e ▸ List.mem_map_of_mem hf')
      simp only [donePcs, List.mem_singleton, hne, ↓reduceIte]
      exact hst f' (List.mem_cons_of_mem _ hf')
    obtain ⟨hR2, hI2, hr2⟩ := sinkRun_canon hL hfa hFR Nc start numNtts k lane bs _
      (Builder.absorbAll cx.π cx.sh.b cx.rows [f / 2 ^ cx.sh.b] x.1, donePcs [f / 2 ^ cx.sh.b] x.2) hR1 hI1 hnd.2 hst1
    have e : donePcs (bs.map (· / 2 ^ cx.sh.b)) (donePcs [f / 2 ^ cx.sh.b] x.2) =
        donePcs ((f :: bs).map (· / 2 ^ cx.sh.b)) x.2 := funext fun t ↦ by
      simp only [donePcs, List.map_cons, List.mem_cons]
      by_cases h1 : t = f / 2 ^ cx.sh.b <;> by_cases h2 : t ∈ bs.map (· / 2 ^ cx.sh.b) <;> simp [h1, h2]
    rw [e, ← Builder.absorbAll_append] at hR2
    exact ⟨hR2, hI2, fun q hq ↦ (hr2 q hq).trans (eff_reads hL hfa hFR hR hβ hI hq)⟩

/-- **`new`'s builder is a representation of the dispatch's start**, from itself: memory that meets the sink's
invariant and holds a builder `st` with its flags not allocated, level `j`'s counters at `ups[j]`, represents
`st` with no block begun, every claim at its first state, the configuration a run reaches (`hrun`). -/
theorem rep_of_builderAt (hI : MerkleInv p np up uptr N cut lh tabs Arena Free d)
    {lanes : Nat} {st : Builder} (hB : BuilderAt d p lanes st np up ups none)
    (huptr : ∀ j (hj : j < ups.length), uptr j = ups[j])
    (hrun : ∃ B0 C B φ, cx.Run (st, cx.pcsOf fun _ ↦ false) B0 C B φ) :
    Rep cx p np uptr N cut d Arena Free first (d, l0) (st, cx.pcsOf fun _ ↦ false) := by
  obtain ⟨-, -, -, -, -, -, -, -, hpl, hpc, -, -, hnodes, -, -, hlen, hlev, honce⟩ := hB
  have honce : WordAt d (p + BitVec.ofNat 64 mbOnce) 4 onceIncomplete := honce
  obtain rfl : st.numLeaves = N := (wordOf_of_usizeAt hpl).symm.trans (inv_leaves hI)
  obtain rfl : st.cut = cut := (wordOf_of_usizeAt hpc).symm.trans (inv_cut hI)
  have hnb : ¬ Begun cx (cx.pcsOf fun _ ↦ false) := fun ⟨t, ht, hs⟩ ↦ hs ((atStart_pcsOf _ ht).mpr rfl)
  refine ⟨⟨rfl, rfl, fun j i hin k hk ↦ ?_, fun j u hin k hk ↦ ?_⟩, fun q _ _ _ _ ↦ ?_, hI.2.2.1,
    fun ho ↦ absurd (honce.2.symm.trans ho) (by decide), loc_l0 fun t ↦ ?_, hrun⟩
  · -- a node `st` holds is its digest's bytes
    obtain ⟨hcj, hjl, hi⟩ := hin
    split
    · rename_i v hv
      have hb := hnodes j i v hcj hjl hi hv k
        (by rw [ProverAsm.Commit.X64.Finish.length_digestBytes]; exact hk)
      rw [ProverAsm.Commit.X64.Absorb.nodeAddr_eq np hcj, hb, ProverAsm.Commit.X64.Absorb.site_digestBytes v hk,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
          (by rw [ProverAsm.Commit.X64.Finish.length_digestBytes]; exact hk), Option.getD_some]
    · rfl
  · -- a counter's bytes
    obtain ⟨hjl, hu⟩ := hin
    have hj : j < ups.length := by omega
    have hcnt : unitsOf st.numLeaves j = unitCount st j := by
      simp only [unitsOf, unitCount, Builder.width, show unitNodes = unitSize from rfl]
    have hU := (hlev j hj).2.2 u (by rw [← hcnt]; exact hu)
    dsimp only
    rw [unitAddr, huptr j hj, show ups[j] + BitVec.ofNat 64 (8 * u) = off ups[j] (8 * u) from rfl,
      ProverAsm.Bus.X64.bytes_of_usizeAt hU k hk]
    simp only [NativeRustcX64.Sym.byteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hU.1, Nat.pow_mul]
  · -- outside the builder: the start's bytes, the `Once` word `INCOMPLETE`
    unfold Out
    split
    · rename_i hq
      have e := honce.byte hq
      rw [← eq_add_of_inRange hq] at e
      exact e
    · rw [ite_eq_right fun h ↦ hnb h.2]
  · by_cases ht : t < cx.G0
    · exact .inl ((atStart_pcsOf (cx := cx) (fun _ ↦ false) ht).mpr rfl)
    · exact .inr (show cx.pcsOf (fun _ ↦ false) t = .done from ite_eq_left (.inr (Nat.not_lt.mp ht)))

/-- A word of the header reads the same in memories that agree on the header. -/
theorem hdr_word {d' : DataMem} (hs : ∀ i < mbBytes, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i))
    {o n : Nat} (hon : o + n ≤ mbBytes) : wordOf d' (p + BitVec.ofNat 64 o) n = wordOf d (p + BitVec.ofNat 64 o) n :=
  wordOf_congr fun i hi ↦ by rw [add_ofNat_add]; exact hs _ (by omega)

/-- **A representation, anchored at any memory that agrees on the builder**: memory `d'` that agrees with
`d` on the header, the nodes and counters and, once allocated, the flags' block represents what `d`
represents, from the start memory `d'` itself. Only the header's `Once` word and flags' count are the places';
every other byte outside the builder is the start memory's. -/
theorem rep_reanchor (hR : Rep cx p np uptr N cut d0 Arena Free first (d, ls) x) {d' : DataMem}
    (hs : ∀ i < mbBytes, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i))
    (hb : ∀ q, InBuilder np uptr N cut q → d'.get? q = d.get? q)
    (hf : OnceDone p d → ∀ i < flagsLen p d,
      d'.get? (flagsPtr p d + BitVec.ofNat 64 i) = d.get? (flagsPtr p d + BitVec.ofNat 64 i)) :
    Rep cx p np uptr N cut d' Arena Free first (d', ls) x := by
  obtain ⟨hm, hout, hptr, hfl, hloc, hrun⟩ := hR
  have hhdr : ∀ {o n : Nat} {q : BitVec 64}, o + n ≤ mbBytes → (q - (p + BitVec.ofNat 64 o)).toNat < n →
      d'.get? q = d.get? q := fun hon hq ↦ by
    rw [eq_hdr hq]; exact hs _ (by omega)
  have hP : flagsPtr p d' = flagsPtr p d := by
    unfold flagsPtr; rw [hdr_word hs (by decide)]
  have hN : flagsLen p d' = flagsLen p d := hdr_word hs (by decide)
  have hO : OnceDone p d' ↔ OnceDone p d := by
    unfold OnceDone; rw [hdr_word hs (by decide)]
  refine ⟨⟨hm.numLeaves_eq, hm.cut_eq, fun j i hin k hk ↦ ?_, fun j u hin k hk ↦ ?_⟩,
    fun q h1 h2 h3 h4 ↦ ?_, fun i hi ↦ ?_, fun ho ↦ ?_, hloc, hrun⟩
  · have e := hm.nodes_eq j i hin k hk
    split
    · rename_i v hv
      rw [hv] at e
      rw [hb _ (.inl ⟨j, i, hin, inRange_add hk⟩)]; exact e
    · rfl
  · rw [hb _ (.inr ⟨j, u, hin, inRange_add hk⟩)]; exact hm.units_eq j u hin k hk
  · have e := hout q h1 h2 h3 h4
    simp only [Out] at e ⊢
    split
    · rename_i hq; rw [ite_eq_left hq] at e; rw [hhdr (o := mbOnce) (by decide) hq]; exact e
    · rename_i hq
      split
      · rename_i hq'; rw [ite_eq_right hq, ite_eq_left hq'] at e
        rw [hhdr (o := mbFlagsLen) (by decide) hq'.1]; exact e
      · rfl
  · show (d'.get? _).isSome = true
    rw [hs _ (by unfold mbFlagsPtr mbBytes; omega)]; exact hptr i hi
  · obtain ⟨hnw, har, hby⟩ := hfl (hO.mp ho)
    rw [hP, hN]
    exact ⟨hnw, har, fun i hi ↦ by rw [hf (hO.mp ho) i hi]; exact hby i hi⟩

end

end

#guard_axioms rep_reanchor
#guard_axioms once_of_rep
#guard_axioms builderAt_of_rep
#guard_axioms units_lt_of_run
#guard_axioms rep_of_builderAt
#guard_axioms sinkRun_canon

end ProverAsm.Contract.Commit.Merkle
