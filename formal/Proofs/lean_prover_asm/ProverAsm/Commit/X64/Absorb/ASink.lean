module

public import ProverAsm.Commit.X64.Absorb.AComplete
public import ProverAsm.Contract.Commit.MerkleSinkSim
public import ProverAsm.Heavy

/-!
# The site's builder and `BuilderAt`

The Merkle site's view of the builder (`MerkleAt`, `MerkleInv`, `RepMem`) against `absorb`'s and `finish`'s
(`BuilderAt`): the same buffers and counters (`merkleAt_builderAt`), `new`'s builder meets the sink's invariant
(`merkleInv_of_builderAt`), and memory that represents a builder holds it as `BuilderAt` states it
(`builderAt_of_rep`).
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle
open ProverAsm.Commit.X64.Finish

@[expose] public section

/-! ## Encodings -/

/-- A lane's byte `j`. -/
theorem lane_byte (w : UInt64) {j : Nat} (hj : j < 8) :
    (w >>> (8 * j).toUInt64).toUInt8 = UInt8.ofNat (w.toNat / 256 ^ j) := by
  apply UInt8.toNat_inj.mp
  simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : 8 * j < 64), Nat.pow_mul]

/-- Byte `k` of lanes' bytes: byte `k % 8` of lane `k / 8`. -/
theorem lanes_byte : ∀ (l : List UInt64) (k : Nat), k < 8 * l.length →
    (l.flatMap wordBytes)[k]?.getD 0 = (wordBytes (l.getD (k / 8) 0)).getD (k % 8) 0
  | [], k, hk => by simp at hk
  | w :: l, k, hk => by
    rw [List.flatMap_cons]
    by_cases h8 : k < 8
    · rw [List.getElem?_append_left (by simp [wordBytes]; omega)]
      simp [Nat.div_eq_of_lt h8, Nat.mod_eq_of_lt h8, List.getD_eq_getElem?_getD]
    · rw [List.getElem?_append_right (by simp [wordBytes]; omega)]
      have := lanes_byte l (k - 8) (by simp at hk; omega)
      simp only [wordBytes, List.length_map, List.length_range] at this ⊢
      rw [this, show k / 8 = (k - 8) / 8 + 1 by omega, show k % 8 = (k - 8) % 8 by omega]
      simp

/-- **The site's digest bytes are the protocol's.** -/
theorem site_digestBytes (v : LeanVM.Protocol.Digest256) {k : Nat} (hk : k < 32) :
    (ProverAsm.Runtime.digestBytes v).getD k 0 = (LeanVM.Protocol.KeccakHash.digestBytes v).getD k 0 := by
  rw [LeanVM.Protocol.KeccakHash.digestBytes]
  conv_rhs => rw [List.getD_eq_getElem?_getD, lanes_byte _ _ (by simp; omega)]
  have h8 : k % 8 < 8 := Nat.mod_lt _ (by decide)
  simp only [ProverAsm.Runtime.digestBytes, wordBytes, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hk, List.getElem?_range h8, Option.map_some, Option.getD_some]
  rw [lane_byte _ h8]
  congr 3
  rcases v with ⟨⟨l⟩, hl⟩
  simp [Vector.getD]

/-- A `usize`'s value as a word. -/
theorem usizeAt_wordOf {d : DataMem} {a : BitVec 64} {v : Nat} (h : UsizeAt d a v) : wordOf d a 8 = v :=
  (wordAt_of_usizeAt h le_rfl (by have := h.1; omega)).2

/-! ## Slots -/

/-- A node's site address is its slot of the nodes' buffer. -/
theorem nodeAddr_eq (base : BitVec 64) {N cut j i : Nat} (hcj : cut ≤ j) :
    nodeAddr base N cut j i = off base (32 * (flatStart N j - flatStart N cut + i)) := by
  unfold nodeAddr off flatStart
  have h1 : (2 * N) >>> j ≤ (2 * N) >>> cut := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) hcj) (Nat.two_pow_pos _)
  have h2 : (2 * N) >>> cut ≤ 2 * N := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
  congr 3
  omega

/-! ## The site's view of the builder -/

/-- **The site's builder is `BuilderAt`'s**: memory holding the builder at `p` both as the site sees it
(`MerkleAt`: its nodes' buffer `base`, units' slices `units`, level `j`'s counters at `uptr j`, `N` leaves)
and as `absorb`'s contract states it (`BuilderAt`) gives the same buffer, the same leaf count, and level `j`'s
counters `ups[j]` at `uptr j`: what `merkleRep_absorb` takes. -/
theorem merkleAt_builderAt {d : DataMem} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
    {lh : LeafHasher} {lanes : Nat} {st : Builder} {np up : BitVec 64} {ups : List (BitVec 64)}
    {fp : Option (BitVec 64 × Nat)} (hM : MerkleAt d p base units uptr N cut lh) (hB : BuilderAt d p lanes st np up ups fp) :
    base = np ∧ units = up ∧ N = st.numLeaves ∧ ∀ j (hj : j < ups.length), uptr j = ups[j] := by
  obtain ⟨-, -, -, -, -, u248, u256, -, -, -, -, -, -, u272, -, hlen, hcs, -⟩ := hB
  have hbase : base = np :=
    BitVec.eq_of_toNat_eq (usizeAt_unique u248 hM.baseAt).symm
  have hunits : units = up :=
    BitVec.eq_of_toNat_eq (usizeAt_unique u272 hM.unitsAt).symm
  have hN : N = st.numLeaves := (usizeAt_unique u256 hM.numLeaves).symm
  refine ⟨hbase, hunits, hN, fun j hj => ?_⟩
  obtain ⟨c0, -, -⟩ := hcs j hj
  have hw := hM.levels j (by rw [hN]; omega)
  rw [hunits] at hw
  exact BitVec.eq_of_toNat_eq (usizeAt_unique c0 hw.1).symm

/-- The sink's invariant gives the leaf count: `mbLeaves` reads `N` (`MerkleAt.progLeaves`). -/
theorem MerkleInv.leaves {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
    {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {d : DataMem}
    (hi : MerkleInv p base units uptr N cut lh tabs Arena Free d) : mbLeaves p d = N :=
  usizeAt_wordOf hi.2.1.progLeaves

/-- A byte of the builder's own memory is in its header outside the flags' pointer, or in another of its
regions (`merkleRegions`' tail). -/
theorem merkleOwn_regions {p base units q : BitVec 64} {uptr : Nat → BitVec 64} {N cut K : Nat}
    {tabs : List (BitVec 64 × List UInt8)} (hN : N = 2 ^ K)
    (hnw : ∀ r ∈ merkleRegions p base units uptr N cut tabs, NoWrap r.1 r.2)
    (h : MerkleOwn p base units uptr N cut tabs q) :
    (InRange p mbBytes q ∧ ¬ PtrWord p q) ∨
      ∃ r ∈ (merkleRegions p base units uptr N cut tabs).tail, InRange r.1 r.2 q := by
  have hmC : ∀ j ≤ Nat.log2 N,
      (uptr j, 8 * unitsOf N j) ∈ (merkleRegions p base units uptr N cut tabs).tail := fun j hj ↦
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩)))
  have hwc : ∀ j ≤ Nat.log2 N, NoWrap (uptr j) (8 * unitsOf N j) := fun j hj ↦
    hnw _ (List.mem_of_mem_tail (hmC j hj))
  have hw1 := hnw _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hw2 := hnw _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  rcases h with h | ⟨j, hj, hr⟩ | h | h | ⟨t, ht, hr⟩
  · exact .inl h
  · exact .inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, InRange.of_off hw2 (by omega) hr⟩
  · exact .inr ⟨_, List.mem_cons_self, h⟩
  · rcases inBuilder_regions hN hw1 hwc h with h | ⟨j, hj, h⟩
    · exact .inr ⟨_, List.mem_cons_self, h⟩
    · exact .inr ⟨_, hmC j hj, h⟩
  · exact .inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_map.mpr ⟨t, ht, rfl⟩))), hr⟩

/-- **`new`'s builder meets the sink's invariant**: the builder at `p` as `BuilderAt` states it, its level `j`'s
counters at `uptr j = ups[j]`, with its regions and the tables `tabs` mapped, not wrapping and pairwise apart,
its own memory off `Arena` and `Free`, and the tables' bytes in place. -/
theorem merkleInv_of_builderAt {d : DataMem} {p np up : BitVec 64} {ups : List (BitVec 64)} {lanes : Nat}
    {st : Builder} {fp : Option (BitVec 64 × Nat)} {uptr : Nat → BitVec 64} {tabs : List (BitVec 64 × List UInt8)}
    {Arena Free : BitVec 64 → Prop} (hB : BuilderAt d p lanes st np up ups fp)
    (huptr : ∀ j (hj : j < ups.length), uptr j = ups[j])
    (hmap : ∀ r ∈ merkleRegions p np up uptr st.numLeaves st.cut tabs, Mapped d r.1 r.2)
    (hnw : ∀ r ∈ merkleRegions p np up uptr st.numLeaves st.cut tabs, NoWrap r.1 r.2)
    (hap : (merkleRegions p np up uptr st.numLeaves st.cut tabs).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2)
    (hAF : ∀ q, MerkleOwn p np up uptr st.numLeaves st.cut tabs q → ¬ Arena q ∧ ¬ Free q)
    (htab : ∀ t ∈ tabs, BytesAt d t.1 t.2) :
    MerkleInv p np up uptr st.numLeaves st.cut st.leaves tabs Arena Free d := by
  obtain ⟨-, ⟨K, hK, hK62⟩, hcut, hlh, hvec, u248, u256, u264, u312, u320, -, -, -, u272, u280, hlen, hcs, -⟩ := hB
  have hw0 := hnw _ List.mem_cons_self
  have hmapped : ∀ r ∈ merkleRegions p np up uptr st.numLeaves st.cut tabs, ∀ q, InRange r.1 r.2 q →
      (d.get? q).isSome := fun r hr q hq ↦ by
    rw [eq_add_of_inRange hq]; exact hmap r hr _ hq
  refine ⟨fun q hq ↦ ?_, ⟨⟨K, hK, hK62⟩, hcut, hlh, hvec, u248, u256, u264, u312, u320, u272,
    by rw [← hlen]; exact u280, fun j hj ↦ ?_⟩, fun i hi ↦ ?_, htab, hnw, hap⟩
  · obtain ⟨h1, h2⟩ := hAF q hq
    rcases merkleOwn_regions hK hnw hq with ⟨hin, hp⟩ | ⟨r, hr, hin⟩
    · exact ⟨h1, h2, hp, hmapped _ List.mem_cons_self q hin⟩
    · refine ⟨h1, h2, fun hp ↦ ?_, hmapped r (List.mem_of_mem_tail hr) q hin⟩
      have hr' : r ∈ (merkleRegions p np up uptr st.numLeaves st.cut tabs).tail := hr
      unfold merkleRegions at hap hr'
      exact not_inRange_both ((List.pairwise_cons.mp hap).1 r hr') hw0 (hnw r (List.mem_of_mem_tail hr))
        (InRange.of_off hw0 (show mbFlagsPtr + 8 ≤ mbBytes by decide) hp) hin
  · have hj' : j < ups.length := by rw [hlen]; omega
    obtain ⟨c0, c8, -⟩ := hcs j hj'
    rw [huptr j hj']
    refine ⟨c0, ?_⟩
    rw [add_ofNat_add]
    exact c8
  · have := hmapped _ List.mem_cons_self (p + BitVec.ofNat 64 (mbFlagsPtr + i))
      (ProverAsm.Runtime.inRange_add (show mbFlagsPtr + i < mbBytes by simp only [mbFlagsPtr, mbBytes]; omega))
    exact this

/-- **Memory that represents the builder holds it as `BuilderAt` states it**: with the sink's invariant (the
header, the buffers), the represented builder `st` (`RepMem`: the nodes the model holds in their slots, the
counters the model's, each below `2^64`), its batch width `lanes` and leaf hasher the invariant's, and the
`OnceLock` at `288` holding `fp`, the builder at `p` is `BuilderAt` of `st` with its nodes' buffer `base`,
counters' box `units` and level `j`'s counters at `uptr j`. -/
theorem builderAt_of_rep {d d0 : DataMem} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
    {lh : LeafHasher} {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {st : Builder}
    {lanes : Nat} {fp : Option (BitVec 64 × Nat)} (hi : MerkleInv p base units uptr N cut lh tabs Arena Free d)
    (hr : RepMem base uptr N cut d0 d st) (hlanes : st.lanes = lanes) (hlh : st.leaves = lh)
    (hunits : ∀ j u, st.units j u < 2 ^ 64) (hfp : OnceLockAt d (off p 288) fp) :
    BuilderAt d p lanes st base units ((List.range (Nat.log2 N + 1)).map uptr) fp := by
  have hat := hi.2.1
  obtain ⟨K, hK, hK62⟩ := hat.pow
  obtain rfl : N = st.numLeaves := hr.numLeaves_eq.symm
  obtain rfl : cut = st.cut := hr.cut_eq.symm
  have hnwb : NoWrap base (32 * nodesLen st.numLeaves st.cut) :=
    hi.2.2.2.2.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
  refine ⟨hlanes, ⟨K, hK, hK62⟩, hat.cut_le, hlh ▸ hat.leaves, hat.vec, hat.baseAt, hat.numLeaves, hat.cutAt,
    hat.progLeaves, hat.progCut, hnwb, hi.mapped_nodes, fun j i v hcj hjl hiw hv k hk ↦ ?_, hat.unitsAt,
    by simpa using hat.unitsLen, by simp, fun j hj ↦ ?_, ?_⟩
  · -- a node the model holds, in its slot
    have hn := hr.nodes_eq j i ⟨hcj, hjl, hiw⟩ k (by rw [length_digestBytes] at hk; exact hk)
    rw [hv, nodeAddr_eq base hcj] at hn
    simp only at hn
    rw [hn, site_digestBytes v (by rw [length_digestBytes] at hk; exact hk), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hk, Option.getD_some]
  · simp only [List.length_map, List.length_range] at hj
    have hjl : j ≤ Nat.log2 st.numLeaves := by omega
    obtain ⟨c0, c8⟩ := hat.levels j hjl
    simp only [List.getElem_map, List.getElem_range]
    rw [add_ofNat_add] at c8
    refine ⟨c0, c8, fun u hu ↦ ?_⟩
    have hu' : InUnits st.numLeaves j u := ⟨hjl, hu⟩
    have hx : (BitVec.ofNat 64 (st.units j u)).toNat = st.units j u := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hunits j u)]
    rw [← hx]
    refine ProverAsm.Bus.X64.Coarsen.usizeAt_of_bytes fun k hk ↦ ?_
    rw [show off (uptr j) (8 * u) = unitAddr uptr j u from rfl, hr.units_eq j u hu' k hk]
    simp only [NativeRustcX64.Sym.byteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hunits j u), Nat.pow_mul]
  · rcases fp with _ | ⟨f, n⟩
    · simpa [OnceLockAt, add_ofNat_add] using hfp
    · simpa [OnceLockAt, add_ofNat_add] using hfp

end

#guard_axioms merkleAt_builderAt
#guard_axioms merkleInv_of_builderAt
#guard_axioms builderAt_of_rep

end ProverAsm.Commit.X64.Absorb
