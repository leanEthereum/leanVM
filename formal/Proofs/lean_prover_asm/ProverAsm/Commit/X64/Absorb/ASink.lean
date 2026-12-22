module

public import ProverAsm.Commit.X64.Absorb.AComplete
public import ProverAsm.Contract.Commit.MerkleSink
public import ProverAsm.Heavy

/-!
# `absorb`'s return represents the model's `absorb`, and the Merkle sink absorbs

`merkleRep_absorb`: memory that represents the builder `st` (`MerkleRep`) at `absorb`'s entry represents,
at its return (`AbsorbPost`), the model's `absorb` of the rows with the block done: a node the result
holds is in its slot (`BuilderAt`), a node it does not was not written before either (`Grows`) and its slot
is one `absorb` leaves alone; the counters are `BuilderAt`'s and the flags `FlagsAt`'s.

`sinkAbsorbs_merkle`: the Merkle sink absorbs (`SinkAbsorbs`) when its effect is an `absorb` call's
(`EffAbsorbs`).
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

/-- A `usize`'s byte `k`. -/
theorem usizeAt_byte {d : DataMem} {a : BitVec 64} {v : Nat} (h : UsizeAt d a v) {k : Nat} (hk : k < 8) :
    d.get? (a + BitVec.ofNat 64 k) = some (UInt8.ofNat (v / 256 ^ k)) := by
  rw [ProverAsm.Bus.X64.Coarsen.bytes_of_usizeAt h k hk]
  simp only [NativeRustcX64.Sym.byteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.1, Nat.pow_mul]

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

/-- A level's slots: level `j`'s from `2^(K+1-c) - 2^(K+1-j)`, `2^(K-j)` of them. -/
theorem slot_bounds {K c j i : Nat} (hc : c ≤ j) (hj : j ≤ K) (hi : i < 2 ^ (K - j)) :
    2 ^ (K + 1 - c) - 2 ^ (K + 1 - j) ≤ flatStart (2 ^ K) j - flatStart (2 ^ K) c + i ∧
      flatStart (2 ^ K) j - flatStart (2 ^ K) c + i < 2 ^ (K + 1 - c) - 2 ^ (K - j) := by
  rw [flatStart_sub hc (by omega)]
  have e : 2 ^ (K + 1 - j) = 2 * 2 ^ (K - j) := by
    rw [show K + 1 - j = (K - j) + 1 by omega, Nat.pow_succ]; omega
  have h1 : 2 ^ (K + 1 - j) ≤ 2 ^ (K + 1 - c) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **Two nodes' slots are one only for one node.** -/
theorem slot_inj {K c j i j' i' : Nat} (hc : c ≤ j) (hj : j ≤ K) (hi : i < 2 ^ (K - j)) (hc' : c ≤ j')
    (hj' : j' ≤ K) (hi' : i' < 2 ^ (K - j'))
    (he : flatStart (2 ^ K) j - flatStart (2 ^ K) c + i = flatStart (2 ^ K) j' - flatStart (2 ^ K) c + i') :
    j = j' ∧ i = i' := by
  have b := slot_bounds hc hj hi
  have b' := slot_bounds hc' hj' hi'
  rcases Nat.lt_trichotomy j j' with hlt | rfl | hlt
  · have : 2 ^ (K + 1 - j') ≤ 2 ^ (K - j) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · rw [flatStart_sub hc (by omega)] at he; omega
  · have : 2 ^ (K + 1 - j) ≤ 2 ^ (K - j') := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-! ## The site's view of the builder -/

/-- A word read two ways: two values of one `usize`, the second as a `WordAt`, are one. -/
theorem usizeAt_wordAt {d : DataMem} {a : BitVec 64} {v w : Nat} (hu : UsizeAt d a v) (hw : WordAt d a 8 w) :
    v = w :=
  (usizeAt_wordOf hu).symm.trans hw.2

/-- **The site's builder is `BuilderAt`'s**: memory holding the builder at `p` both as the site sees it
(`MerkleAt`: its nodes' buffer `base`, units' slices `units`, level `j`'s counters at `uptr j`, `N` leaves)
and as `absorb`'s contract states it (`BuilderAt`) gives the same buffer, the same leaf count, and level `j`'s
counters `ups[j]` at `uptr j`: what `merkleRep_absorb` takes. -/
theorem merkleAt_builderAt {d : DataMem} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
    {lanes : Nat} {st : Builder} {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)}
    (hM : MerkleAt d p base units uptr N cut) (hB : BuilderAt d p lanes st np up ups fp) :
    base = np ∧ units = up ∧ N = st.numLeaves ∧ ∀ j (hj : j < ups.length), uptr j = ups[j] := by
  obtain ⟨-, -, -, -, -, u248, u256, -, -, -, -, -, -, u272, -, hlen, hcs, -⟩ := hB
  have hbase : base = np :=
    BitVec.eq_of_toNat_eq (usizeAt_wordAt u248 hM.base).symm
  have hunits : units = up :=
    BitVec.eq_of_toNat_eq (usizeAt_wordAt u272 hM.unitsAt).symm
  have hN : N = st.numLeaves := (usizeAt_wordAt u256 hM.numLeaves).symm
  refine ⟨hbase, hunits, hN, fun j hj => ?_⟩
  obtain ⟨c0, -, -⟩ := hcs j hj
  have hw := hM.levels j (by rw [hN]; omega)
  rw [hunits] at hw
  exact BitVec.eq_of_toNat_eq (usizeAt_wordAt c0 hw).symm

/-- **The flags' count is the blocks'**: `n` flags of blocks of `2^b` leaves, the rows a block, is
`N / rows`. -/
theorem flags_count {N n b : Nat} {rows : List (List UInt8)} (hb : n * 2 ^ b = N) (hrows : rows.length = 2 ^ b) :
    N / rows.length = n := by
  rw [hrows, ← hb, Nat.mul_div_cancel _ (Nat.two_pow_pos b)]

/-! ## `absorb`'s return -/

section
variable [Kraken.Labels] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
  {m0 m' : MachineData}

/-- **`absorb`'s return represents the model's `absorb`**: memory that represents `st` at the entry (`RepMem`,
its nodes' buffer `np` and level `j`'s counters `ups[j]`) represents at the return the model's `absorb` of
the rows and, with `n` the flags' count `N / rows`, the flags of the blocks `done` and the block's. -/
theorem merkleRep_absorb {uptr : Nat → BitVec 64} {N cut : Nat} {d0 : DataMem} {n : Nat}
    (hpre : AbsorbPre rt S lanes σ0 st np up ups fp done first xs m0)
    (hpost : AbsorbPost rt S lanes σ0 st np up ups fp done first xs m0 m')
    (hrep : RepMem np uptr N cut d0 m0.dmem st) (huptr : ∀ j (hj : j < ups.length), uptr j = ups[j])
    (hn : st.numLeaves / (rowsOf st.leaves.rowBytes xs).length = n) :
    MerkleRep (reg m0 .rdi) np uptr N cut d0 n m'.dmem
      (st.absorb keccakF1600 first (rowsOf st.leaves.rowBytes xs))
      (fun g ↦ done g || g == first / (rowsOf st.leaves.rowBytes xs).length) := by
  obtain ⟨σ', ⟨f', n'⟩, -, -, -, -, hB', hF', hso, -, hsome, hcnt, hgrow⟩ := hpost
  obtain ⟨hN', -, hc', -⟩ := Builder.absorb_fields (π := keccakF1600) st first (rowsOf st.leaves.rowBytes xs)
  generalize st.absorb keccakF1600 first (rowsOf st.leaves.rowBytes xs) = st' at hB' hF' hso hgrow hN' hc' ⊢
  generalize hdone : (fun g ↦ done g || g == first / (rowsOf st.leaves.rowBytes xs).length) = done' at hF' ⊢
  dsimp only at hcnt
  -- the block's flag is one of the flags
  have hblk : first / (rowsOf st.leaves.rowBytes xs).length < n' := by
    obtain ⟨-, b, -, -, -, hbeyond, -⟩ := hF'
    refine Nat.lt_of_not_le fun hle => ?_
    have := hbeyond _ hle
    rw [← hdone] at this
    simp at this
  obtain ⟨-, ⟨K, hK, hK62⟩, -, -, -, -, -, -, -, -, -, -, hnodes, -, -, hlen, hcs, w304, u288, u296, -⟩ := hB'
  have hNK : st.numLeaves = 2 ^ K := by rw [← hN']; exact hK
  obtain rfl : N = st.numLeaves := hrep.numLeaves_eq.symm
  obtain rfl : cut = st.cut := hrep.cut_eq.symm
  have hOnce : OnceDone (reg m0 .rdi) m'.dmem := w304.2
  have hlen' : flagsLen (reg m0 .rdi) m'.dmem = n := (usizeAt_wordOf u296).trans (hcnt.trans hn)
  have hptr : flagsPtr (reg m0 .rdi) m'.dmem = f' := by
    unfold flagsPtr; rw [show mbFlagsPtr = 288 from rfl, usizeAt_wordOf u288, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  refine ⟨⟨hN', hc', fun j i hin k hk => ?_, fun j u hin k hk => ?_⟩,
    fun _ => ⟨hlen', fun g hg => ?_⟩, fun hno => absurd hOnce hno⟩
  · -- a node from the cut up
    obtain ⟨hcj, hjl, hiw⟩ := hin
    have hjK : j ≤ K := by rw [hNK, Nat.log2_two_pow] at hjl; exact hjl
    have hiK : i < 2 ^ (K - j) := by rw [hNK, shift_pow hjK] at hiw; exact hiw
    rw [nodeAddr_eq np hcj]
    generalize hidx : flatStart st.numLeaves j - flatStart st.numLeaves st.cut + i = idx
    rcases hv : st'.nodes j i with _ | v
    · -- unwritten: not written before either, and its slot left alone
      have hv0 : st.nodes j i = none := by
        rcases h0 : st.nodes j i with _ | v0
        · rfl
        · have := hgrow j i (by rw [Builder.Written, h0]; rfl)
          rw [Builder.Written, hv] at this; cases this
      have hr := hrep.nodes_eq j i ⟨hcj, hjl, hiw⟩ k hk
      rw [hv0, nodeAddr_eq np hcj, hidx] at hr
      dsimp only at hr ⊢
      rw [← hr]
      obtain ⟨b1, b2⟩ := slot_bounds (K := K) (c := st.cut) hcj hjK hiK
      rw [← hNK, hidx] at b1 b2
      have hL : (2 * st.numLeaves) >>> st.cut - 1 = 2 ^ (K + 1 - st.cut) - 1 := by
        rw [hNK, show 2 * 2 ^ K = 2 ^ (K + 1) by rw [Nat.pow_succ]; omega, shift_pow (by omega)]
      have hpos : 0 < 2 ^ (K - j) := Nat.two_pow_pos _
      obtain ⟨hout, hnwO, hO, hapO, -, hapC⟩ := out_facts hpre (o := idx) (n := 1) (by decide) (by rw [hL]; omega)
      have hin : InRange (np + BitVec.ofNat 64 (32 * idx)) (32 * 1) (off np (32 * idx) + BitVec.ofNat 64 k) :=
        inRange_add (by omega) (by omega)
      obtain ⟨hxa, hxn, hown, hmap, hscr⟩ := hO _ hin
      refine hso _ fun hR => ?_
      rcases hR with h1 | h1 | h1 | h1 | h1 | ⟨f, nf, hf, he⟩
      · exact hown h1
      · exact hscr (scratchRet_of_scratch h1)
      · rw [Option.isNone_iff_eq_none.mp h1] at hmap; cases hmap
      · rcases h1 with ⟨j', i', hcj', hjl', hiw', hs', hin'⟩ | ⟨r, hr', hin'⟩
        · -- another written node's slot: the same node
          rw [hc'] at hcj' hin'
          rw [hN'] at hjl' hin'
          simp only [Builder.width, hN'] at hiw'
          have hjK' : j' ≤ K := by rw [hNK, Nat.log2_two_pow] at hjl'; exact hjl'
          have hiK' : i' < 2 ^ (K - j') := by rw [hNK, shift_pow hjK'] at hiw'; exact hiw'
          obtain ⟨b1', b2'⟩ := slot_bounds (K := K) (c := st.cut) hcj' hjK' hiK'
          rw [← hNK] at b1' b2'
          generalize hidx' : flatStart st.numLeaves j' - flatStart st.numLeaves st.cut + i' = idx' at b1' b2' hin'
          have hnwN := (apre_b hpre).2.2.2.2.2.2.2.2.2.2.1
          unfold NoWrap at hnwN hnwO
          rw [hL] at hnwN
          unfold off at hin'
          rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
            show np + BitVec.ofNat 64 (32 * idx) + BitVec.ofNat 64 k = np + BitVec.ofNat 64 (32 * idx + k) by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add], toNat_add_ofNat _ _ (by omega)] at hin'
          have heq : idx = idx' := by omega
          rw [← hidx, ← hidx', hNK] at heq
          obtain ⟨rfl, rfl⟩ := slot_inj hcj hjK hiK hcj' hjK' hiK' heq
          rw [hv] at hs'; cases hs'
        · -- the counters
          rw [builderRegions_congr _ _ _ _ _ hN' hc'] at hr'
          have hnr := (aRs_off hpre (mem_aRs_of_tail (xs := xs)
            (mem_tail_of_none (fp := fp) (List.mem_of_mem_tail hr')))).1.1
          obtain ⟨t, ht, he⟩ := addr_of_range ((inRange_iff hnr).mp hin').1 ((inRange_iff hnr).mp hin').2
          exact not_inRange_of_apart hnr hnwO (apart_symm (hapC r hr')) ht (he ▸ hin)
      · -- the builder's `OnceLock`
        have hnwP := (aRs_off hpre (r := (reg m0 .rdi, builderBytes)) (by simp [aRs, builderRegions])).1.1
        exact not_inRange_of_apart hnwO hnwP hapO (show k < 32 * 1 by omega)
          (inRange_mono hnwP (show 288 + 24 ≤ builderBytes by decide) h1)
      · -- a flag
        obtain ⟨-, rfl⟩ := Prod.mk.inj (hsome _ hf)
        exact xn_not_fp hpre hf hblk (he ▸ hxn)
    · -- written: in its slot
      have hb := hnodes j i v (by rw [hc']; exact hcj) (by rw [hN']; exact hjl)
        (by simp only [Builder.width, hN']; exact hiw) hv
      rw [hN', hc', hidx] at hb
      dsimp only
      rw [hb k (by rw [length_digestBytes]; exact hk), site_digestBytes v hk,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [length_digestBytes]; exact hk),
        Option.getD_some]
  · -- a unit's counter
    obtain ⟨hjl, hu⟩ := hin
    have hj : j < ups.length := by rw [hlen, hN']; omega
    obtain ⟨-, -, cu⟩ := hcs j hj
    have hu' : u < unitCount st' j := by
      simp only [Contract.Commit.Merkle.unitCount, Builder.width, hN', show unitNodes = unitSize from rfl]; exact hu
    have := usizeAt_byte (cu u hu') hk
    unfold unitAddr
    rw [huptr j hj]
    exact this
  · -- a flag
    obtain ⟨-, b, -, -, hbytes, -, -⟩ := hF'
    rw [hptr]
    exact hbytes g (by rw [hcnt, hn]; exact hg)

end

/-! ## The Merkle sink -/

/-- **The sink's effect is an `absorb` call's**: from memory `d` that represents a builder `st` and the
blocks `done`, a call on a block the sink may take is `absorb` of the builder at `p` (its nodes' buffer `base`,
level `j`'s counters `uptr j`, rows of `R` bytes, the block `2^b` rows, `n` flags), returning `eff first xs d`. -/
def EffAbsorbs [Kraken.Labels] (rt : Runtime) (S lanes : Nat) (p base : BitVec 64) (uptr : Nat → BitVec 64)
    (N cut : Nat) (d0 : DataMem) (n R b : Nat) (j : SinkJob) : Prop :=
  ∀ d st done first xs, j.Inv d → ¬ j.Done d first → j.Fits b first xs.length d →
    MerkleRep p base uptr N cut d0 n d st done →
    st.leaves.rowBytes = R ∧ (rowsOf R xs).length = 2 ^ b ∧ st.numLeaves / 2 ^ b = n ∧
      ∃ σ up ups fp m m', m.dmem = d ∧ reg m .rdi = p ∧ (∀ j (hj : j < ups.length), uptr j = ups[j]) ∧
        AbsorbPre rt S lanes σ st base up ups fp done first xs m ∧
        AbsorbPost rt S lanes σ st base up ups fp done first xs m m' ∧ m'.dmem = j.eff first xs d

/-- **The Merkle sink absorbs** when its effect is an `absorb` call's. -/
theorem sinkAbsorbs_merkle [Kraken.Labels] {rt : Runtime} {S lanes : Nat} {p base : BitVec 64}
    {uptr : Nat → BitVec 64} {N cut : Nat} {d0 : DataMem} {n R b : Nat} {j : SinkJob}
    (h : EffAbsorbs rt S lanes p base uptr N cut d0 n R b j) (blk : Nat → List K) :
    SinkAbsorbs keccakF1600 j (MerkleRep p base uptr N cut d0 n) b (rowsOf R) blk := by
  intro d st done first hI hD hF hR
  generalize blk first = xs at hF ⊢
  obtain ⟨hrb, hlen, hn, σ, up, ups, fp, m, m', rfl, rfl, huptr, hpre, hpost, he⟩ := h d st done first xs hI hD hF hR
  rw [← he, ← hrb, ← hlen]
  subst hrb
  exact merkleRep_absorb hpre hpost hR.1 huptr (by rw [hlen]; exact hn)

end

#guard_axioms merkleRep_absorb
#guard_axioms sinkAbsorbs_merkle
#guard_axioms merkleAt_builderAt

end ProverAsm.Commit.X64.Absorb
