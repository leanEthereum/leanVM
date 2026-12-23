module

public import ProverAsm.Commit.X64.Keep.SinkSteps
public import ProverAsm.Commit.X64.Keep.SegStart
public import ProverAsm.Commit.X64.Keep.Hashed
public import ProverAsm.Commit.X64.Absorb.AExit
public import ProverAsm.Commit.X64.Keep.CompleteRep
public import ProverAsm.Contract.Commit.MerkleComposes

/-!
# From `absorb`'s return to the Merkle sink's postcondition

A sink call that runs `absorb` to its return, on the sequential route, ends in the sink's postcondition
(`SinkCallPost`) of the Merkle job's effect (`merkleEff`, the model's flags at `a`):

- `grows_absorbSt`: the model's `absorb` of a block, safe (`Absorb.HashedOk`), keeps every written node;
- `repMem_ret`: at the return, memory represents the model's builder after the block, from the start memory
  of the entry's representation: a node it holds is in its slot, one it does not was not written at the entry
  and keeps its bytes;
- `merkle_post_of_ret`: the sink's postcondition.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
  ProverAsm.Statement.Keccak
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn absorbSt hashedSt HashedOk site_digestBytes usizeAt_byte
  nodeAddr_eq slot_inj)
open ProverAsm.Commit.X64.Finish (length_digestBytes)
open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-! ## The model keeps every written node -/

/-- **The block's hashed builder keeps every written node**: the block's `2^c` leaves from `first`, a multiple
of `2^c`, hashed, and in a cut tree (`cut ≤ c`, `cut ≤ 8`) each chunk climbed to the cut (`scratch_written`). -/
theorem grows_hashedSt {st : Builder} {first : Nat} {xs : List K} {c : Nat}
    (hrows : (rowsOf st.leaves.rowBytes xs).length = 2 ^ c) (hal : 2 ^ c ∣ first) (hcc : st.cut ≤ c)
    (hc8 : st.cut ≤ 8) : Grows st (hashedSt st first xs) := by
  obtain ⟨hh1, hh2⟩ := hashLeaves_written (π := keccakF1600) st first (rowsOf st.leaves.rowBytes xs)
  unfold hashedSt
  dsimp only
  split
  · exact hh1
  · rw [hrows, min_scratch] at *
    have hqc : min c 8 ≤ c := Nat.min_le_left _ _
    have hsc := scratch_written (π := keccakF1600) st.cut (min c 8) first (by omega)
      (Nat.dvd_trans (Nat.pow_dvd_pow 2 hqc) hal) (List.range (2 ^ c / 2 ^ min c 8))
      (st.hashLeaves keccakF1600 first (rowsOf st.leaves.rowBytes xs)) (by rw [hashLeaves_cut])
      (fun k' hk' i h1 h2 ↦ by
        rw [List.mem_range, Nat.pow_div hqc (by decide)] at hk'
        refine hh2 i (Nat.le_trans (Nat.le_add_right _ _) h1) (Nat.lt_of_lt_of_le h2 ?_)
        have : (k' + 1) * 2 ^ min c 8 ≤ 2 ^ c :=
          calc (k' + 1) * 2 ^ min c 8 ≤ 2 ^ (c - min c 8) * 2 ^ min c 8 := Nat.mul_le_mul_right _ hk'
            _ = 2 ^ c := by rw [← Nat.pow_add]; congr 1; omega
        rw [Nat.succ_mul] at this
        rw [hrows]
        omega)
    exact hh1.trans hsc.1

/-- **The model's `absorb` of a safe block keeps every written node** (`grows_hashedSt`, `absorb_hashed`). -/
theorem grows_absorbSt {st : Builder} {first : Nat} {xs : List K} {c : Nat} (hC : HashedOk st first xs)
    (hrows : (rowsOf st.leaves.rowBytes xs).length = 2 ^ c) (hal : 2 ^ c ∣ first) (hcc : st.cut ≤ c)
    (hc8 : st.cut ≤ 8) : Grows st (absorbSt st first xs) := by
  show Grows st (st.absorb keccakF1600 first (rowsOf st.leaves.rowBytes xs))
  rw [Absorb.absorb_hashed]
  exact (grows_hashedSt hrows hal hcc hc8).trans hC.1

/-! ## Memory at the return represents the model's builder -/

section
variable [Kraken.Labels] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
  {m0 : MachineData}

/-- A byte of a node's slot from the cut up is in the nodes' buffer. -/
theorem slot_buf (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {j i t : Nat}
    (hcj : st.cut ≤ j) (hjl : j ≤ Nat.log2 st.numLeaves) (hi : i < st.numLeaves >>> j) (ht : t < 32) :
    InRange np (32 * ((2 * st.numLeaves) >>> st.cut - 1))
      (off np (32 * (flatStart st.numLeaves j - flatStart st.numLeaves st.cut + i)) + BitVec.ofNat 64 t) ∧
    (off np (32 * (flatStart st.numLeaves j - flatStart st.numLeaves st.cut + i)) + BitVec.ofNat 64 t).toNat =
      np.toNat + 32 * (flatStart st.numLeaves j - flatStart st.numLeaves st.cut + i) + t := by
  obtain ⟨-, ⟨K, hK, -⟩, -, -, -, -, -, -, -, -, hnwN, -⟩ := Absorb.apre_b h
  have hjK : j ≤ K := by rw [hK, Nat.log2_two_pow] at hjl; exact hjl
  have hsl := Absorb.slot_lt (k := K) (c := st.cut) hcj hjK (by rw [← hK]; exact hi)
  rw [← hK] at hsl
  unfold NoWrap at hnwN
  have e : (off np (32 * (flatStart st.numLeaves j - flatStart st.numLeaves st.cut + i)) +
      BitVec.ofNat 64 t).toNat = np.toNat + 32 * (flatStart st.numLeaves j - flatStart st.numLeaves st.cut + i) + t := by
    simp only [off]
    rw [MerkleInst.toNat_add_ofNat (by rw [MerkleInst.toNat_add_ofNat (by omega)]; omega),
      MerkleInst.toNat_add_ofNat (by omega)]
  refine ⟨?_, e⟩
  unfold InRange
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, e]; omega), e]
  omega

/-- **Memory at `absorb`'s return represents the model's builder** `st'` (the entry's leaves' count and cut,
every node the entry's `st` wrote still written), from the start memory `d0` of the entry's representation: a
node `st'` holds is in its slot (`BuilderAt`), one it does not was not written at the entry and keeps its bytes
(`hY`: the nodes' and counters' bytes outside the slots `st'` writes are the entry's), its counters `st'`'s. -/
theorem repMem_ret (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {uptr : Nat → BitVec 64}
    {d0 : DataMem} (hR : RepMem np uptr st.numLeaves st.cut d0 m0.dmem st)
    (huptr : ∀ j (hj : j < ups.length), uptr j = ups[j]) {st' : Builder}
    (hN : st'.numLeaves = st.numLeaves) (hc : st'.cut = st.cut) (hg : Grows st st') {d : DataMem}
    {fl : BitVec 64 × Nat} (hB : BuilderAt d (reg m0 .rdi) lanes st' np up ups (some fl))
    (hY : ∀ a, Xn m0 st np up ups a → (m0.dmem.get? a).isSome →
      ¬ BuilderWrites (reg m0 .rdi) np up ups st' a → d.get? a = m0.dmem.get? a) :
    RepMem np uptr st.numLeaves st.cut d0 d st' := by
  obtain ⟨-, ⟨K, hK, -⟩, -, -, -, -, -, -, -, -, hnwN, hmN, -, -, -, hlen0, -⟩ := Absorb.apre_b h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hnodes, -, -, hlen, hlev, -⟩ := hB
  have hlog : Nat.log2 st.numLeaves = K := by rw [hK, Nat.log2_two_pow]
  have hpw := List.pairwise_append.mp (Absorb.apre_regions h).2 |>.1
  have hregs := (Absorb.apre_regions h).1
  refine ⟨hN, hc, fun j i hin k hk ↦ ?_, fun j u hin k hk ↦ ?_⟩
  · obtain ⟨hcj, hjl, hiw⟩ := hin
    rw [nodeAddr_eq np hcj]
    rcases hv : st'.nodes j i with _ | v
    · -- unwritten: not written at the entry either, and its slot kept
      have hv0 : st.nodes j i = none := by
        rcases h0 : st.nodes j i with _ | v0
        · rfl
        · have := hg j i (by show (st.nodes j i).isSome; rw [h0]; rfl)
          change (st'.nodes j i).isSome = true at this
          rw [hv] at this; cases this
      have hr := hR.nodes_eq j i ⟨hcj, hjl, hiw⟩ k hk
      rw [hv0, nodeAddr_eq np hcj] at hr
      dsimp only at hr ⊢
      rw [← hr]
      obtain ⟨hbuf, ha⟩ := slot_buf h hcj hjl hiw hk
      have hxn : Xn m0 st np up ups
          (off np (32 * (flatStart st.numLeaves j - flatStart st.numLeaves st.cut + i)) + BitVec.ofNat 64 k) :=
        ⟨(np, 32 * ((2 * st.numLeaves) >>> st.cut - 1)), by simp [builderRegions], hbuf⟩
      have hsome : (m0.dmem.get? (off np (32 * (flatStart st.numLeaves j - flatStart st.numLeaves st.cut + i)) +
          BitVec.ofNat 64 k)).isSome := by
        obtain ⟨t, ht, he⟩ := InRange.exists hbuf
        have := hmN t ht
        rwa [← he] at this
      refine hY _ hxn hsome fun hw ↦ ?_
      rcases hw with ⟨j', i', hc', hj', hi', hs', hr'⟩ | ⟨r, hr, hin⟩
      · -- another written node's slot: the same node
        simp only [Builder.width, hN, hc] at hc' hj' hi' hr'
        obtain ⟨-, ha'⟩ := slot_buf h hc' hj' hi' (t := 0) (by decide)
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at ha'
        have hsl' := Absorb.slot_lt (k := K) (c := st.cut) hc' (hlog ▸ hj') (by rw [← hK]; exact hi')
        rw [← hK] at hsl'
        unfold NoWrap at hnwN
        rw [inRange_iff (by rw [ha']; omega), ha, ha'] at hr'
        have heq : flatStart (2 ^ K) j - flatStart (2 ^ K) st.cut + i =
            flatStart (2 ^ K) j' - flatStart (2 ^ K) st.cut + i' := by rw [← hK]; omega
        have hw2 : ∀ {j i : Nat}, j ≤ K → i < st.numLeaves >>> j → i < 2 ^ (K - j) := fun hj hi ↦ by
          rwa [hK, Nat.shiftRight_eq_div_pow, Nat.pow_div hj (by decide)] at hi
        obtain ⟨rfl, rfl⟩ := slot_inj hcj (hlog ▸ hjl) (hw2 (hlog ▸ hjl) hiw)
          hc' (hlog ▸ hj') (hw2 (hlog ▸ hj') hi') heq
        rw [hv] at hs'; cases hs'
      · -- a counters' region: apart from the nodes' buffer
        rw [Absorb.builderRegions_congr _ _ _ _ _ hN hc] at hr
        have hr2 : r ∈ (builderRegions (reg m0 .rdi) np up ups fp st).tail.tail := by
          simp only [builderRegions, Option.toList, List.cons_append, List.tail_cons, List.append_nil,
            List.mem_cons, List.mem_append] at hr ⊢
          rcases fp with _ | f <;> simp only [List.mem_nil_iff, or_false, List.mem_singleton] <;> tauto
        have hap : Apart np (32 * ((2 * st.numLeaves) >>> st.cut - 1)) r.1 r.2 := by
          simp only [Absorb.aRs, builderRegions] at hpw hr2
          obtain ⟨-, hpw⟩ := List.pairwise_cons.mp hpw
          obtain ⟨-, hpw⟩ := List.pairwise_cons.mp hpw
          exact (List.pairwise_cons.mp hpw).1 r hr2
        have hnwr : NoWrap r.1 r.2 := (hregs r (List.mem_append_left _ (List.mem_cons_of_mem _
          (List.mem_of_mem_tail (List.mem_of_mem_tail hr2))))).1.1
        exact not_inRange_of_apart' hap hnwN hnwr hbuf hin
    · -- written: in its slot
      have hb := hnodes j i v (hc ▸ hcj) (hN ▸ hjl) (by simp only [Builder.width, hN]; exact hiw) hv
      rw [hN, hc] at hb
      dsimp only
      rw [hb k (by rw [length_digestBytes]; exact hk), site_digestBytes v hk, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [length_digestBytes]; exact hk), Option.getD_some]
  · -- a unit's counter
    obtain ⟨hjl, hu⟩ := hin
    have hj : j < ups.length := by rw [hlen0]; omega
    have hcnt : Contract.Commit.Merkle.unitCount st' j = (st.numLeaves >>> j + unitSize - 1) / unitSize := by
      simp only [Contract.Commit.Merkle.unitCount, Builder.width, hN, show unitNodes = unitSize from rfl]
    have hU := (hlev j hj).2.2 u (by rw [hcnt]; exact hu)
    unfold unitAddr
    rw [huptr j hj]
    exact usizeAt_byte hU hk

/-- A byte of a level's counters (`ups[j]`'s `unitCount` words) is a counter of the builder. -/
theorem inBuilder_of_level (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0)
    {uptr : Nat → BitVec 64} (huptr : ∀ j (hj : j < ups.length), uptr j = ups[j]) {j : Nat}
    (hj : j < ups.length) {q : BitVec 64} (hq : InRange (ups.getD j 0) (8 * Contract.Commit.Merkle.unitCount st j) q) :
    InBuilder np uptr st.numLeaves st.cut q := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlen0, -⟩ := Absorb.apre_b h
  have hr : (ups.getD j 0, 8 * Contract.Commit.Merkle.unitCount st j) ∈ Absorb.aRs m0 st np up ups fp xs := by
    simp only [Absorb.aRs, builderRegions, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_range]
    exact .inr (.inr (.inr (.inr (.inl ⟨j, hj, rfl⟩))))
  have hnw : NoWrap (ups.getD j 0) (8 * Contract.Commit.Merkle.unitCount st j) :=
    ((Absorb.apre_regions h).1 _ (List.mem_append_left _ hr)).1.1
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at hq
  have hg : ups.getD j 0 = ups[j] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  refine .inr ⟨j, (q.toNat - (ups.getD j 0).toNat) / 8, ⟨by omega, ?_⟩, ?_⟩
  · have e : Contract.Commit.Merkle.unitCount st j = (st.numLeaves >>> j + unitSize - 1) / unitSize := by
      simp only [Contract.Commit.Merkle.unitCount, Builder.width, show unitNodes = unitSize from rfl]
    rw [← e]; omega
  · unfold unitAddr
    rw [huptr j hj, ← hg, inRange_iff (by rw [MerkleInst.toNat_add_ofNat (by omega)]; omega),
      MerkleInst.toNat_add_ofNat (by omega)]
    omega

omit [Kraken.Labels] in
/-- A byte of a node's slot from the cut up (`NodeSlots`) is a node of the builder. -/
theorem inBuilder_of_nodeSlots {st' : Builder} {uptr : Nat → BitVec 64} {q : BitVec 64}
    (hq : NodeSlots np st' q) : InBuilder np uptr st'.numLeaves st'.cut q := by
  obtain ⟨j, i, hc, hj, hi, -, hr⟩ := hq
  exact .inl ⟨j, i, ⟨hc, hj, hi⟩, by rw [nodeAddr_eq np hc]; exact hr⟩

end

/-! ## The return, with the model -/

/-- **`absorb`'s return, with the model**, a sequential call from its entry `m0` (`absorb_exit_m`): at the return
address, RSP `8` above, the direction flag clear; memory as at `m0` but the runtime's memory, the stack, the
builder's `OnceLock` but its padding (its first `20` bytes), its buffers and what was not data memory, and of the
nodes and counters only the bytes the model's `absorb` may write (`BuilderWrites`); the runtime in `absorb`'s
`RtPost`, given nothing, its live blocks kept, the one new live block the flags' if they were not allocated; the
builder the model's `absorb` of the block, its flags at `fl` the blocks done and the block's, one per block of the
block's size. -/
def AbsorbRetM [Kraken.Labels] (rt : Runtime) (S lanes : Nat) (σ0 : RtState) (st : Builder) (np up : BitVec 64)
    (ups : List (BitVec 64)) (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) (first : Nat) (xs : List K)
    (m0 : MachineData) (s : MachineState) : Prop :=
  s.pc = retOf m0 ∧ rspOf s.data = rspOf m0 + 8#64 ∧ s.data.df = false ∧
    SameOutside m0.dmem s.data.dmem (fun q => σ0.own q ∨ scratch m0 S q ∨ InRange (off (reg m0 .rdi) 288) 20 q ∨
      Xa m0 st np up ups fp q ∨ (m0.dmem.get? q).isNone) ∧
    (∀ a, Xn m0 st np up ups a → (m0.dmem.get? a).isSome →
      ¬ BuilderWrites (reg m0 .rdi) np up ups (absorbSt st first xs) a → s.data.dmem.get? a = m0.dmem.get? a) ∧
    ∃ σ fl, RtPost rt S σ0 σ (InRegions (builderRegions (reg m0 .rdi) np up ups fp st)) m0 s.data ∧
      NoGift σ0 σ m0 ∧ KeepsLive σ0 σ ∧ (∀ b ∈ σ.live, b ∈ σ0.live ∨ (fp = none ∧ b = fl)) ∧
      (fp = none → Fresh S σ0 σ m0 s.data fl.1 fl.2) ∧ (∀ f, fp = some f → fl = f) ∧
      BuilderAt s.data.dmem (reg m0 .rdi) lanes (absorbSt st first xs) np up ups (some fl) ∧
      (∀ i < fl.2, s.data.dmem.get? (off fl.1 i) =
        some (if done i || i == first / (rowsOf st.leaves.rowBytes xs).length then 1 else 0)) ∧
      fl.2 = st.numLeaves / (rowsOf st.leaves.rowBytes xs).length

end

end ProverAsm.Commit.X64.Keep
