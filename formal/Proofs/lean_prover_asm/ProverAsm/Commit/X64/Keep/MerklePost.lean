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
block's size; the hole left alone since `m0` (`HoleKept`). -/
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
      fl.2 = st.numLeaves / (rowsOf st.leaves.rowBytes xs).length ∧ HoleKept m0 s.data

section
variable [Host] {k : Nat} {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
  {m0 : MachineData}

open ProverAsm.Commit.X64.Absorb (Shape Block PC cC fsz) in
/-- **`absorb`'s return, with the model**: from `cC`, the epilogue returns (`Absorb.absorb_exit_w`), the builder
the model's `absorb` of the block and the flags the blocks done and the block's, from `cC`'s state: no `FlagsAt`
or `Stage` of the entry's flags, which a sink call's representation does not give. -/
theorem absorb_exit_m (hp : Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code k)
    (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {s0 : MachineState}
    (hA : ProverAsm.Commit.X64.Finish.AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cC
      (PC rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g s0) :
    Eventually (step1 Host.exe) (AbsorbRetM rt S lanes σ0 st np up ups fp done first xs m0) s0 := by
  obtain ⟨-, h24f, -, hsh, hbl, hon, hkx, hB⟩ := hA.p
  obtain ⟨hpow, -, -, -, h24⟩ := id hbl
  obtain ⟨-, ⟨K, hK, -⟩, -⟩ := Absorb.apre_b h
  generalize hc : (g 25).toNat = c at hpow hon h24
  obtain ⟨hcK, -, -⟩ := Absorb.block_facts hbl hK hc
  have hlen : (rowsOf st.leaves.rowBytes xs).length = 2 ^ c := (Absorb.rows_length hsh).trans hpow
  have hblk : first / (rowsOf st.leaves.rowBytes xs).length = first >>> c := by
    rw [hlen, Nat.shiftRight_eq_div_pow]
  obtain ⟨_, ⟨f, nf⟩, _, _, hol0, _, hfl0, hnone, hsome, -⟩ := id hon
  have hnf : nf = st.numLeaves >>> c := by
    rw [← h24]
    rcases hfp : fp with _ | f0
    · exact (hnone hfp).1
    · have := h24f f0 hfp
      rw [← hsome f0 hfp] at this
      exact this
  obtain ⟨hf1, -, hf3, -⟩ := Builder.absorb_fields (π := keccakF1600) st first (rowsOf st.leaves.rowBytes xs)
  refine (Absorb.absorb_exit_w hp h hS hA).mono fun s ⟨hpc', hrsp', hdf', hso, hk1, hfr, σ, fl, hol, hpost, hng, hkl,
    hfresh, hsome', hhk⟩ => ?_
  obtain rfl : fl = (f, nf) := Absorb.onceLockAt_some_unique hol hol0
  refine ⟨hpc', hrsp', hdf', hfr, fun a ha hm ha' => ?_, σ, (f, nf), hpost, hng, hkl.1, hkl.2, hfresh, hsome',
    Absorb.builderAt_of_same h hf1 hf3 (hB _ hol0) hol0 hso hk1, fun i hi => ?_, ?_, hhk⟩
  · exact (hso a (Absorb.xa_off h (Absorb.xn_xa ha))).trans (hkx a ha hm ha')
  · obtain ⟨-, -, hns, hv⟩ := hfl0 i hi
    rw [hso _ hns, hv, hblk]
  · show nf = _
    rw [hnf, hlen, Nat.shiftRight_eq_div_pow]

end

/-! ## The sink's postcondition -/

section
variable {cx : Ctx} {p np up : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
  {Arena Free : BitVec 64 → Prop} {d0 : DataMem} {x : Conf}

/-- **A block of a represented configuration is done exactly when its task is past its first step**, read from
the flags (`flagsDone`). -/
theorem flagsDone_iff (hL : Layout p np uptr N cut Arena Free) {d : DataMem} {f0 : Nat} {ls : Claim → MLoc}
    (hR : Rep cx p np uptr N cut d0 Arena Free f0 (d, ls) x) {g : Nat} (hg : g < cx.G0) :
    flagsDone p d g = true ↔ ¬ AtStart (x.2 g) := by
  by_cases ho : OnceDone p d
  · have hlen : flagsLen p d = cx.G0 := (len_word hL.hdr hR ((onceDone_iff hL.hdr hR).mp ho)).2
    have e := (hR.2.2.2.1 ho).2.2 g (by rw [hlen]; exact hg)
    by_cases hs : AtStart (x.2 g)
    · simp [OutFlags, hs] at e
      simp [flagsDone, flagByte, e, hs]
    · simp [OutFlags, hs] at e
      simp [flagsDone, flagByte, e, hs, ho, hlen, hg]
  · have hnb : ¬ Begun cx x.2 := fun hb ↦ ho ((onceDone_iff hL.hdr hR).mpr hb)
    simp only [flagsDone, ho, false_and, decide_false, Bool.false_eq_true, false_iff, not_not]
    exact Classical.byContradiction fun h ↦ hnb ⟨g, hg, h⟩

end

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {m : MachineData}

omit [Kraken.Labels] in
/-- A byte off the call's stack, none of the runtime's and data memory is none of the pool's frame. -/
theorem not_rtFrame {q : BitVec 64} (hs : ¬ scratchRet m S q) (ho : ¬ σ.own q) (hm : (m.dmem.get? q).isSome) :
    ¬ RtFrame S σ σ' 0 noLines noLines m q := by
  rintro (h | ⟨h | h | ⟨i, hi, -⟩, -⟩)
  · exact hs (by unfold scratch at h; unfold scratchRet InRange at *; omega)
  · exact ho h
  · rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  · exact absurd hi (Nat.not_lt_zero _)

end

/-- Memory that agrees on the nodes and counters represents what the other does. -/
theorem repMem_of_agree {base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {d0 a b : DataMem}
    {st : Builder} (h : RepMem base uptr N cut d0 a st) (hab : ∀ q, InBuilder base uptr N cut q → b.get? q = a.get? q) :
    RepMem base uptr N cut d0 b st :=
  ⟨h.numLeaves_eq, h.cut_eq, fun j i hin k hk ↦ by
    rw [hab _ (.inl ⟨j, i, hin, Runtime.inRange_add hk⟩)]; exact h.nodes_eq j i hin k hk,
   fun j u hin k hk ↦ by rw [hab _ (.inr ⟨j, u, hin, Runtime.inRange_add hk⟩)]; exact h.units_eq j u hin k hk⟩

section
variable [Kraken.Labels] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st st' : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
  {m0 : MachineData}

/-- **The counters' outer box keeps its bytes**: memory holding the entry's builder and memory holding a builder of
its leaves' count and cut agree on the box of the levels' slices (their pointers and counts). -/
theorem outerBox_eq (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {d : DataMem}
    {fl : Option (BitVec 64 × Nat)} (hN : st'.numLeaves = st.numLeaves)
    (hB : BuilderAt d (reg m0 .rdi) lanes st' np up ups fl) {q : BitVec 64} (hq : InRange up (16 * ups.length) q) :
    d.get? q = m0.dmem.get? q := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlev0, -⟩ := Absorb.apre_b h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlev, -⟩ := hB
  have hr : (up, 16 * ups.length) ∈ Absorb.aRs m0 st np up ups fp xs := by
    simp [Absorb.aRs, builderRegions]
  have hnw : NoWrap up (16 * ups.length) := ((Absorb.apre_regions h).1 _ (List.mem_append_left _ hr)).1.1
  unfold NoWrap at hnw
  obtain ⟨t, ht, rfl⟩ := InRange.exists hq
  have hj : t / 16 < ups.length := by omega
  have hcnt : Contract.Commit.Merkle.unitCount st' (t / 16) = Contract.Commit.Merkle.unitCount st (t / 16) := by
    simp only [Contract.Commit.Merkle.unitCount, Builder.width, hN]
  have e : ∀ o r, o + r = t → up + BitVec.ofNat 64 t = off up o + BitVec.ofNat 64 r := fun o r h ↦ by
    simp only [off]; rw [add_ofNat_add, h]
  by_cases h8 : t % 16 < 8
  · rw [e (16 * (t / 16)) (t % 16) (by omega), ProverAsm.Bus.X64.bytes_of_usizeAt (hlev _ hj).1 _ h8,
      ProverAsm.Bus.X64.bytes_of_usizeAt (hlev0 _ hj).1 _ h8]
  · rw [e (16 * (t / 16) + 8) (t % 16 - 8) (by omega),
      ProverAsm.Bus.X64.bytes_of_usizeAt (hlev _ hj).2.1 _ (by omega), hcnt,
      ProverAsm.Bus.X64.bytes_of_usizeAt (hlev0 _ hj).2.1 _ (by omega)]

end

section
variable [Host] {rt : Runtime} {S lanes : Nat} {sink : Sink} {cx : Ctx} {p np up : BitVec 64}
  {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher} {tabs : List (BitVec 64 × List UInt8)}
  {Arena Free : BitVec 64 → Prop} {a : BitVec 64} {wt : Nat} {blk : Nat → List K} {J : BitVec 64 → Prop}
  {σ : RtState} {k first : Nat} {xs : List K} {m m1 : MachineData} {s : MachineState} {ups : List (BitVec 64)}
  {d0 : DataMem} {x : Conf}

omit [Host] in
/-- **The Merkle heap after the flags are allocated**: with the `Once` word complete and the header's flags'
pointer and count those of `fl`, the heap is the one block `fl`. -/
theorem merkleHeap_of_once {p : BitVec 64} {d : DataMem} {fl : BitVec 64 × Nat} (hO : OnceDone p d)
    (hP : flagsPtr p d = fl.1) (hL : flagsLen p d = fl.2) : merkleHeap p d = [fl] := by
  unfold merkleHeap
  split
  · rw [hP, hL]
  · exact absurd hO ‹_›

/-- **From `absorb`'s return to the Merkle sink's postcondition** (`SinkCallPost` of the job's effect
`merkleEff`, the model's flags at `a`): a sink call from `m` whose memory represents `x` with its block `β` at
its first step (`hR`, `hβ`, `MerklePre`'s), tail-jumped to `absorb` at `m1` (`Sink.Tail`) in `AbsorbPreW` of `x`'s
builder, its block's rows `xs` (`hrows`), safe (`hg`), returns in `AbsorbRetM`; the job's bytes `J` hold the
builder's header, its nodes and counters and its buffers, and are data memory. The memory the sink leaves up to
`MerkleSame` outside the pool's frame is `m` on the frame and the return's memory off it (`patch`): both
represent the configuration with block `β` absorbed (`merkleSame_of_rep`), the machine's flags at `fl`, in
`Arena` as the call's `Fresh` bytes are, the model's at `a`. -/
theorem merkle_post_of_ret
    (hpre : Sink.SinkCallPre rt S sink (merkleJob p np up uptr N cut lh tabs Arena Free
      (merkleEff cx p np uptr N cut Arena a) (MerklePre cx p np uptr N cut Arena Free wt blk)) J (merkleHeap p)
      σ k first xs m)
    (ht : Sink.Tail m m1) (hp : reg m1 .rdi = p) (hL : Layout p np uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i))
    (hJ : ∀ q, InRange p mbBytes q ∨ InBuilder np uptr N cut q ∨ Xn m1 x.1 np up ups q → J q)
    (hJm : ∀ q, J q → (m.dmem.get? q).isSome)
    (hR : Rep cx p np uptr N cut d0 Arena Free 0 (m.dmem, canonLs x.2) x)
    (hβ : AtStart (x.2 (first / 2 ^ cx.sh.b))) (hdvd : 2 ^ cx.sh.b ∣ first) (hπ : cx.π = keccakF1600)
    (hrows : cx.rows (first / 2 ^ cx.sh.b) = rowsOf x.1.leaves.rowBytes xs)
    (hA : AbsorbPreW rt S lanes σ x.1 np up ups (flagsOf p m.dmem) (flagsDone p m.dmem) first xs m1)
    (huptr : ∀ j (hj : j < ups.length), uptr j = ups[j]) (hg : Grows x.1 (absorbSt x.1 first xs))
    (hret : AbsorbRetM rt S lanes σ x.1 np up ups (flagsOf p m.dmem) (flagsDone p m.dmem) first xs m1 s) :
    s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧
      Sink.SinkCallPost rt S σ (merkleJob p np up uptr N cut lh tabs Arena Free
        (merkleEff cx p np uptr N cut Arena a) (MerklePre cx p np uptr N cut Arena Free wt blk)) J (merkleHeap p)
        (merkleEff cx p np uptr N cut Arena a first xs m.dmem) m s.data := by
  obtain ⟨hpc, hrsp, hdf, hfr, hY, σ', fl, hpost, hng, hkl, hlv, hfresh, hsome, hB', hflv, hfl2, hhk⟩ := hret
  obtain ⟨hrt, -, -, -, -, hI, -, -, -, -, -, hsJ, hJo, hHl, -, -, -, -, -, hFr, -⟩ := hpre
  subst hp
  have hd1 : m1.dmem = m.dmem := ht.1
  have hrsp1 : rspOf m1 = rspOf m := Sink.rspOf_tail ht
  have hsr : ∀ q, scratchRet m1 S q ↔ scratchRet m S q := fun q ↦ by unfold scratchRet; rw [hrsp1]
  have hsc : ∀ q, scratch m1 S q → scratch m S q := fun q h ↦ by unfold scratch at h ⊢; rwa [← hrsp1]
  obtain ⟨B0, C, B, φ, hrun⟩ := hR.2.2.2.2.2
  have hN : x.1.numLeaves = N := hR.1.numLeaves_eq
  have hcut : x.1.cut = cut := hR.1.cut_eq
  obtain ⟨hf1, -, hf3, -⟩ := Builder.absorb_fields (π := keccakF1600) x.1 first (rowsOf x.1.leaves.rowBytes xs)
  have hlenr : (rowsOf x.1.leaves.rowBytes xs).length = 2 ^ cx.sh.b := by rw [← hrows]; exact cx.rows_len _
  have hβlt : first / 2 ^ cx.sh.b < cx.G0 := lt_of_atStart hR hβ
  have hG0 : x.1.numLeaves / (rowsOf x.1.leaves.rowBytes xs).length = cx.G0 := by
    rw [hlenr, hrun.inv.numLeaves, ← G0_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have hfl2' : fl.2 = cx.G0 := hfl2.trans hG0
  -- the call's `Fresh` bytes, the memory the runtime could hand out, are `Arena`
  have hRtA : ∀ q, σ.own q ∨ (m.dmem.get? q).isNone → Arena q := fun q h ↦ hFr q (h.elim .inl fun h ↦ .inr (.inl h))
  -- the job's bytes are none of the pool's frame
  have hJnf : ∀ q, J q → ¬ RtFrame S σ σ' 0 noLines noLines m q := fun q hq ↦
    not_rtFrame (fun hs ↦ hsJ q hs hq) (hJo q hq).1 (hJm q hq)
  have hhJ : ∀ i < mbBytes, J (reg m1 .rdi + BitVec.ofNat 64 i) := fun i hi ↦ hJ _ (.inl (Runtime.inRange_add hi))
  have hnwp : NoWrap (reg m1 .rdi) builderBytes :=
    (Absorb.aRs_off hA (r := (reg m1 .rdi, builderBytes)) (List.mem_cons_of_mem _ List.mem_cons_self)).1.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w0, u288, u296, -⟩ := id hB'
  -- the machine's flags: `fl`, in `Arena`, none of the frame
  have hflA : NoWrap fl.1 fl.2 ∧ ∀ i < fl.2, Arena (fl.1 + BitVec.ofNat 64 i) := by
    rcases hfo : flagsOf (reg m1 .rdi) m.dmem with _ | f
    · obtain ⟨⟨-, hnw, hb⟩, -, -⟩ := hfresh hfo
      refine ⟨hnw, fun i hi ↦ hRtA _ ?_⟩
      rcases (hb i hi).1 with h' | h' | h'
      · exact .inl h'
      · exact .inr (hd1 ▸ h')
      · exact h'.elim
    · obtain ⟨-, hfe, -, hnw, har⟩ := flags_of_rep hL hR (f := f) (by rw [hfo]; exact List.mem_singleton_self _)
      rw [hsome f hfo]
      exact ⟨hnw, har⟩
  -- the frame's bytes off the call's flags: off the stack, and of the fresh ones, live and new
  have hflNF : ∀ i < fl.2, ¬ RtFrame S σ σ' 0 noLines noLines m (fl.1 + BitVec.ofNat 64 i) := by
    intro i hi
    rcases hfo : flagsOf (reg m1 .rdi) m.dmem with _ | f
    · obtain ⟨⟨-, -, hb⟩, hl', hnl⟩ := hfresh hfo
      rintro (h' | ⟨-, h'⟩)
      · exact (hb i hi).2.2 ((hsr _).mpr (by unfold scratch at h'; unfold scratchRet InRange at *; omega))
      · exact h' ⟨fl, hl', .inl hnl, fun _ h ↦ absurd h (Nat.not_lt_zero _), Runtime.inRange_add hi⟩
    · have hmem : fl ∈ (flagsOf (reg m1 .rdi) m.dmem).toList := by rw [hfo, hsome f hfo]; exact List.mem_singleton_self _
      obtain ⟨ho, hfe, -, -, -⟩ := flags_of_rep hL hR hmem
      have hX : Xa m1 x.1 np up ups (flagsOf (reg m1 .rdi) m.dmem) (fl.1 + BitVec.ofNat 64 i) :=
        ⟨fl, by rw [Absorb.builderRegions_tail]; exact List.mem_append_right _ hmem, Runtime.inRange_add hi⟩
      have hlive : fl ∈ σ.live := hHl _ (mem_merkleHeap_iff.mpr ⟨ho, hfe⟩)
      refine not_rtFrame (fun hs ↦ Absorb.xa_off hA hX ((hsr _).mpr hs)) (hrt.2.2.1.1 _ hlive i hi) ?_
      exact (hrt.2.2.1.2.2 _ hlive).1 i hi
  -- the machine's header after the call: the `Once` word `0`, the flags at `fl`
  have hPs : flagsPtr (reg m1 .rdi) s.data.dmem = fl.1 := by
    show BitVec.ofNat 64 (wordOf _ (off (reg m1 .rdi) 288) 8) = _
    rw [wordOf_of_usizeAt u288, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hLs : flagsLen (reg m1 .rdi) s.data.dmem = fl.2 := wordOf_of_usizeAt u296
  have hOs : OnceDone (reg m1 .rdi) s.data.dmem := w0.2
  have hHs : merkleHeap (reg m1 .rdi) s.data.dmem = [fl] := merkleHeap_of_once hOs hPs hLs
  -- the memory the sink leaves: `m` on the frame, the return's off it
  let Fr := RtFrame S σ σ' 0 noLines noLines m
  let d := patch s.data.dmem m.dmem Fr
  have hdo : ∀ q, ¬ Fr q → d.get? q = s.data.dmem.get? q := fun q h ↦ by
    show (patch _ _ _).get? q = _; rw [get?_patch, ite_eq_right h]
  have hdi : ∀ q, Fr q → d.get? q = m.dmem.get? q := fun q h ↦ by
    show (patch _ _ _).get? q = _; rw [get?_patch, ite_eq_left h]
  have hdh : ∀ i < mbBytes, d.get? (reg m1 .rdi + BitVec.ofNat 64 i) = s.data.dmem.get? (reg m1 .rdi + BitVec.ofNat 64 i) :=
    fun i hi ↦ hdo _ (hJnf _ (hhJ i hi))
  -- the model's effect: block `β` absorbed
  have hRe := eff_rep hL hfa hR hβ
  have hX1 : absorbAll cx.π cx.sh.b cx.rows [first / 2 ^ cx.sh.b] x.1 = absorbSt x.1 first xs := by
    show x.1.absorb cx.π (first / 2 ^ cx.sh.b * 2 ^ cx.sh.b) (cx.rows (first / 2 ^ cx.sh.b)) = _
    rw [hπ, Nat.div_mul_cancel hdvd, hrows]
  have hbeg : Begun cx (fun t ↦ if t ∈ [first / 2 ^ cx.sh.b] then AbsorbPc.done else x.2 t) :=
    ⟨_, hβlt, by simp [AtStart]⟩
  -- the return's memory represents block `β` absorbed
  have hRM : RepMem np uptr N cut d0 s.data.dmem (absorbSt x.1 first xs) := by
    have h0 : RepMem np uptr x.1.numLeaves x.1.cut d0 m1.dmem x.1 := by rw [hN, hcut, hd1]; exact hR.1
    have := repMem_ret hA h0 huptr hf1 hf3 hg hB' hY
    rwa [hN, hcut] at this
  have hRd : Rep cx (reg m1 .rdi) np uptr N cut d0 Arena Free 0
      (d, canonLs (fun t ↦ if t ∈ [first / 2 ^ cx.sh.b] then AbsorbPc.done else x.2 t))
      (absorbAll cx.π cx.sh.b cx.rows [first / 2 ^ cx.sh.b] x.1,
        fun t ↦ if t ∈ [first / 2 ^ cx.sh.b] then AbsorbPc.done else x.2 t) := by
    refine ⟨?_, fun q hb ha hf hpw ↦ ?_, fun i hi ↦ ?_, fun ho ↦ ?_, hRe.2.2.2.2.1, hRe.2.2.2.2.2⟩
    · rw [hX1]
      exact repMem_of_agree hRM fun q hq ↦ hdo q (hJnf q (hJ q (.inr (.inl hq))))
    · change d.get? q = _
      have hme := hR.2.1 q hb ha hf hpw
      have hee := hRe.2.1 q hb ha hf hpw
      by_cases hF : MerkleInst.F (reg m1 .rdi) q
      · -- the flags' count and the `Once` word: the block's begun, in both
        obtain ⟨t, ht, rfl⟩ := InRange.exists hF
        have hqe : reg m1 .rdi + BitVec.ofNat 64 mbFlagsLen + BitVec.ofNat 64 t =
            reg m1 .rdi + BitVec.ofNat 64 (296 + t) := add_ofNat_add _ _ _
        rw [hdo _ (hJnf _ (by rw [hqe]; exact hhJ _ (by unfold mbBytes; omega))), ← hee]
        by_cases ht8 : t < 8
        · have he := (len_word hL.hdr hRe hbeg).get? ht8
          have hs : s.data.dmem.get? (reg m1 .rdi + BitVec.ofNat 64 mbFlagsLen + BitVec.ofNat 64 t) =
              some (UInt8.ofNat (fl.2 / 256 ^ t)) := (ProverAsm.Bus.X64.wordAt_of_usizeAt u296).get? ht8
          rw [he, hs, hfl2']
        · have hq' : reg m1 .rdi + BitVec.ofNat 64 mbFlagsLen + BitVec.ofNat 64 t =
              reg m1 .rdi + BitVec.ofNat 64 mbOnce + BitVec.ofNat 64 (t - 8) := by
            rw [add_ofNat_add, add_ofNat_add]; unfold mbFlagsLen mbOnce; congr 2; omega
          have he := (once_word hL.hdr hRe).get? (show t - 8 < 4 by omega)
          simp only [hbeg, ↓reduceIte] at he
          have hs : s.data.dmem.get? (reg m1 .rdi + BitVec.ofNat 64 mbOnce + BitVec.ofNat 64 (t - 8)) =
              some (UInt8.ofNat (0 / 256 ^ (t - 8))) := w0.get? (by omega)
          rw [hq', he, hs]
      · rw [out_off_F hF, ← out_off_F (cx := cx) (d0 := d0) hF x.2, ← hme]
        by_cases hq : Fr q
        · exact hdi q hq
        · rw [hdo q hq, ← hd1]
          by_cases hfq : σ.own q ∨ scratch m1 S q ∨ InRange (off (reg m1 .rdi) 288) 20 q ∨
              Xa m1 x.1 np up ups (flagsOf (reg m1 .rdi) m.dmem) q ∨ (m1.dmem.get? q).isNone
          · rcases hfq with h' | h' | h' | h' | h'
            · exact absurd (hRtA q (.inl h')) ha
            · exact absurd (Or.inl (hsc q h')) hq
            · exfalso
              obtain ⟨t, ht, rfl⟩ := InRange.exists h'
              by_cases ht8 : t < 8
              · exact hpw (show InRange (reg m1 .rdi + BitVec.ofNat 64 288) 8
                  (reg m1 .rdi + BitVec.ofNat 64 288 + BitVec.ofNat 64 t) from Runtime.inRange_add ht8)
              · refine hF ?_
                show InRange (reg m1 .rdi + BitVec.ofNat 64 296) 12 (off (reg m1 .rdi) 288 + BitVec.ofNat 64 t)
                have e : off (reg m1 .rdi) 288 + BitVec.ofNat 64 t =
                    reg m1 .rdi + BitVec.ofNat 64 296 + BitVec.ofNat 64 (t - 8) := by
                  simp only [off]; rw [add_ofNat_add, add_ofNat_add]; congr 2; omega
                rw [e]; exact Runtime.inRange_add (by omega)
            · obtain ⟨r, hr, hin⟩ := h'
              rw [Absorb.builderRegions_tail] at hr
              rcases List.mem_append.mp hr with hr | hr
              · have hxn : Xn m1 x.1 np up ups q := ⟨r, hr, hin⟩
                have hm1 : (m1.dmem.get? q).isSome := by rw [hd1]; exact hJm q (hJ q (.inr (.inr hxn)))
                by_cases hw : BuilderWrites (reg m1 .rdi) np up ups (absorbSt x.1 first xs) q
                · rcases hw with hw | ⟨r', hr', hin'⟩
                  · have := inBuilder_of_nodeSlots (uptr := uptr) hw
                    rw [hf1, hf3, hN, hcut] at this
                    exact absurd this hb
                  · rw [Absorb.builderRegions_congr _ _ _ _ _ hf1 hf3] at hr'
                    simp only [builderRegions, Option.toList, List.append_nil, List.tail_cons,
                      List.mem_cons, List.mem_map, List.mem_range] at hr'
                    rcases hr' with rfl | ⟨j, hj, rfl⟩
                    · exact outerBox_eq hA hf1 hB' hin'
                    · have := inBuilder_of_level hA huptr hj hin'
                      rw [hN, hcut] at this
                      exact absurd this hb
                · exact hY q hxn hm1 hw
              · obtain ⟨-, -, -, -, har⟩ := flags_of_rep hL hR hr
                obtain ⟨i, hi, rfl⟩ := InRange.exists hin
                exact absurd (har i hi) ha
            · exact absurd (hRtA q (.inr (by rw [← hd1]; exact h'))) ha
          · exact hfr q hfq
    · change (d.get? (reg m1 .rdi + BitVec.ofNat 64 (mbFlagsPtr + i))).isSome = true
      rw [hdh _ (by unfold mbFlagsPtr mbBytes; omega)]
      have := hI.2.2.1 i hi
      rw [← hd1] at this
      exact hpost.1.2 _ this
    · change OnceDone _ d at ho
      obtain ⟨-, hP, hLn, -, -⟩ := hdr_words (cx := cx) (Arena := Arena) hdh
      change NoWrap (flagsPtr _ d) (flagsLen _ d) ∧ (∀ i < flagsLen _ d, Arena (flagsPtr _ d + BitVec.ofNat 64 i)) ∧
        ∀ i < flagsLen _ d, d.get? (flagsPtr _ d + BitVec.ofNat 64 i) = OutFlags _ i
      rw [hP, hLn, hPs, hLs]
      refine ⟨hflA.1, hflA.2, fun i hi ↦ ?_⟩
      rw [hdo _ (hflNF i hi), show fl.1 + BitVec.ofNat 64 i = off fl.1 i from rfl, hflv i hi]
      have hβ' : first / (rowsOf x.1.leaves.rowBytes xs).length = first / 2 ^ cx.sh.b := by rw [hlenr]
      rw [hβ']
      simp only [OutFlags]
      by_cases hiβ : i = first / 2 ^ cx.sh.b
      · have hns : ¬ AtStart AbsorbPc.done := fun ⟨_, _, h⟩ ↦ by cases h
        simp [hiβ, hns]
      · have hfd := flagsDone_iff hL hR (show i < cx.G0 by rw [← hfl2']; exact hi)
        by_cases hs : AtStart (x.2 i)
        · have : flagsDone (reg m1 .rdi) m.dmem i = false := by
            cases h' : flagsDone (reg m1 .rdi) m.dmem i
            · rfl
            · exact absurd hs (hfd.mp h')
          simp [this, hs, hiβ]
        · simp [hfd.mpr hs, hs, hiβ]
  -- the call's flags: live after the call, the heap's
  have hflL : fl ∈ σ'.live := by
    rcases hfo : flagsOf (reg m1 .rdi) m.dmem with _ | f
    · exact (hfresh hfo).2.1
    · have hmem : fl ∈ (flagsOf (reg m1 .rdi) m.dmem).toList := by rw [hfo, hsome f hfo]; exact List.mem_singleton_self _
      obtain ⟨ho, hfe, -⟩ := flags_of_rep hL hR hmem
      exact hkl _ (hHl _ (mem_merkleHeap_iff.mpr ⟨ho, hfe⟩))
  have hnewH : ∀ q, NewLive σ σ' 0 noLines noLines q → InRange fl.1 fl.2 q := by
    rintro q ⟨b, hb, hnl, -, hin⟩
    rcases hlv b hb with h' | ⟨-, rfl⟩
    · rcases hnl with h'' | ⟨i, hi, -⟩
      · exact absurd h' h''
      · exact absurd hi (Nat.not_lt_zero _)
    · exact hin
  refine ⟨by rw [hpc, Sink.retOf_tail ht], by rw [hrsp, hrsp1], ⟨σ', ⟨d, ?_, fun q hq ↦ (hdo q hq).symm⟩,
    ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2⟩, hkl, fun b hb ↦ ?_, fun q hq ↦ ?_, fun b hb hnb q hq ↦ ?_,
    fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb hnb ↦ ?_, fun q hq ↦ ?_⟩, ⟨fun r hr ↦ ?_, ?_⟩, hdf,
    fun q hq hn ↦ hhk q hq (hd1 ▸ hn)⟩
  · -- the memory the sink leaves and the model's represent one configuration
    exact merkleSame_of_rep (fun i hi ↦ ⟨(hL.hdr i hi).2.1, (hL.hdr i hi).2.2⟩) ⟨_, _, _, hRd, hRe⟩
  · rw [hHs, List.mem_singleton] at hb; rw [hb]; exact hflL
  · rcases hng q hq with h' | h'
    · exact .inl h'
    · exact .inr (hd1 ▸ h')
  · -- a new live block: the fresh flags, the runtime's or unmapped at the call
    rcases hlv b hb with h' | ⟨hfo, rfl⟩
    · exact absurd h' hnb
    · obtain ⟨⟨-, -, hh⟩, -, -⟩ := hfresh hfo
      obtain ⟨i, hi, rfl⟩ := InRange.exists hq
      rcases (hh i hi).1 with h'' | h'' | h''
      · exact .inl h''
      · exact .inr (.inl (hd1 ▸ h''))
      · exact h''.elim
  · rw [hHs, List.mem_singleton] at hb
    rw [hb]
    rcases hfo : flagsOf (reg m1 .rdi) m.dmem with _ | f
    · exact .inr (.inl (hfresh hfo).2.2)
    · have hmem : fl ∈ (flagsOf (reg m1 .rdi) m.dmem).toList := by rw [hfo, hsome f hfo]; exact List.mem_singleton_self _
      obtain ⟨ho, hfe, -⟩ := flags_of_rep hL hR hmem
      exact .inl (mem_merkleHeap_iff.mpr ⟨ho, hfe⟩)
  · -- the heap drops no block: the flags at the call are the call's
    obtain ⟨ho, rfl⟩ := mem_merkleHeap_iff.mp hb
    have hfo : flagsOf (reg m1 .rdi) m.dmem =
        some (flagsPtr (reg m1 .rdi) m.dmem, flagsLen (reg m1 .rdi) m.dmem) := by
      simp only [flagsOf, ho, ↓reduceIte]
    rw [hHs, hsome _ hfo]; exact List.mem_singleton_self _
  · rcases hlv b hb with h' | ⟨-, rfl⟩
    · exact absurd h' hnb
    · rw [hHs]; exact List.mem_singleton_self _
  · -- a byte the call writes: the job's, a flags' block, or the pool's frame
    rw [← hd1]
    refine hfr q fun hw ↦ hq ?_
    have hRt : σ.own q ∨ (m.dmem.get? q).isNone → J q ∨ (∃ b ∈ merkleHeap (reg m1 .rdi) m.dmem, InRange b.1 b.2 q) ∨
        (∃ b ∈ merkleHeap (reg m1 .rdi) s.data.dmem, InRange b.1 b.2 q) ∨ Fr q := fun h' ↦ by
      by_cases hnl : NewLive σ σ' 0 noLines noLines q
      · exact .inr (.inr (.inl ⟨fl, by rw [hHs]; exact List.mem_singleton_self _, hnewH q hnl⟩))
      · exact .inr (.inr (.inr (.inr ⟨h'.elim .inl fun h ↦ .inr (.inl h), hnl⟩)))
    rcases hw with h' | h' | h' | h' | h'
    · exact hRt (.inl h')
    · exact .inr (.inr (.inr (.inl (hsc q h'))))
    · refine .inl (hJ q (.inl ?_))
      exact Runtime.InRange.of_off hnwp (show 288 + 20 ≤ 328 by decide) h'
    · obtain ⟨r, hr, hin⟩ := h'
      rw [Absorb.builderRegions_tail] at hr
      rcases List.mem_append.mp hr with hr | hr
      · exact .inl (hJ q (.inr (.inr ⟨r, hr, hin⟩)))
      · obtain ⟨ho, hfe, -⟩ := flags_of_rep hL hR hr
        exact .inr (.inl ⟨r, mem_merkleHeap_iff.mpr ⟨ho, hfe⟩, hin⟩)
    · exact hRt (.inr (hd1 ▸ h'))
  · rw [hpost.1.1 r hr]; exact ht.2.2.2 r (by rintro rfl; exact absurd hr (by decide))
  · rw [← hd1]; exact hpost.1.2

end

end

#guard_axioms repMem_ret
#guard_axioms absorb_exit_m
#guard_axioms merkle_post_of_ret

end ProverAsm.Commit.X64.Keep
