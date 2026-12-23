module

public import ProverAsm.Contract.Commit.MerkleFlagsInterleave
public import ProverAsm.Runtime.MerkleSite

/-!
# The flags after `transform`'s calls of the Merkle sink

`transform`'s contract (`TransformPost`) states the sink's calls as `sinkRun` over some order `bs` of
the window's blocks of `2^b` rows (`Blocks`), up to the sink's `Same`. For the Merkle sink this module
takes that to `FlagsAt`, the flags `finish` checks:

- the blocks' first rows, divided by `2^b`, are a permutation of the window's block indices
  (`blocks_div_perm`);
- `SinkAbsorbs`: a call of the sink on a block it may take represents the model's `absorb` of the
  block's rows, with exactly that block newly done. The site's simulation gives it
  (`MerkleSinkSim.lean`); here it is a hypothesis;
- `RepSteps`: such a call, on memory `Rep` represents, keeps `Inv` and the other aligned blocks not done,
  fitting and with their `Pre` (`SinkJob.Steps` gives it on all memory);
- under them, the calls in the order `bs` represent `absorbAll` over that order (`sinkRun_rep`), and
  for the Merkle representation (`MerkleRep`: the nodes and counters as `RepMem`, the flags' bytes the
  blocks done once allocated) leave `FlagsAt` of the window's blocks, the same as for the claims in
  index order (`sinkRun_flagsAt`);
- `FlagsAt` survives the site's renaming of the flags' block (`MerkleSame.flagsAt`), and a flag it
  sets is the sink job's `Done` (`flagsAt_merkleDone`).
-/

namespace ProverAsm.Contract.Commit.Merkle

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics ProverAsm.Runtime ProverAsm.Statement.Commit
  ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder

@[expose] public section

/-! ## The blocks -/

/-- **The blocks' indices**: the first rows of the blocks `bs` of `2^k` rows, divided by `2^k`, are a
permutation of the window's block indices from `first / 2^k`. -/
theorem blocks_div_perm {first rows k : Nat} {bs : List Nat} (h : Blocks first rows k bs) :
    (bs.map (· / 2 ^ k)).Perm ((List.range (rows / 2 ^ k)).map (first / 2 ^ k + ·)) := by
  have := h.1.map (· / 2 ^ k)
  rw [List.map_map] at this
  refine this.trans (List.Perm.of_eq (List.map_congr_left fun i _ ↦ ?_))
  show (first + i * 2 ^ k) / 2 ^ k = first / 2 ^ k + i
  exact Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)

/-- A window aligned to `2^k` rows has its blocks aligned. -/
theorem Blocks.dvd {first rows k : Nat} {bs : List Nat} (h : Blocks first rows k bs) (hf : 2 ^ k ∣ first) :
    ∀ x ∈ bs, 2 ^ k ∣ x := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp (h.1.subset hx)
  exact Nat.dvd_add hf (Nat.dvd_mul_left _ _)

/-! ## The flags in memory -/

/-- **`FlagsAt` survives the site's renaming of the flags' block**: memory `b` the same as `a` for the
site (`MerkleSame`), its flags allocated, holds the same flags at its own flags' pointer. -/
theorem MerkleSame.flagsAt {p : BitVec 64} {Arena Free : BitVec 64 → Prop} {a b : DataMem}
    (h : MerkleSame p Arena Free a b) (ho : OnceDone p a) {st : Builder} {n : Nat} {done : Nat → Bool}
    (hn : flagsLen p a = n) (hf : FlagsAt a st (some (flagsPtr p a, n)) done) :
    FlagsAt b st (some (flagsPtr p b, n)) done := by
  obtain ⟨hc, b', h1, h2, hbytes, h3, h4⟩ := hf
  exact ⟨hc, b', h1, h2, fun g hg ↦ (h.flags ho g (by rw [hn]; exact hg)).symm.trans (hbytes g hg), h3, h4⟩

/-- **A flag `FlagsAt` sets is the sink job's `Done`**: with the flags allocated at the builder's flags'
pointer and the builder's leaf count the model's, block `g` of `2^b` leaves is `MerkleDone` exactly when
`done g`. -/
theorem flagsAt_merkleDone {p : BitVec 64} {d : DataMem} {st : Builder} {done : Nat → Bool}
    (ho : OnceDone p d) (hf : FlagsAt d st (some (flagsPtr p d, flagsLen p d)) done)
    (hl : mbLeaves p d = st.numLeaves) {g : Nat} (hg : g < flagsLen p d) :
    ∃ b, flagsLen p d * 2 ^ b = st.numLeaves ∧ (MerkleDone p d (g * 2 ^ b) ↔ done g = true) := by
  obtain ⟨-, b, hnb, -, hbytes, -, -⟩ := hf
  refine ⟨b, hnb, ?_⟩
  have hidx : flagIndex p d (g * 2 ^ b) = g := by
    unfold flagIndex
    rw [hl, ← hnb, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel _ (Nat.two_pow_pos b)]
  unfold MerkleDone
  rw [hidx, show d.get? (flagsPtr p d + BitVec.ofNat 64 g) = _ from hbytes g hg]
  cases done g <;> simp [ho, hg]

/-! ## The sink's calls -/

/-- **The sink absorbs**: for a representation `Rep` of memory as a builder and its blocks done, a call
of the sink's effect on a block it may take (`Inv`, not done, `2^b` rows that fit), handed the block's rows
`blk first`, represents the model's `absorb` of those rows (`rowsOf`), with exactly that block
(`first / 2^b`) newly done. The Merkle site's simulation gives it. -/
def SinkAbsorbs (π : KeccakState → KeccakState) (j : SinkJob) (Rep : DataMem → Builder → (Nat → Bool) → Prop)
    (b : Nat) (rowsOf : List K → List (List UInt8)) (blk : Nat → List K) : Prop :=
  ∀ d st done first, j.Inv d → ¬ j.Done d first → j.Fits b first (blk first).length d → Rep d st done →
    Rep (j.eff first (blk first) d) (st.absorb π first (rowsOf (blk first))) fun g ↦ done g || g == first / 2 ^ b

/-- **The sink's calls keep what the next calls need**, on the memories `Rep` represents: a call on an
aligned block it may take (`Inv`, `Pre`, not done, its rows fit) keeps `Inv`, and the other aligned blocks
not done, fitting and with their `Pre` (a row of the call's own block becomes done with it).
`SinkJob.Steps` gives it for every memory (`SinkJob.Steps.repSteps`); the Merkle site's from its
simulation. -/
def RepSteps (j : SinkJob) (Rep : DataMem → Builder → (Nat → Bool) → Prop) (b : Nat) (blk : Nat → List K) :
    Prop :=
  ∀ d st done first, 2 ^ b ∣ first → j.Inv d → j.Pre first (blk first) d → ¬ j.Done d first →
    j.Fits b first (blk first).length d → Rep d st done →
    j.Inv (j.eff first (blk first) d) ∧
      ∀ g, 2 ^ b ∣ g → g ≠ first → ¬ j.Done d g → j.Fits b g (blk g).length d → j.Pre g (blk g) d →
        ¬ j.Done (j.eff first (blk first) d) g ∧ j.Fits b g (blk g).length (j.eff first (blk first) d) ∧
          j.Pre g (blk g) (j.eff first (blk first) d)

theorem _root_.ProverAsm.Statement.Commit.X64.SinkJob.Steps.repSteps {j : SinkJob} (hj : j.Steps)
    (Rep : DataMem → Builder → (Nat → Bool) → Prop) (b : Nat) (blk : Nat → List K) : RepSteps j Rep b blk :=
  fun _ _ _ first hdv hI hP hnd hfit _ ↦ by
    obtain ⟨hI', -, hother⟩ := hj b first _ _ hdv hI hP hnd hfit
    exact ⟨hI', fun g hdg hg h1 h2 h3 ↦
      ⟨(hother g (blk g) hdg hg).1 h1, (hother g (blk g) hdg hg).2.1 _ h2, (hother g (blk g) hdg hg).2.2 h3⟩⟩

/-- **The sink's calls represent `absorbAll`**: under `SinkAbsorbs`, the calls on distinct aligned
blocks `bs` that the sink may take, in that order, represent `absorbAll` over their indices in that
order, with those blocks done. -/
theorem sinkRun_rep {π : KeccakState → KeccakState} {j : SinkJob}
    {Rep : DataMem → Builder → (Nat → Bool) → Prop} {b N start numNtts : Nat} {lane : Nat → Array K}
    {rowsOf : List K → List (List UInt8)} (hj : RepSteps j Rep b (blockRows N start numNtts b lane))
    (hA : SinkAbsorbs π j Rep b rowsOf (blockRows N start numNtts b lane)) :
    ∀ (bs : List Nat) (d : DataMem) (st : Builder) (done : Nat → Bool), bs.Nodup → (∀ x ∈ bs, 2 ^ b ∣ x) →
      j.Inv d → (∀ x ∈ bs, ¬ j.Done d x ∧ j.Fits b x (blockRows N start numNtts b lane x).length d ∧
        j.Pre x (blockRows N start numNtts b lane x) d) →
      Rep d st done →
      Rep (sinkRun j.eff N start numNtts b lane bs d)
        (absorbAll π b (fun β ↦ rowsOf (blockRows N start numNtts b lane (β * 2 ^ b))) (bs.map (· / 2 ^ b))
          st)
        fun g ↦ done g || decide (g ∈ bs.map (· / 2 ^ b))
  | [], _, _, done, _, _, _, _, hR => by
    have : (fun g ↦ done g || decide (g ∈ ([] : List Nat).map (· / 2 ^ b))) = done := by funext g; simp
    rw [this]; exact hR
  | x :: bs, d, st, done, hnd, hdv, hI, hok, hR => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨hnot, hfit, hpre⟩ := hok x List.mem_cons_self
    have hxe : x / 2 ^ b * 2 ^ b = x := Nat.div_mul_cancel (hdv x List.mem_cons_self)
    have h1 := hA d st done x hI hnot hfit hR
    obtain ⟨hI', hnext⟩ := hj d st done x (hdv x List.mem_cons_self) hI hpre hnot hfit hR
    have ih := sinkRun_rep hj hA bs _ _ _ hnd' (fun y hy ↦ hdv y (List.mem_cons_of_mem _ hy)) hI'
      (fun y hy ↦ by
        obtain ⟨h1, h2, h3⟩ := hok y (List.mem_cons_of_mem _ hy)
        exact hnext y (hdv y (List.mem_cons_of_mem _ hy)) (fun e ↦ hx (e ▸ hy)) h1 h2 h3) h1
    have he : (fun g ↦ done g || decide (g ∈ (x :: bs).map (· / 2 ^ b))) =
        fun g ↦ (done g || g == x / 2 ^ b) || decide (g ∈ bs.map (· / 2 ^ b)) := by
      funext g
      by_cases hg : g = x / 2 ^ b
      · simp [hg]
      · have : (g == x / 2 ^ b) = false := by simpa using hg
        simp [this, hg]
    rw [he]
    simp only [List.map_cons, absorbAll_cons, sinkRun, hxe]
    exact ih

/-! ## The Merkle sink -/

/-- **Memory represents the builder `st` and the blocks `done`**: its nodes and counters `st`'s
(`RepMem`); once the flags are allocated, `n` of them, flag `g` the byte `1` if `done g` and `0` if not;
before, no block done. -/
def MerkleRep (p base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat) (d0 : DataMem) (n : Nat)
    (d : DataMem) (st : Builder) (done : Nat → Bool) : Prop :=
  RepMem base uptr N cut d0 d st ∧
    (OnceDone p d → flagsLen p d = n ∧ ∀ g < n, d.get? (off (flagsPtr p d) g) = some (if done g then 1 else 0)) ∧
    (¬ OnceDone p d → ∀ g, done g = false)

/-- **The Merkle sink's calls leave `FlagsAt` of the window's blocks**, whatever their order: for a
representation `Rep` that gives `MerkleRep` (the site's `RepL`-reachable memories, say), from memory
`d` that represents the builder `st` and the blocks `done` (`n` flags of `2^b` leaves), with
`FlagsAt` of `done`, the sink's calls on the window's blocks `bs` from row `first` (aligned, at least
one, new, each one the sink may take) leave the flags allocated, memory representing `absorbAll` over
`bs`'s order, and `FlagsAt` of `done` and the window's blocks, both for that order and for the blocks in
index order. -/
theorem sinkRun_flagsAt {π : KeccakState → KeccakState} {j : SinkJob} {p base : BitVec 64}
    {uptr : Nat → BitVec 64} {N' cut : Nat} {d0 : DataMem} {n b N start numNtts first rows h : Nat}
    {lane : Nat → Array K} {rowsOf : List K → List (List UInt8)} {bs : List Nat} {d : DataMem}
    {st : Builder} {done : Nat → Bool} {fp : Option (BitVec 64 × Nat)}
    {Rep : DataMem → Builder → (Nat → Bool) → Prop}
    (hRep : ∀ d st done, Rep d st done → MerkleRep p base uptr N' cut d0 n d st done)
    (hj : RepSteps j Rep b (blockRows N start numNtts b lane))
    (hA : SinkAbsorbs π j Rep b rowsOf (blockRows N start numNtts b lane))
    (hbl : Blocks first rows b bs) (hdv : 2 ^ b ∣ first) (hne : bs ≠ []) (hI : j.Inv d)
    (hok : ∀ x ∈ bs, ¬ j.Done d x ∧ j.Fits b x (blockRows N start numNtts b lane x).length d ∧
      j.Pre x (blockRows N start numNtts b lane x) d)
    (hR : Rep d st done)
    (hf : FlagsAt d st fp done) (hfp : ∀ f0 n0, fp = some (f0, n0) → n0 = n)
    (hN : st.numLeaves = 2 ^ h) (hh : h ≤ 62) (hl0 : 0 < st.lanes) (hl : st.lanes ≤ 512)
    (hb : n * 2 ^ b = st.numLeaves) (hcb : st.cut ≤ b)
    (hrows : ∀ β, (rowsOf (blockRows N start numNtts b lane (β * 2 ^ b))).length = 2 ^ b)
    (hin : ∀ x ∈ bs, x / 2 ^ b < n ∧ done (x / 2 ^ b) = false) :
    let d' := sinkRun j.eff N start numNtts b lane bs d
    let R := fun β ↦ rowsOf (blockRows N start numNtts b lane (β * 2 ^ b))
    let idx := (List.range (rows / 2 ^ b)).map (first / 2 ^ b + ·)
    OnceDone p d' ∧ flagsLen p d' = n ∧ RepMem base uptr N' cut d0 d' (absorbAll π b R (bs.map (· / 2 ^ b)) st) ∧
      FlagsAt d' (absorbAll π b R (bs.map (· / 2 ^ b)) st) (some (flagsPtr p d', n))
        (fun g ↦ done g || decide (g ∈ idx)) ∧
      FlagsAt d' (absorbAll π b R idx st) (some (flagsPtr p d', n)) (fun g ↦ done g || decide (g ∈ idx)) := by
  intro d' R idx
  have hp : (bs.map (· / 2 ^ b)).Perm idx := blocks_div_perm hbl
  have hidx : idx.Nodup := nodup_map_add _ List.nodup_range
  have hnd : bs.Nodup :=
    (List.pairwise_map.mp (hp.nodup_iff.mpr hidx)).imp fun h e ↦ h (congrArg (· / 2 ^ b) e)
  obtain ⟨hmem, hon, hoff⟩ := hRep _ _ _ (sinkRun_rep hj hA bs d st done hnd (Blocks.dvd hbl hdv) hI hok hR)
  have ho : OnceDone p d' := by
    refine Classical.byContradiction fun hno ↦ ?_
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil bs hne
    have := hoff hno (x / 2 ^ b)
    simp [List.mem_map.mpr ⟨x, hx, rfl⟩] at this
  obtain ⟨hlen, hbytes⟩ := hon ho
  have hd' : ∀ g < n, d'.get? (off (flagsPtr p d') g) =
      some (if done g || decide (g ∈ idx) then 1 else 0) := fun g hg ↦ by
    rw [hbytes g hg]; simp only [hp.mem_iff]
  have hnew : ∀ k ∈ idx, k < n ∧ done k = false := fun k hk ↦ by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (hp.symm.subset hk)
    exact hin x hx
  exact ⟨ho, hlen, hmem,
    flagsAt_absorbAll_perm hf hfp hN hh hl0 hl hb hcb hrows hidx hnew hd' hp,
    flagsAt_absorbAll hf hfp hN hh hl0 hl hb hcb hrows hidx hnew hd'⟩

end

/-- info: 'ProverAsm.Contract.Commit.Merkle.sinkRun_flagsAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sinkRun_flagsAt

end ProverAsm.Contract.Commit.Merkle
