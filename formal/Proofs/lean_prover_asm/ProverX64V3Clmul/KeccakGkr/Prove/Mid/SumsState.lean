module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsCuts
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Disp1State
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueDiv

/-!
# `step_sums`' sums buffer and job: the states (x86-64)

The facts at the cuts of `SumsCuts`, from `P883` (the `BitFold`s built):

- `blkF`, `FoldsT`: the run's blocks at `c883` and the folds in their blocks, for the folds' blocks
  `tns`;
- `P903`: after `malloc(48 n)`, `n` below `isize::MAX / 48`; the buffer (ghost `82`) null, or a new
  block of the run (`sumsBl`);
- `PSum`: from `memset` on, the buffer a block of the run (`sumsBl`); `PZ k`: its first `k`
  bytes zero;
- `P970`: the last entry's address (ghost `126`); `PDiv2`: the chunk `512`, the quotient, the
  remainder `0` (ghosts `122`–`124`); `P1018`: the task count `n / 512` (ghost `125`).

The lemmas: `P883.congr`, `PSum.congr` (the facts read only their ghosts), `P883.keepF`,
`PSum.keepF` (across a change of memory that keeps the run's blocks), `PZ.write` (the function's own
writes on its stack that miss the first claim's `mu`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Statement (SliceAt F192At)

@[expose] public section

variable [Kraken.Labels]

/-- The run's blocks at `c883`, the folds' blocks `tns`. -/
def blkF (c : Call) (g : Nat → BitVec 64) (tns : List (BitVec 64 × BitVec 64)) : List Region :=
  blk702 c g ++ capBl (g 108) (g 107) 56 ++ ((groupsM c).zip tns).flatMap fun x ↦ foldBl (rowM c x.1) x.2

/-- **The folds**, group `i`'s at `108 + 56 i`, its blocks `tns[i]` (`P883.folds` but the run). -/
def FoldsT (c : Call) (g : Nat → BitVec 64) (tns : List (BitVec 64 × BitVec 64))
    (d : MachineData) : Prop :=
  tns.length = (groupsM c).length ∧ g 107 = BitVec.ofNat 64 (groupsM c).length ∧
    (g 108).toNat + 56 * (groupsM c).length ≤ 2 ^ 64 ∧
    ∀ i (h : i < (groupsM c).length) (h' : i < tns.length),
      FoldAt d.dmem (g 108 + BitVec.ofNat 64 (56 * i)) (rowM c (groupsM c)[i]) tns[i].1 tns[i].2

/-- The sums' buffer, `48 n` bytes at ghost `82`. -/
def sumsBl (c : Call) (g : Nat → BitVec 64) : Region := (g 82, 48 * nM c)

/-- `isize::MAX / 48`, the overflow test's bound (`890`). -/
abbrev nMax : Nat := 192153584101141162

/-- **After `malloc(48 n)`** (`c903`): `P883`; the buffer null, or a new block of the run. -/
structure P903 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  p : P883 c g d
  nle : nM c ≤ nMax
  res : g 82 = 0 ∨ g 82 ≠ 0 ∧ (g 82).toNat % 8 = 0 ∧
    ∃ tns, FoldsT c g tns d ∧ MidRun c (sumsBl c g :: blkF c g tns) d

/-- **The buffer allocated**: `P883`, the buffer a block of the run. -/
structure PSum (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  p : P883 c g d
  nle : nM c ≤ nMax
  ne : g 82 ≠ 0
  /-- The buffer aligned to `8`, as `malloc` returns it. -/
  al : (g 82).toNat % 8 = 0
  run : ∃ tns, FoldsT c g tns d ∧ MidRun c (sumsBl c g :: blkF c g tns) d

/-- **`PSum`, the buffer's first `k` bytes zero.** -/
def PZ (k : Call → Nat) (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PSum c g d ∧ ∀ i < k c, d.dmem.get? (g 82 + BitVec.ofNat 64 i) = some 0

/-- `memset`'s bytes: all but the last entry. -/
abbrev k919 (c : Call) : Nat := 48 * nM c - 48

/-- The whole buffer. -/
abbrev kAll (c : Call) : Nat := 48 * nM c

/-- **The last entry's stores** (`c970`): its address (ghost `126`). -/
def P970 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PZ k919 c g d ∧ g 126 = g 82 + BitVec.ofNat 64 (48 * nM c - 48)

/-- **At and after the division** (`c1000`, `c1006`, `c1001`, `c1007`): the buffer zero, the chunk
`512` (ghost `122`), the quotient `n / 512` (`123`), the remainder `0` (`124`). -/
structure PDiv2 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  p : PZ kAll c g d
  chunk : g 122 = 512#64
  quot : g 123 = BitVec.ofNat 64 (nM c / 512)
  rem : g 124 = 0#64

/-- **At `divl`**: `PDiv2`, `n` below `2^32`. -/
def PDivL2 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PDiv2 c g d ∧ nM c < 2 ^ 32

/-- **The head** (`c1018`): the buffer zero, the task count `n / 512` (ghost `125`), the chunk
`512` (ghost `122`, in the chunks' slice). -/
structure P1018 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  p : PZ kAll c g d
  tasks : g 125 = BitVec.ofNat 64 (nM c / 512)
  chunk : g 122 = 512#64

end

/-! ## The facts read only their ghosts -/

public section

variable [Kraken.Labels] {c : Call} {g g' : Nat → BitVec 64} {d : MachineData}

omit [Kraken.Labels] in
/-- `MidK` reads only ghosts below `100` but `82`. -/
theorem MidK.congr82 (h : MidK c g d) (e : ∀ i < 122, i ≠ 82 → g' i = g i) : MidK c g' d := by
  have e30 := e 30 (by decide) (by decide); have e31 := e 31 (by decide) (by decide)
  have e56 := e 56 (by decide) (by decide); have e35 := e 35 (by decide) (by decide)
  have e36 := e 36 (by decide) (by decide); have e37 := e 37 (by decide) (by decide)
  have e38 := e 38 (by decide) (by decide); have e39 := e 39 (by decide) (by decide)
  have e43 := e 43 (by decide) (by decide); have e51 := e 51 (by decide) (by decide)
  have e52 := e 52 (by decide) (by decide); have e53 := e 53 (by decide) (by decide)
  exact ⟨h.df, e30.trans h.g30, e31.trans h.g31, e56.trans h.g56, by rw [e36]; exact h.seg,
    e37.trans h.segLen, by rw [e35]; exact h.segCap, fun h0 ↦ e35.trans (h.segCap0 h0),
    by rw [e38]; exact h.point, by rw [e39]; exact h.pointLen, by rw [e43]; exact h.clone,
    h.weightsLen, h.mu, by rw [e52]; exact h.eq, by rw [e53, e51]; exact h.eqLen, h.value⟩

omit [Kraken.Labels] in
theorem blk702_congr82 (e : ∀ i < 122, i ≠ 82 → g' i = g i) : blk702 c g' = blk702 c g := by
  simp only [blk702, keptBl, segBl, e 35 (by decide) (by decide), e 36 (by decide) (by decide),
    e 38 (by decide) (by decide), e 43 (by decide) (by decide), e 51 (by decide) (by decide),
    e 52 (by decide) (by decide), e 60 (by decide) (by decide), e 61 (by decide) (by decide),
    e 100 (by decide) (by decide), e 101 (by decide) (by decide), e 103 (by decide) (by decide),
    e 104 (by decide) (by decide), e 105 (by decide) (by decide), e 106 (by decide) (by decide)]

omit [Kraken.Labels] in
theorem slotsBuf_congr82 (e : ∀ i < 122, i ≠ 82 → g' i = g i) : slotsBuf g' = slotsBuf g := by
  funext k
  simp only [slotsBuf, e 103 (by decide) (by decide), e 105 (by decide) (by decide)]

omit [Kraken.Labels] in
theorem blkF_congr {tns : List (BitVec 64 × BitVec 64)} (e : ∀ i < 122, i ≠ 82 → g' i = g i) :
    blkF c g' tns = blkF c g tns := by
  simp only [blkF, blk702_congr82 e, e 107 (by decide) (by decide), e 108 (by decide) (by decide)]

omit [Kraken.Labels] in
theorem FoldsT.congr {tns : List (BitVec 64 × BitVec 64)} (h : FoldsT c g tns d)
    (e : ∀ i < 122, i ≠ 82 → g' i = g i) : FoldsT c g' tns d := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e107 := e 107 (by decide) (by decide); have e108 := e 108 (by decide) (by decide)
  exact ⟨h1, e107.trans h2, by rw [e108]; exact h3, by rw [e108]; exact h4⟩

/-- `P883` reads only ghosts below `122` but the buffer's `82`. -/
theorem P883.congr (h : P883 c g d) (e : ∀ i < 122, i ≠ 82 → g' i = g i) : P883 c g' d := by
  have e54 := e 54 (by decide) (by decide); have e55 := e 55 (by decide) (by decide)
  have e60 := e 60 (by decide) (by decide); have e61 := e 61 (by decide) (by decide)
  have e62 := e 62 (by decide) (by decide); have e100 := e 100 (by decide) (by decide)
  have e101 := e 101 (by decide) (by decide); have e102 := e 102 (by decide) (by decide)
  have e103 := e 103 (by decide) (by decide); have e104 := e 104 (by decide) (by decide)
  have e105 := e 105 (by decide) (by decide); have e106 := e 106 (by decide) (by decide)
  have e107 := e 107 (by decide) (by decide); have e108 := e 108 (by decide) (by decide)
  have e112 := e 112 (by decide) (by decide); have e113 := e 113 (by decide) (by decide)
  obtain ⟨tns, hl, h107, hbuf, hfold, hrun⟩ := h.folds
  exact ⟨h.k.congr82 e, by rw [e61]; exact h.cw, by rw [e62, e60]; exact h.cwLen,
    by rw [e54]; exact h.bw, e55.trans h.bwLen, h.bws, by rw [e103, e104]; exact h.slots0,
    by rw [e105, e106]; exact h.slots1, by rw [e101, slotsBuf_congr82 e]; exact h.groups,
    by rw [e102, e100]; exact h.groupsLen, ⟨e112.trans h.tls.1, e113.trans h.tls.2⟩,
    ⟨tns, hl, e107.trans h107, by rw [e108]; exact hbuf, by rw [e108]; exact hfold,
      by rw [blk702_congr82 e, e107, e108]; exact hrun⟩⟩

/-- `PSum` reads only ghosts below `122`. -/
theorem PSum.congr (h : PSum c g d) (e : ∀ i < 122, g' i = g i) : PSum c g' d := by
  obtain ⟨tns, hf, hr⟩ := h.run
  have e82 := e 82 (by decide)
  have e'' : ∀ i < 122, i ≠ 82 → g' i = g i := fun i hi _ ↦ e i hi
  exact ⟨h.p.congr e'', h.nle, by rw [e82]; exact h.ne, by rw [e82]; exact h.al,
    ⟨tns, hf.congr e'', by rw [sumsBl, blkF_congr e'', e82]; exact hr⟩⟩

theorem PZ.congr {k : Call → Nat} (h : PZ k c g d) (e : ∀ i < 122, g' i = g i) : PZ k c g' d :=
  ⟨h.1.congr e, by rw [e 82 (by decide)]; exact h.2⟩

end

/-! ## The facts across a change of memory -/

public section

variable [Kraken.Labels] {c : Call} {g : Nat → BitVec 64} {d d' : MachineData}
  {tns : List (BitVec 64 × BitVec 64)}

omit [Kraken.Labels] in
/-- **The folds across a change of memory** that keeps the run's blocks at `c883`. -/
theorem FoldsT.keep (h : FoldsT c g tns d) (hag : AgreeBl (blkF c g tns) d.dmem d'.dmem) :
    FoldsT c g tns d' := by
  obtain ⟨hl, h107, hbuf, hfold⟩ := h
  have hn64 : (groupsM c).length < 2 ^ 64 := by
    rcases Nat.eq_zero_or_pos (groupsM c).length with h0 | h0 <;> omega
  have hAb : AgreeBl (capBl (g 108) (g 107) 56) d.dmem d'.dmem :=
    hag.of_sub fun b hb ↦ by simp [blkF, hb]
  have hbufA : AgreeOn d.dmem d'.dmem (g 108) (56 * (groupsM c).length) :=
    agreeOn_capBl hAb (by rw [h107, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64])
  refine ⟨hl, h107, hbuf, fun i hi hi' ↦ ?_⟩
  have hmem : ((groupsM c)[i], tns[i]) ∈ (groupsM c).zip tns := by
    have hz : i < ((groupsM c).zip tns).length := by simp [hi, hi']
    have := List.getElem_mem hz
    rwa [List.getElem_zip] at this
  have hbl : ∀ b ∈ foldBl (rowM c (groupsM c)[i]) tns[i], AgreeOn d.dmem d'.dmem b.1 b.2 :=
    fun b hb ↦ hag b (by
      simp only [blkF, List.mem_append, List.mem_flatMap]
      exact .inr ⟨_, hmem, hb⟩)
  exact foldAt_keep (hfold i hi hi') (hbufA.sub (by omega))
    (hbl (tns[i].1, _) (by simp [foldBl])) (hbl (tns[i].2, _) (by simp [foldBl]))

/-- The folds of `P883`, as `FoldsT` and the run. -/
theorem P883.foldsT (h : P883 c g d) : ∃ tns, FoldsT c g tns d ∧ MidRun c (blkF c g tns) d := by
  obtain ⟨tns, hl, h107, hbuf, hfold, hrun⟩ := h.folds
  exact ⟨tns, ⟨hl, h107, hbuf, hfold⟩, hrun⟩

/-- **`P883` across a change of memory** that keeps the blocks of the run `blkF c g tns` and the
first claim's `mu`, with the run at the new memory. -/
theorem P883.keepF (h : P883 c g d) (hf : FoldsT c g tns d)
    (hag : AgreeBl (blkF c g tns) d.dmem d'.dmem) (hrun : MidRun c (blkF c g tns) d')
    (hmu : AgreeOn d.dmem d'.dmem (BitVec.ofNat 64 (fr c 1560)) (24 * (firstM c).mu.length))
    (hdf : d'.df = false) : P883 c g d' := by
  have h702 : AgreeBl (blk702 c g) d.dmem d'.dmem := hag.of_sub fun b hb ↦ by simp [blkF, hb]
  have hk := h702.of_sub (bl := keptBl c g) fun _ hb ↦ by simp [blk702, hb]
  have hcw := h702 (g 61, 24 * (g 60).toNat) (by simp [blk702])
  have h0 := h702.of_sub (bl := capBl (g 103) (g 104) 8) fun b hb ↦ by simp [blk702, hb]
  have h1 := h702.of_sub (bl := capBl (g 105) (g 106) 8) fun b hb ↦ by simp [blk702, hb]
  have hg := h702.of_sub (bl := capBl (g 101) (g 100) 24) fun b hb ↦ by simp [blk702, hb]
  obtain ⟨hl, h107, hbuf, hfold⟩ := hf.keep hag
  exact { h with
    k := h.k.keep hk hmu hdf
    cw := sliceE_keepCap h.cw (by simpa using h.cwLen.2.1) hcw
    slots0 := ⟨usizesAt_keepCap h.slots0.1 h.slots0.2 h0, h.slots0.2⟩
    slots1 := ⟨usizesAt_keepCap h.slots1.1 h.slots1.2 h1, h.slots1.2⟩
    groups := groupsAt_keep h.groups h.groupsLen.2 hg fun i hi ↦
      slotsAgree h0 h1 h.slots0.2 h.slots1.2 _
    folds := ⟨tns, hl, h107, hbuf, hfold, hrun⟩ }

/-- **`PSum` across a change of memory** that keeps the blocks of the run but the buffer and the
first claim's `mu`, with the run at the new memory. -/
theorem PSum.keepF (hp : P883 c g d) (hnle : nM c ≤ nMax) (hne : g 82 ≠ 0)
    (hal : (g 82).toNat % 8 = 0)
    (hf : FoldsT c g tns d) (hag : AgreeBl (blkF c g tns) d.dmem d'.dmem)
    (hrun : MidRun c (sumsBl c g :: blkF c g tns) d')
    (hmu : AgreeOn d.dmem d'.dmem (BitVec.ofNat 64 (fr c 1560)) (24 * (firstM c).mu.length))
    (hdf : d'.df = false) : PSum c g d' :=
  ⟨hp.keepF hf hag (hrun.sublist (List.sublist_cons_self _ _)) hmu hdf, hnle, hne, hal,
    ⟨tns, hf.keep hag, hrun⟩⟩

/-- **`PZ` across the function's own writes** on the call's stack, missing `mu`. -/
theorem PZ.write {k : Call → Nat} (he : Entry c) (h : PZ k c g d) (hk48 : k c ≤ 48 * nM c)
    (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratchRet c.m0 c.n p)
    (hmu : AgreeOn d.dmem d'.dmem (BitVec.ofNat 64 (fr c 1560)) (24 * (firstM c).mu.length))
    (hdf : d'.df = false) : PZ k c g d' := by
  obtain ⟨⟨hp, hnle, hne, hal, tns, hf, hr⟩, hz⟩ := h
  have hag := hr.agree_stack he hs hW
  refine ⟨PSum.keepF hp hnle hne hal hf (hag.of_sub fun b hb ↦ List.mem_cons_of_mem _ hb)
    (hr.write he hk hs hW) hmu hdf, fun i hi ↦ ?_⟩
  exact ((hag _ List.mem_cons_self) i (show i < 48 * nM c by omega)).trans (hz i hi)

/-- **`PZ` across a change of the machine that keeps memory.** -/
theorem PZ.of_dmem {k : Call → Nat} (he : Entry c) (h : PZ k c g d) (hk48 : k c ≤ 48 * nM c)
    (hd : d'.dmem = d.dmem) (hdf : d'.df = d.df) : PZ k c g d' :=
  h.write he hk48 (by rw [hd]; exact fun _ h ↦ h) (W := fun _ ↦ False) (fun p _ ↦ by rw [hd])
    (fun _ h ↦ h.elim) (fun i _ ↦ by rw [hd]) (hdf.trans h.1.p.k.df)

end

end ProverX64V3Clmul.KeccakGkr.Prove
