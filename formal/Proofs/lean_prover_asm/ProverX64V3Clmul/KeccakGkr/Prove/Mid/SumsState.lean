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
- `PSum`: from `memset` on, the buffer a block of the run; `PZ k`: its first `k` bytes zero;
- `P970`: the last entry's address (ghost `126`); `PDiv2`: the chunk `512`, the quotient, the
  remainder `0` (ghosts `122`–`124`); `P1018`: the task count `n / 512` (ghost `125`).

The lemmas: `P883.congr`, `PSum.congr` (the facts read only their ghosts), `PSum.keep`,
`PSum.write` (across a change of memory that keeps the run's blocks, and the function's own writes
on its stack that miss the first claim's `mu`).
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
  res : g 82 = 0 ∨ g 82 ≠ 0 ∧ ∃ tns, FoldsT c g tns d ∧ MidRun c (sumsBl c g :: blkF c g tns) d

/-- **The buffer allocated**: `P883`, the buffer a block of the run. -/
structure PSum (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  p : P883 c g d
  nle : nM c ≤ nMax
  ne : g 82 ≠ 0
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

/-- **The head** (`c1018`): the buffer zero, the task count `n / 512` (ghost `125`). -/
structure P1018 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  p : PZ kAll c g d
  tasks : g 125 = BitVec.ofNat 64 (nM c / 512)

end

/-! ## The facts read only their ghosts -/

public section

variable [Kraken.Labels] {c : Call} {g g' : Nat → BitVec 64} {d d' : MachineData}

omit [Kraken.Labels] in
theorem blkF_congr {tns : List (BitVec 64 × BitVec 64)} (e : ∀ i < 122, g' i = g i) :
    blkF c g' tns = blkF c g tns := by
  simp only [blkF, blk702_congr fun i hi ↦ e i (by omega), e 107 (by decide), e 108 (by decide)]

omit [Kraken.Labels] in
theorem FoldsT.congr {tns : List (BitVec 64 × BitVec 64)} (h : FoldsT c g tns d)
    (e : ∀ i < 122, g' i = g i) : FoldsT c g' tns d := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, (e 107 (by decide)).trans h2, by rw [e 108 (by decide)]; exact h3,
    by rw [e 108 (by decide)]; exact h4⟩

/-- `P883` reads only ghosts below `122`. -/
theorem P883.congr (h : P883 c g d) (e : ∀ i < 122, g' i = g i) : P883 c g' d := by
  have e' : ∀ i < 107, g' i = g i := fun i hi ↦ e i (by omega)
  have e54 := e 54 (by decide); have e55 := e 55 (by decide); have e60 := e 60 (by decide)
  have e61 := e 61 (by decide); have e62 := e 62 (by decide); have e100 := e 100 (by decide)
  have e101 := e 101 (by decide); have e102 := e 102 (by decide); have e103 := e 103 (by decide)
  have e104 := e 104 (by decide); have e105 := e 105 (by decide); have e106 := e 106 (by decide)
  have e107 := e 107 (by decide); have e108 := e 108 (by decide)
  have e112 := e 112 (by decide); have e113 := e 113 (by decide)
  obtain ⟨tns, hl, h107, hbuf, hfold, hrun⟩ := h.folds
  exact ⟨h.k.congr e, by rw [e61]; exact h.cw, by rw [e62, e60]; exact h.cwLen,
    by rw [e54]; exact h.bw, e55.trans h.bwLen, h.bws, by rw [e103, e104]; exact h.slots0,
    by rw [e105, e106]; exact h.slots1, by rw [e101, slotsBuf_congr e']; exact h.groups,
    by rw [e102, e100]; exact h.groupsLen, ⟨e112.trans h.tls.1, e113.trans h.tls.2⟩,
    ⟨tns, hl, e107.trans h107, by rw [e108]; exact hbuf, by rw [e108]; exact hfold,
      by rw [blk702_congr e', e107, e108]; exact hrun⟩⟩

/-- `PSum` reads only ghosts below `122`. -/
theorem PSum.congr (h : PSum c g d) (e : ∀ i < 122, g' i = g i) : PSum c g' d := by
  obtain ⟨tns, hf, hr⟩ := h.run
  have e82 := e 82 (by decide)
  exact ⟨h.p.congr e, h.nle, by rw [e82]; exact h.ne,
    ⟨tns, hf.congr e, by rw [sumsBl, blkF_congr e, e82]; exact hr⟩⟩

theorem PZ.congr {k : Call → Nat} (h : PZ k c g d) (e : ∀ i < 122, g' i = g i) : PZ k c g' d :=
  ⟨h.1.congr e, by rw [e 82 (by decide)]; exact h.2⟩

end

/-! ## The facts across a change of memory -/

public section

variable [Kraken.Labels] {c : Call} {g : Nat → BitVec 64} {d d' : MachineData}

omit [Kraken.Labels] in
/-- **The folds across a change of memory** that keeps the run's blocks at `c883`. -/
theorem FoldsT.keep {tns : List (BitVec 64 × BitVec 64)} (h : FoldsT c g tns d)
    (hag : AgreeBl (blkF c g tns) d.dmem d'.dmem) : FoldsT c g tns d' := by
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
    fun b hb ↦ hag b (by simp only [blkF, List.mem_append, List.mem_flatMap]; exact .inr ⟨_, hmem, hb⟩)
  exact foldAt_keep (hfold i hi hi') (hbufA.sub (by omega))
    (hbl (tns[i].1, _) (by simp [foldBl])) (hbl (tns[i].2, _) (by simp [foldBl]))

/-- **`PSum` across a change of memory** that keeps the blocks of every run at `d` and the first
claim's `mu`, the runs carried to the new memory. -/
theorem PSum.keep (h : PSum c g d) (hag : ∀ bl, MidRun c bl d → AgreeBl bl d.dmem d'.dmem)
    (hrun : ∀ bl, MidRun c bl d → MidRun c bl d')
    (hmu : AgreeOn d.dmem d'.dmem (BitVec.ofNat 64 (fr c 1560)) (24 * (firstM c).mu.length))
    (hdf : d'.df = false) : PSum c g d' := by
  obtain ⟨tns, hf, hr⟩ := h.run
  exact ⟨h.p.keep hag hrun hmu hdf, h.nle, h.ne,
    ⟨tns, hf.keep ((hag _ hr).of_sub fun b hb ↦ List.mem_cons_of_mem _ hb), hrun _ hr⟩⟩

/-- **The buffer's bytes** across a change of memory that keeps the blocks of every run. -/
theorem PSum.agree_buf (h : PSum c g d) (hag : ∀ bl, MidRun c bl d → AgreeBl bl d.dmem d'.dmem) :
    AgreeOn d.dmem d'.dmem (g 82) (48 * nM c) := by
  obtain ⟨tns, -, hr⟩ := h.run
  exact hag _ hr _ List.mem_cons_self

theorem PZ.keep {k : Call → Nat} (h : PZ k c g d) (hk : k c ≤ 48 * nM c)
    (hag : ∀ bl, MidRun c bl d → AgreeBl bl d.dmem d'.dmem)
    (hrun : ∀ bl, MidRun c bl d → MidRun c bl d')
    (hmu : AgreeOn d.dmem d'.dmem (BitVec.ofNat 64 (fr c 1560)) (24 * (firstM c).mu.length))
    (hdf : d'.df = false) : PZ k c g d' :=
  ⟨h.1.keep hag hrun hmu hdf, fun i hi ↦ (h.1.agree_buf hag i (by omega)).trans (h.2 i hi)⟩

/-- **`PSum` across the function's own writes** on the call's stack, missing `mu`. -/
theorem PZ.write {k : Call → Nat} (he : Entry c) (h : PZ k c g d) (hk48 : k c ≤ 48 * nM c)
    (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratchRet c.m0 c.n p)
    (hmu : AgreeOn d.dmem d'.dmem (BitVec.ofNat 64 (fr c 1560)) (24 * (firstM c).mu.length))
    (hdf : d'.df = false) : PZ k c g d' :=
  h.keep hk48 (fun _ hr ↦ hr.agree_stack he hs hW) (fun _ hr ↦ hr.write he hk hs hW) hmu hdf

end

end ProverX64V3Clmul.KeccakGkr.Prove
