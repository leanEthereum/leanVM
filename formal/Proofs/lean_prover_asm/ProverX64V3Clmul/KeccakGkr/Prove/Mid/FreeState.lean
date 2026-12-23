module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SeamsKeep
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.FreeRun
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Disp1State

/-!
# `Witness::prove` after `step_sums`' dispatch: the states of the frees and `to_vec` (x86-64)

From `IN_TASK` cleared (`c1153`) to the `AtInstance` stored (`c1239`), the cuts of `Mid.FreeCuts`
carry:

- `FK`: what every cut keeps: `MidK`, the sums (`48 n` bytes at ghost `82`, capacity `81` and
  length `83` both `n`), `committed_weights` (`60`–`62`), the output's `block_weights` (`54`, `55`,
  read bytes of the entry, at least one), the dispatch's thread words;
- the run, its blocks the ones still to free: the folds' (`foldsFrom`), the folds' buffer, table 0's
  and table 1's slots, the groups (`bl1178` to `bl1203`), the ones `FK` reads (`baseBlF`);
- in the folds' loop, each fold's header (`FoldHdr`: its two `Vec`s' capacities and buffers, at
  `0`, `8`, `24`, `32`, as `BitFold::new` lays it out, `ProverX64V3Clmul.BitFold.NewPost`).

`FK.keep`: `FK` across a change of memory that keeps `baseBlF`'s blocks and the first claim's `mu`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Statement (SliceAt F192At ElemsAt)
open ProverAsm.Statement.Commit (UsizeAt off)

@[expose] public section

variable [Kraken.Labels]

/-- The blocks `FK` reads: the run's kept blocks, `committed_weights`', the sums'. -/
def baseBlF (c : Call) (g : Nat → BitVec 64) : List Region :=
  keptBl c g ++ (g 61, 24 * (g 60).toNat) :: capBl (g 82) (g 81) 48

/-- The run's blocks before the groups are freed (`1197`). -/
def bl1197 (c : Call) (g : Nat → BitVec 64) : List Region := capBl (g 101) (g 100) 24 ++ baseBlF c g

/-- Before table 1's slots are freed (`1191`). -/
def bl1191 (c : Call) (g : Nat → BitVec 64) : List Region := capBl (g 105) (g 106) 8 ++ bl1197 c g

/-- Before table 0's slots are freed (`1184`). -/
def bl1184 (c : Call) (g : Nat → BitVec 64) : List Region := capBl (g 103) (g 104) 8 ++ bl1191 c g

/-- Before the folds' buffer is freed (`1178`). -/
def bl1178 (c : Call) (g : Nat → BitVec 64) : List Region := capBl (g 108) (g 107) 56 ++ bl1184 c g

/-- The blocks of the folds from `j` on, their blocks `tns`. -/
def foldsFrom (c : Call) (tns : List (BitVec 64 × BitVec 64)) (j : Nat) : List Region :=
  (((groupsM c).zip tns).drop j).flatMap fun x ↦ foldBl (rowM c x.1) x.2

/-- Group `i`'s row's tables' count, `row.size / 8`. -/
def ncM (c : Call) (i : Nat) : Nat := (rowM c ((groupsM c).getD i (0, []))).size / 8

/-- **A `BitFold`'s header** at `a`: its tables' `Vec`'s capacity `nc` (at `0`) and buffer `T`
(`8`), its nibbles' capacity `24 nc` (`24`) and buffer `N` (`32`). -/
def FoldHdr (d : DataMem) (a : BitVec 64) (nc : Nat) (T N : BitVec 64) : Prop :=
  UsizeAt d a nc ∧ UsizeAt d (off a 8) T.toNat ∧ UsizeAt d (off a 24) (24 * nc) ∧
    UsizeAt d (off a 32) N.toNat

/-- **What every cut from `1153` to `1239` keeps.** -/
structure FK (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  k : MidK c g d
  /-- The sums, `n` entries of two `F192`s (`82` the buffer, `81` the capacity, `83` the
  length, both `n`). -/
  sums : PairsAt (fun _ ↦ True) d.dmem (g 82).toNat (atM c).sums
  sumsLen : (atM c).sums.size = 2 * nM c ∧ g 83 = BitVec.ofNat 64 (nM c) ∧ g 81 = g 83 ∧
    nM c < 2 ^ 58
  cw : SliceAt 24 8 (F192At (fun _ ↦ True)) d.dmem (g 61).toNat (cwM c).toList
  cwLen : g 62 = BitVec.ofNat 64 (cwM c).size ∧ (cwM c).size ≤ (g 60).toNat ∧
    (g 60).toNat < 2 ^ 63
  bw : SliceAt 24 8 (F192At c.Rd) c.m0.dmem (g 54).toNat c.output.blockWeights.toList
  bwLen : g 55 = BitVec.ofNat 64 c.output.blockWeights.size ∧ 0 < c.output.blockWeights.size
  tls : g 112 = c.X.it ∧ g 113 = c.X.tb + BitVec.ofNat 64 c.X.dtp
  /-- The sums' buffer aligned to `8` (`PSum.al`). -/
  sumsAl : (g 82).toNat % 8 = 0

/-- The folds' facts at the loop's start: `tns` their blocks, `g 102` and `g 107` their count, each
fold's header in the buffer `g 108`. -/
structure FoldsH (c : Call) (g : Nat → BitVec 64) (tns : List (BitVec 64 × BitVec 64))
    (d : MachineData) : Prop where
  len : tns.length = (groupsM c).length
  g102 : g 102 = BitVec.ofNat 64 (groupsM c).length
  g107 : g 107 = BitVec.ofNat 64 (groupsM c).length
  buf : (g 108).toNat + 56 * (groupsM c).length ≤ 2 ^ 64
  hdr : ∀ i < (groupsM c).length, FoldHdr d.dmem (g 108 + BitVec.ofNat 64 (56 * i)) (ncM c i)
    (tns.getD i (0, 0)).1 (tns.getD i (0, 0)).2

/-- **`IN_TASK` cleared** (`c1153`). -/
def P1153 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  FK c g d ∧ ∃ tns, FoldsH c g tns d ∧ MidRun c (foldsFrom c tns 0 ++ bl1178 c g) d

/-- **Fold `j`'s head** (`c1165`): the cursor `g 122` its address plus `32`, `g 123` the folds
left, its region's base `g 124`; the run with the folds' blocks from `j` on. -/
def P1165 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  FK c g d ∧ ∃ tns j, FoldsH c g tns d ∧ j < (groupsM c).length ∧
    g 124 = g 108 + BitVec.ofNat 64 (56 * j) ∧ g 123 = BitVec.ofNat 64 ((groupsM c).length - j) ∧
    MidRun c (foldsFrom c tns j ++ bl1178 c g) d

/-- **Fold `j`'s tables freed** (`c1171`): its nibbles' block first. -/
def P1171 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  FK c g d ∧ ∃ tns j, FoldsH c g tns d ∧ j < (groupsM c).length ∧
    g 124 = g 108 + BitVec.ofNat 64 (56 * j) ∧ g 123 = BitVec.ofNat 64 ((groupsM c).length - j) ∧
    MidRun c (((tns.getD j (0, 0)).2, 64 * (24 * ncM c j)) :: foldsFrom c tns (j + 1) ++ bl1178 c g) d

/-- **Fold `j`'s nibbles freed** (`c1177`). -/
def P1177 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  FK c g d ∧ ∃ tns j, FoldsH c g tns d ∧ j < (groupsM c).length ∧
    g 124 = g 108 + BitVec.ofNat 64 (56 * j) ∧ g 123 = BitVec.ofNat 64 ((groupsM c).length - j) ∧
    MidRun c (foldsFrom c tns (j + 1) ++ bl1178 c g) d

/-- A cut from `1178` on, its run's blocks `bl`. -/
def PF (bl : Call → (Nat → BitVec 64) → List Region) (c : Call) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  FK c g d ∧ MidRun c (bl c g) d

/-- `block_weights`' clone (ghost `88`), `24` bytes a weight. -/
def cloneBl (c : Call) (g : Nat → BitVec 64) : Region := (g 88, 24 * c.output.blockWeights.size)

/-- **After `to_vec`'s `malloc`** (`c1215`): the clone (ghost `88`) null, or `8`-aligned and a new
block of the run. -/
def P1215 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  FK c g d ∧ (g 88 ≠ 0 → (g 88).toNat % 8 = 0 ∧ MidRun c (cloneBl c g :: baseBlF c g) d)

/-- **After `to_vec`'s `memcpy`** (`c1222`): the clone a block of the run holding `block_weights`. -/
def P1222 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  FK c g d ∧ g 88 ≠ 0 ∧ MidRun c (cloneBl c g :: baseBlF c g) d ∧
    SliceAt 24 8 (F192At fun _ ↦ True) d.dmem (g 88).toNat c.output.blockWeights.toList

end

/-! ## The facts across a change of memory -/

public section

variable [Kraken.Labels] {c : Call} {g g' : Nat → BitVec 64} {d d' : MachineData}

omit [Kraken.Labels] in
theorem nM_pos : 0 < nM c := Nat.two_pow_pos _

omit [Kraken.Labels] in
/-- The sums' block: `48 n` bytes. -/
theorem capBl_sums (h : g 81 = g 83) (h83 : g 83 = BitVec.ofNat 64 (nM c)) (hn : nM c < 2 ^ 58) :
    capBl (g 82) (g 81) 48 = [(g 82, 48 * nM c)] := by
  have hlt : nM c < 2 ^ 64 := by omega
  have hne : g 81 ≠ 0 := by
    rw [h, h83]; intro h0
    have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
    exact absurd this (Nat.pos_iff_ne_zero.mp nM_pos)
  unfold capBl
  rw [ite_eq_right_of_eq_false _ _ (eq_false hne), h, h83, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

omit [Kraken.Labels] in
/-- **The sums across a change of memory** that keeps their `24` bytes an element. -/
theorem pairsAt_keep {a : Nat} {xs : Array LeanVM.Parameters.E}
    (h : PairsAt (fun _ ↦ True) d.dmem a xs)
    (hag : AgreeOn d.dmem d'.dmem (BitVec.ofNat 64 a) (24 * xs.size)) :
    PairsAt (fun _ ↦ True) d'.dmem a xs := by
  have hg : ∀ i (hi : i < xs.size), xs.getD i 0 = xs.toList[i]'(by simpa using hi) := by
    intro i hi; simp [Array.getD, hi]
  have he : ElemsAt 24 (F192At fun _ ↦ True) d.dmem a xs.toList :=
    ⟨by simpa using h.1, fun i hi ↦ by
      have hi' : i < xs.size := by simpa using hi
      rw [← hg i hi']; exact h.2 i hi'⟩
  have he' := elemsE_copy he he.1 fun i hi ↦ hag i (by simpa using hi)
  exact ⟨h.1, fun i hi ↦ by rw [hg i hi]; exact he'.2 i (by simpa using hi)⟩

/-- **`FK` across a change of memory** that keeps the run's kept blocks, `committed_weights`' and
the sums' blocks, and the first claim's `mu`. -/
theorem FK.keep (h : FK c g d) (hk : AgreeBl (keptBl c g) d.dmem d'.dmem)
    (hcw : AgreeOn d.dmem d'.dmem (g 61) (24 * (g 60).toNat))
    (hs : AgreeOn d.dmem d'.dmem (g 82) (48 * nM c))
    (hmu : AgreeOn d.dmem d'.dmem (BitVec.ofNat 64 (fr c 1560)) (24 * (firstM c).mu.length))
    (hdf : d'.df = false) : FK c g d' :=
  { h with
    k := h.k.keep hk hmu hdf
    sums := pairsAt_keep h.sums (by rw [toNat_ofNat_eq, h.sumsLen.1]; exact hs.mono (by omega))
    cw := sliceE_keepCap h.cw (by simpa using h.cwLen.2.1) hcw }

omit [Kraken.Labels] in
/-- `FoldHdr` across a change of memory that keeps its `40` bytes. -/
theorem FoldHdr.keep {a T N : BitVec 64} {nc : Nat} (h : FoldHdr d.dmem a nc T N)
    (ha : AgreeOn d.dmem d'.dmem a 40) : FoldHdr d'.dmem a nc T N :=
  ⟨usizeAt_keep h.1 (ha.mono (by omega)), usizeAt_keep h.2.1 (ha.sub (by omega)),
    usizeAt_keep h.2.2.1 (ha.sub (by omega)), usizeAt_keep h.2.2.2 (ha.sub (by omega))⟩

omit [Kraken.Labels] in
/-- The folds' headers across a change of memory that keeps the folds' buffer. -/
theorem FoldsH.keep {tns : List (BitVec 64 × BitVec 64)} (h : FoldsH c g tns d)
    (hag : AgreeBl (capBl (g 108) (g 107) 56) d.dmem d'.dmem) : FoldsH c g tns d' := by
  have hn64 : (groupsM c).length < 2 ^ 64 := by have := h.buf; omega
  have hA : AgreeOn d.dmem d'.dmem (g 108) (56 * (groupsM c).length) :=
    agreeOn_capBl hag (by rw [h.g107, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64])
  exact { h with hdr := fun i hi ↦ (h.hdr i hi).keep (hA.sub (by omega)) }


/-- **`FK` across a change of memory** that keeps `baseBlF`'s blocks and the first claim's `mu`. -/
theorem FK.keepB (h : FK c g d) (hag : AgreeBl (baseBlF c g) d.dmem d'.dmem)
    (hmu : AgreeOn d.dmem d'.dmem (BitVec.ofNat 64 (fr c 1560)) (24 * (firstM c).mu.length))
    (hdf : d'.df = false) : FK c g d' :=
  h.keep (hag.of_sub fun _ hb ↦ List.mem_append_left _ hb)
    (hag _ (List.mem_append_right _ List.mem_cons_self))
    (hag _ (List.mem_append_right _ (List.mem_cons_of_mem _ (by
      rw [capBl_sums h.sumsLen.2.2.1 h.sumsLen.2.1 h.sumsLen.2.2.2]; exact List.mem_singleton_self _))))
    hmu hdf

/-- **The first claim's `mu`** from the frame's bytes `16` to `2016` (region `0`'s). -/
theorem mu_of_frame (he : Entry c) {dd dd' : DataMem}
    (h : AgreeOn dd dd' (c.base + BitVec.ofNat 64 16) 2000) :
    AgreeOn dd dd' (BitVec.ofNat 64 (fr c 1560)) (24 * (firstM c).mu.length) := by
  have hl : (firstM c).mu.length = 16 := muM_length he
  rw [ofNat_fr, hl, show (1560 + 16 : Nat) = 16 + 1560 from rfl, ← add_add_ofNat]
  exact h.sub (by omega)

omit [Kraken.Labels] in
/-- `MidK` reads only ghosts below `84`. -/
theorem MidK.congr84 (h : MidK c g d) (e : ∀ i < 84, g' i = g i) : MidK c g' d := by
  have e30 := e 30 (by decide); have e31 := e 31 (by decide); have e56 := e 56 (by decide)
  have e35 := e 35 (by decide); have e36 := e 36 (by decide); have e37 := e 37 (by decide)
  have e38 := e 38 (by decide); have e39 := e 39 (by decide); have e43 := e 43 (by decide)
  have e51 := e 51 (by decide); have e52 := e 52 (by decide); have e53 := e 53 (by decide)
  exact ⟨h.df, e30.trans h.g30, e31.trans h.g31, e56.trans h.g56, by rw [e36]; exact h.seg,
    e37.trans h.segLen, by rw [e35]; exact h.segCap, fun h0 ↦ e35.trans (h.segCap0 h0),
    by rw [e38]; exact h.point, by rw [e39]; exact h.pointLen, by rw [e43]; exact h.clone,
    h.weightsLen, h.mu, by rw [e52]; exact h.eq, by rw [e53, e51]; exact h.eqLen, h.value⟩

/-- The ghosts the facts read: below `84` (and `100`–`121` for the loop's). -/
abbrev KeepG (g g' : Nat → BitVec 64) : Prop := ∀ i < 122, (i < 84 ∨ 89 < i) → g' i = g i

omit [Kraken.Labels] in
theorem baseBlF_congr (e : KeepG g g') : baseBlF c g' = baseBlF c g := by
  simp only [baseBlF, keptBl, segBl, capBl, e 35 (by decide) (by decide), e 36 (by decide) (by decide),
    e 38 (by decide) (by decide), e 43 (by decide) (by decide), e 51 (by decide) (by decide),
    e 52 (by decide) (by decide), e 60 (by decide) (by decide), e 61 (by decide) (by decide),
    e 81 (by decide) (by decide), e 82 (by decide) (by decide)]

/-- `FK` reads only the ghosts `KeepG` keeps. -/
theorem FK.congr (h : FK c g d) (e : KeepG g g') : FK c g' d := by
  have e' : ∀ i, i < 84 → g' i = g i := fun i hi ↦ e i (by omega) (.inl hi)
  exact ⟨h.k.congr84 e', by rw [e' 82 (by decide)]; exact h.sums,
    by rw [e' 83 (by decide), e' 81 (by decide)]; exact h.sumsLen,
    by rw [e' 61 (by decide)]; exact h.cw, by rw [e' 62 (by decide), e' 60 (by decide)]; exact h.cwLen,
    by rw [e' 54 (by decide)]; exact h.bw, by rw [e' 55 (by decide)]; exact h.bwLen,
    by rw [e 112 (by decide) (by decide), e 113 (by decide) (by decide)]; exact h.tls,
    by rw [e' 82 (by decide)]; exact h.sumsAl⟩

omit [Kraken.Labels] in
/-- The folds' facts read only ghosts below `122`. -/
theorem FoldsH.congr {tns : List (BitVec 64 × BitVec 64)} (h : FoldsH c g tns d)
    (e : ∀ i < 122, g' i = g i) : FoldsH c g' tns d := by
  exact ⟨h.len, by rw [e 102 (by decide)]; exact h.g102, by rw [e 107 (by decide)]; exact h.g107,
    by rw [e 108 (by decide)]; exact h.buf, by rw [e 108 (by decide)]; exact h.hdr⟩

omit [Kraken.Labels] in
theorem bl1178_congr (e : ∀ i < 122, g' i = g i) : bl1178 c g' = bl1178 c g := by
  simp only [bl1178, bl1184, bl1191, bl1197, baseBlF_congr (fun i hi _ ↦ e i hi),
    e 100 (by decide), e 101 (by decide), e 103 (by decide), e 104 (by decide), e 105 (by decide),
    e 106 (by decide), e 107 (by decide), e 108 (by decide)]


/-- **`block_weights` is not empty** at `c883`: `64 · 2^slot_log` weights (`P883.bws`), so that
`FK.bwLen` holds from there and `to_vec` allocates. -/
theorem P883.bwPos (h : P883 c g d) : 0 < c.output.blockWeights.size := by
  rw [h.bws]; exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)

end

end ProverX64V3Clmul.KeccakGkr.Prove
