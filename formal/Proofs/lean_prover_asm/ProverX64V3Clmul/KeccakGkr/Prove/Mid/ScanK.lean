module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Disp1State
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanModel

/-!
# `Witness::prove`'s slot scans and groups: the facts every cut keeps (x86-64)

From `slot_weights`' return (`c267`) to the groups built (`c702`) every cut of `ScanCuts` keeps
`ScanK c ex`: `MidK`, `committed_weights` (ghosts `60` to `62`) and the output's `block_weights`
(`54`, `55`), and the run with the blocks `scanBl c g ex`: the kept ones (`keptBl`),
`committed_weights`', then `ex`, the blocks the scans allocated so far:

- `tblBl g k`: table `k`'s slots' `Vec` (`capBl` of buffer `slotsBuf g k`, capacity `slotsCap g k`,
  `8` bytes an entry);
- `grpBl g`: the groups' `Vec` (buffer `101`, capacity `100`, `24` bytes an entry);
- `preBl g k`: the tables before table `k`'s.

Table `k`'s weights are `wM c k` (table `0` `committed_weights`, buffer `61`; table `1` the
output's `block_weights`, buffer `54`: `wBuf g k`), its count of weighted slots so far `slotsCnt g k`
(ghost `67` or `70`). `TblDone c k`: table `k` scanned, its `Vec` holds `slotsM c k`.

The lemmas: `blk702_eq` (`P702`'s blocks are `scanBl`'s), `ScanK.congr` (only ghosts below `64`),
`ScanK.keep`, `ScanK.write` (across the function's writes on the stack), `ScanK.sub` (fewer blocks),
`TblDone.keep`, `TblDone.congr`, the layouts `usizesAt_nil`, `usizesAt_snoc`, `groupsAt_nil`,
`groupsAt_snoc`, and the model's `groupsM_eq` (the groups: table `0`'s, then table `1`'s).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Statement (SliceAt F192At)
open ProverAsm.Statement.Commit (UsizeAt)
open ProverAsm.Model.KeccakGkr (slotsUpto slotW grpSize splitGroups)

@[expose] public section

/-! ## Tables and blocks -/

/-- Table `k`'s weights. -/
abbrev wM [Kraken.Labels] (c : Call) (k : Nat) : Array LeanVM.Parameters.E := (wtsM c).getD k #[]

/-- Table `k`'s slots: `64` weights each. -/
abbrev nSlots [Kraken.Labels] (c : Call) (k : Nat) : Nat := (wM c k).size / 64

/-- Table `k`'s weights' buffer: `committed_weights`' (`61`) or `block_weights`' (`54`). -/
def wBuf (g : Nat → BitVec 64) (k : Nat) : BitVec 64 := if k = 0 then g 61 else g 54

/-- Table `k`'s slots' capacity: ghost `104` or `106`. -/
def slotsCap (g : Nat → BitVec 64) (k : Nat) : BitVec 64 := if k = 0 then g 104 else g 106

/-- Table `k`'s count of weighted slots: ghost `67` or `70`. -/
def slotsCnt (g : Nat → BitVec 64) (k : Nat) : BitVec 64 := if k = 0 then g 67 else g 70

/-- Table `k`'s slots' block. -/
def tblBl (g : Nat → BitVec 64) (k : Nat) : List Region := capBl (slotsBuf g k) (slotsCap g k) 8

/-- The tables' blocks before table `k`'s. -/
def preBl (g : Nat → BitVec 64) (k : Nat) : List Region := if k = 0 then [] else tblBl g 0

/-- The groups' block. -/
def grpBl (g : Nat → BitVec 64) : List Region := capBl (g 101) (g 100) 24

/-- The scans' blocks: the kept ones, `committed_weights`', then `ex`. -/
def scanBl [Kraken.Labels] (c : Call) (g : Nat → BitVec 64) (ex : List Region) : List Region :=
  keptBl c g ++ (g 61, 24 * (g 60).toNat) :: ex

/-- **The facts every scan's cut keeps**, the scans' blocks `ex`. -/
structure ScanK [Kraken.Labels] (c : Call) (ex : List Region) (g : Nat → BitVec 64)
    (d : MachineData) : Prop where
  k : MidK c g d
  run : MidRun c (scanBl c g ex) d
  /-- `committed_weights` (as `P267.cw`). -/
  cw : SliceAt 24 8 (F192At (fun _ ↦ True)) d.dmem (g 61).toNat (cwM c).toList
  cwLen : g 62 = BitVec.ofNat 64 (cwM c).size ∧ (cwM c).size ≤ (g 60).toNat ∧
    (g 60).toNat < 2 ^ 63
  /-- The output's `block_weights`, read bytes. -/
  bw : SliceAt 24 8 (F192At c.Rd) c.m0.dmem (g 54).toNat c.output.blockWeights.toList
  bwLen : g 55 = BitVec.ofNat 64 c.output.blockWeights.size

/-- **Table `k` scanned**: its `Vec` (`slotsBuf`, `slotsCap`) holds its weighted slots, their count
`slotsCnt`. -/
structure TblDone [Kraken.Labels] (c : Call) (k : Nat) (g : Nat → BitVec 64) (d : MachineData) :
    Prop where
  slots : UsizesAt d.dmem (slotsBuf g k) (slotsM c k)
  le : (slotsM c k).length ≤ (slotsCap g k).toNat
  cnt : slotsCnt g k = BitVec.ofNat 64 (slotsM c k).length

/-- The tables before table `k`, scanned. -/
def Prior [Kraken.Labels] (c : Call) (k : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∀ j < k, TblDone c j g d

/-- Table `k`'s groups of the slots `l`. -/
def grps (k : Nat) (l : List Nat) : List (Nat × List Nat) := (splitGroups l.length l).map (k, ·)

/-- Table `k`'s groups. -/
def tblGroups [Kraken.Labels] (c : Call) (k : Nat) : List (Nat × List Nat) := grps k (slotsM c k)

end

/-! ## The model -/

public section

variable [Kraken.Labels] {c : Call}

theorem wM_zero : wM c 0 = cwM c := rfl

theorem wM_one : wM c 1 = c.output.blockWeights := rfl

theorem slotsM_eq (k : Nat) : slotsM c k = slotsUpto (wM c k) (nSlots c k) := rfl

/-- **The groups**: table `0`'s, then table `1`'s. -/
theorem groupsM_eq : groupsM c = tblGroups c 0 ++ tblGroups c 1 := by
  rw [groupsM, ProverAsm.Model.KeccakGkr.stepGroups, show (wtsM c).length = 2 from rfl,
    show List.range 2 = [0, 1] from rfl]
  simp [tblGroups, grps, slotsM]

omit [Kraken.Labels] in
theorem grps_nil (k : Nat) : grps k [] = [] := by
  simp [grps, ProverAsm.Model.KeccakGkr.splitGroups_nil]

omit [Kraken.Labels] in
/-- **A group off the slots left** `l.drop j`: its first `grpSize` of them. -/
theorem grps_drop {k : Nat} {l : List Nat} {j : Nat} (hj : j < l.length) :
    grps k (l.drop j) = (k, (l.drop j).take (grpSize (l.length - j))) ::
      grps k (l.drop (j + grpSize (l.length - j))) := by
  have hne : l.drop j ≠ [] := by simp; omega
  have hlen : (l.drop j).length = l.length - j := List.length_drop
  unfold grps
  rw [ProverAsm.Model.KeccakGkr.splitGroups_step hne, List.map_cons, hlen, List.drop_drop]

end

/-! ## The blocks -/

public section

variable [Kraken.Labels] {c : Call} {g g' : Nat → BitVec 64} {d d' : MachineData}

omit [Kraken.Labels] in
theorem capBl_of_ne {p cap : BitVec 64} {size : Nat} (h : cap ≠ 0) :
    capBl p cap size = [(p, size * cap.toNat)] := by
  rw [capBl, ite_eq_right_of_eq_false _ _ (eq_false h)]

omit [Kraken.Labels] in
theorem capBl_zero {p : BitVec 64} {size : Nat} : capBl p 0 size = [] := by
  simp [capBl]

/-- `P702`'s blocks are the scans' with the tables' and the groups'. -/
theorem blk702_eq : blk702 c g = scanBl c g (tblBl g 0 ++ tblBl g 1 ++ grpBl g) := by
  simp [blk702, scanBl, tblBl, grpBl, slotsBuf, slotsCap, List.append_assoc]

theorem keptBl_sub_scanBl {ex : List Region} : ∀ b ∈ keptBl c g, b ∈ scanBl c g ex :=
  fun _ hb ↦ List.mem_append_left _ hb

theorem segBl_scanBl {ex : List Region} : ∀ b ∈ segBl c g, b ∈ scanBl c g ex := fun b hb ↦ by
  simp [scanBl, keptBl, hb]

theorem cw_scanBl {ex : List Region} : (g 61, 24 * (g 60).toNat) ∈ scanBl c g ex := by
  simp [scanBl]

theorem ex_scanBl {ex : List Region} : ∀ b ∈ ex, b ∈ scanBl c g ex := fun b hb ↦ by
  simp [scanBl, hb]

/-- The scans' blocks with fewer extra blocks. -/
theorem scanBl_sublist {ex ex' : List Region} (h : ex'.Sublist ex) :
    (scanBl c g ex').Sublist (scanBl c g ex) :=
  List.Sublist.append_left (h.cons_cons _) _

omit [Kraken.Labels] in
/-- `MidK` reads only ghosts below `64`. -/
theorem MidK.congr64 (h : MidK c g d) (e : ∀ i < 64, g' i = g i) : MidK c g' d := by
  have e30 := e 30 (by decide); have e31 := e 31 (by decide); have e56 := e 56 (by decide)
  have e35 := e 35 (by decide); have e36 := e 36 (by decide); have e37 := e 37 (by decide)
  have e38 := e 38 (by decide); have e39 := e 39 (by decide); have e43 := e 43 (by decide)
  have e51 := e 51 (by decide); have e52 := e 52 (by decide); have e53 := e 53 (by decide)
  exact ⟨h.df, e30.trans h.g30, e31.trans h.g31, e56.trans h.g56, by rw [e36]; exact h.seg,
    e37.trans h.segLen, by rw [e35]; exact h.segCap, fun h0 ↦ e35.trans (h.segCap0 h0),
    by rw [e38]; exact h.point, by rw [e39]; exact h.pointLen, by rw [e43]; exact h.clone,
    h.weightsLen, h.mu, by rw [e52]; exact h.eq, by rw [e53, e51]; exact h.eqLen, h.value⟩

omit [Kraken.Labels] in
theorem keptBl_congr64 (e : ∀ i < 64, g' i = g i) : keptBl c g' = keptBl c g := by
  simp only [keptBl, segBl, e 35 (by decide), e 36 (by decide), e 38 (by decide),
    e 43 (by decide), e 51 (by decide), e 52 (by decide)]

theorem scanBl_congr {ex : List Region} (e : ∀ i < 64, g' i = g i) :
    scanBl c g' ex = scanBl c g ex := by
  simp only [scanBl, keptBl_congr64 e, e 60 (by decide), e 61 (by decide)]

end

/-! ## `ScanK` -/

public section

variable [Kraken.Labels] {c : Call} {g g' : Nat → BitVec 64} {d d' : MachineData}
  {ex ex' : List Region}

/-- `ScanK` reads only ghosts below `64`. -/
theorem ScanK.congr (h : ScanK c ex g d) (e : ∀ i < 64, g' i = g i) : ScanK c ex g' d := by
  have e54 := e 54 (by decide); have e55 := e 55 (by decide); have e60 := e 60 (by decide)
  have e61 := e 61 (by decide); have e62 := e 62 (by decide)
  exact ⟨h.k.congr64 e, by rw [scanBl_congr e]; exact h.run, by rw [e61]; exact h.cw,
    by rw [e62, e60]; exact h.cwLen, by rw [e54]; exact h.bw, e55.trans h.bwLen⟩

/-- `ScanK` with fewer blocks. -/
theorem ScanK.sub (h : ScanK c ex g d) (hs : ex'.Sublist ex) : ScanK c ex' g d :=
  { h with run := h.run.sublist (scanBl_sublist hs) }

/-- `ScanK` with the blocks reordered. -/
theorem ScanK.perm (h : ScanK c ex g d) (hp : ex.Perm ex') : ScanK c ex' g d :=
  { h with run := h.run.perm1 (List.Perm.append_left _ (hp.cons _)) }

/-- **`ScanK` across a change of memory** that keeps the scans' blocks and the first claim's `mu`,
with the run at the new memory. -/
theorem ScanK.keep (h : ScanK c ex g d) (hag : AgreeBl (scanBl c g ex) d.dmem d'.dmem)
    (hmu : AgreeOn d.dmem d'.dmem (BitVec.ofNat 64 (fr c 1560)) (24 * (firstM c).mu.length))
    (hdf : d'.df = false) (hrun : MidRun c (scanBl c g ex) d') : ScanK c ex g d' :=
  { h with
    k := h.k.keep (hag.of_sub keptBl_sub_scanBl) hmu hdf
    run := hrun
    cw := sliceE_keepCap h.cw (by simpa using h.cwLen.2.1) (hag (g 61, 24 * (g 60).toNat) cw_scanBl) }

/-- **`ScanK` across the function's own writes** `W` on the call's stack, missing the first claim's
`mu`. -/
theorem ScanK.write (he : Entry c) (h : ScanK c ex g d) (hk : Kept d.dmem d'.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratchRet c.m0 c.n p)
    (hmu : AgreeOn d.dmem d'.dmem (BitVec.ofNat 64 (fr c 1560)) (24 * (firstM c).mu.length))
    (hdf : d'.df = false) : ScanK c ex g d' :=
  h.keep (h.run.agree_stack he hs hW) hmu hdf (h.run.write he hk hs hW)

/-- The scans' run as `Steps`' `PV` (for `malloc_step`, `memcpy_step`). -/
theorem ScanK.pv (h : ScanK c ex g d) : PV c (scanBl c g ex) [] g d := h.k.pv h.run

end

/-! ## Layouts -/

public section

variable {d d' : DataMem}

theorem usizesAt_nil {a : BitVec 64} : UsizesAt d a [] :=
  ⟨by have := a.isLt; simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]; omega,
    fun i hi ↦ absurd hi (by simp)⟩

/-- **A pushed `usize`**: the `usize`s `xs` kept, `x` at entry `xs.length`. -/
theorem usizesAt_snoc {a : BitVec 64} {xs : List Nat} {x : Nat} (h : UsizesAt d a xs)
    (hag : AgreeOn d d' a (8 * xs.length)) (hx : UsizeAt d' (a + BitVec.ofNat 64 (8 * xs.length)) x)
    (hw : a.toNat + 8 * (xs.length + 1) ≤ 2 ^ 64) : UsizesAt d' a (xs ++ [x]) := by
  refine ⟨by simpa using hw, fun i hi ↦ ?_⟩
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < xs.length
  · rw [List.getElem_append_left hlt]
    exact usizeAt_keep (h.2 i hlt) (hag.sub (by omega))
  · have hi' : i = xs.length := by omega
    subst hi'
    simpa using hx

/-- No group. -/
theorem groupsAt_nil {a : BitVec 64} {sb : Nat → BitVec 64} {len : Nat → Nat} :
    GroupsAt d a [] sb len :=
  ⟨by have := a.isLt; simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]; omega,
    fun i hi ↦ absurd hi (by simp)⟩

/-- **A pushed group** `(k, sl)`: the groups `gs` kept, its words at entry `gs.length`, its slots
`o` entries into table `k`'s. -/
theorem groupsAt_snoc {a : BitVec 64} {gs : List (Nat × List Nat)} {sb : Nat → BitVec 64}
    {len : Nat → Nat} {k o : Nat} {sl : List Nat} (h : GroupsAt d a gs sb len)
    (hag : AgreeOn d d' a (24 * gs.length))
    (hs : ∀ i (hi : i < gs.length), AgreeOn d d' (sb gs[i].1) (8 * len gs[i].1))
    (ho : o + sl.length ≤ len k)
    (h0 : UsizeAt d' (a + BitVec.ofNat 64 (24 * gs.length)) k)
    (h1 : UsizeAt d' (a + BitVec.ofNat 64 (24 * gs.length + 8)) (sb k + BitVec.ofNat 64 (8 * o)).toNat)
    (h2 : UsizeAt d' (a + BitVec.ofNat 64 (24 * gs.length + 16)) sl.length)
    (h3 : UsizesAt d' (sb k + BitVec.ofNat 64 (8 * o)) sl)
    (hw : a.toNat + 24 * (gs.length + 1) ≤ 2 ^ 64) : GroupsAt d' a (gs ++ [(k, sl)]) sb len := by
  refine ⟨by simpa using hw, fun i hi ↦ ?_⟩
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < gs.length
  · obtain ⟨sp, o', hsp, ho', g0, g1, g2, g3⟩ := h.2 i hlt
    simp only [List.getElem_append_left hlt]
    refine ⟨sp, o', hsp, ho', usizeAt_keep g0 (hag.sub (by omega)),
      usizeAt_keep g1 (hag.sub (by omega)), usizeAt_keep g2 (hag.sub (by omega)),
      usizesAt_keep g3 ?_⟩
    rw [hsp]
    exact (hs i hlt).sub (by omega)
  · have hi' : i = gs.length := by omega
    subst hi'
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
    exact ⟨_, o, rfl, ho, h0, h1, h2, h3⟩

end

/-! ## `TblDone` -/

public section

variable [Kraken.Labels] {c : Call} {g g' : Nat → BitVec 64} {d d' : MachineData} {k : Nat}

/-- `TblDone` across a change of memory that keeps the table's block. -/
theorem TblDone.keep (h : TblDone c k g d) (hag : AgreeBl (tblBl g k) d.dmem d'.dmem) :
    TblDone c k g d' :=
  { h with slots := usizesAt_keepCap h.slots h.le hag }

/-- `TblDone` reads only its table's ghosts. -/
theorem TblDone.congr (h : TblDone c k g d) (e : ∀ i ∈ [67, 70, 103, 104, 105, 106], g' i = g i) :
    TblDone c k g' d := by
  have hb : slotsBuf g' k = slotsBuf g k := by
    simp only [slotsBuf, e 103 (by simp), e 105 (by simp)]
  have hc : slotsCap g' k = slotsCap g k := by
    simp only [slotsCap, e 104 (by simp), e 106 (by simp)]
  have hn : slotsCnt g' k = slotsCnt g k := by
    simp only [slotsCnt, e 67 (by simp), e 70 (by simp)]
  exact ⟨hb ▸ h.slots, hc ▸ h.le, hn ▸ h.cnt⟩

omit [Kraken.Labels] in
theorem tblBl_congr (e : ∀ i ∈ [67, 70, 103, 104, 105, 106], g' i = g i) (k : Nat) :
    tblBl g' k = tblBl g k := by
  simp only [tblBl, slotsBuf, slotsCap, e 103 (by simp), e 104 (by simp), e 105 (by simp),
    e 106 (by simp)]

/-- An empty table (capacity `0`, the dangling buffer): scanned. -/
theorem tblDone_empty (h0 : slotsM c k = []) (hn : slotsCnt g k = 0) :
    TblDone c k g d :=
  ⟨by rw [h0]; exact usizesAt_nil, by rw [h0]; simp, by rw [hn, h0]; rfl⟩

end

end ProverX64V3Clmul.KeccakGkr.Prove
