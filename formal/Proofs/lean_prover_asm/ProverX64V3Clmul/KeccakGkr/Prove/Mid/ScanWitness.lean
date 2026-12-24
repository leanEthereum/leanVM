module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanState
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Heavy

/-!
# The scans' and groups' layouts hold at the code's values (x86-64)

The satisfiability witnesses of `ScanState`'s memory facts: a memory at which the two tables' slots'
`Vec`s (`UsizesAt`, `8` bytes an entry) and the groups (`GroupsAt`, `24` bytes an entry: the table,
the slice's pointer into its table's `Vec`, the slice's length) hold, for the model's groups
(`groupsM c`) and slots (`slotsM c k`) of every call whose tables have at most `2^40` weighted slots
(`p702_layout_witness`, hence `P702`'s and `GrpDone`'s layout facts; `vecB_witness` for phase `b`'s
`Vec`). A layout that misplaced a field (a slice not in its table's `Vec`, a group's words out of
order, `16` bytes an entry) would make them unsatisfiable, and this module would not build.

The memory: table `0`'s slots from `2^61`, table `1`'s from `2^61 + 2^59`, the groups from `2^62`,
each written by `writeBytes` (`wordsByte`: word `m`'s little-endian bytes).

- `usizeAt_writeWords`: a word written reads back as a `usize`; `usizesAt_writeWords`: a list;
- `usizesAt_writeBytes_below`: writes above keep `usize`s;
- `usizesAt_slice`: a slice of a `usize`s list;
- `flatten_slice`: a group of a split is the slice of the list at its offset;
- `groupsAt_writeWords`: the groups' words written, each slice in its table, give `GroupsAt`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime
open ProverAsm.Statement.Commit (UsizeAt)
open ProverAsm.Model.KeccakGkr (slotsUpto splitGroups)

@[expose] public section

/-- Byte `k` of the words `f`: word `k / 8`'s byte `k % 8`, little-endian. -/
def wordsByte (f : Nat → Nat) (k : Nat) : UInt8 :=
  (LeanVM.Protocol.KeccakHash.wordBytes (f (k / 8)).toUInt64).getD (k % 8) 0

/-- The groups' words: entry `e`'s table, its slice's pointer (`sb` of the table plus `8 · off e`),
its slice's length. -/
def grpWord (gs : List (Nat × List Nat)) (sb : Nat → BitVec 64) (off : Nat → Nat) (m : Nat) : Nat :=
  let x := gs.getD (m / 3) (0, [])
  if m % 3 = 0 then x.1 else if m % 3 = 1 then (sb x.1 + BitVec.ofNat 64 (8 * off (m / 3))).toNat
  else x.2.length

/-- The offset of group `i` of a split: the slots of the groups before it. -/
def grpOff (L : List (List Nat)) (i : Nat) : Nat := ((L.take i).flatten).length

end

public section

theorem getD_of_lt {α : Type} (l : List α) (x : α) {i : Nat} (h : i < l.length) :
    l.getD i x = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

theorem length_wordBytes8 (w : UInt64) : (LeanVM.Protocol.KeccakHash.wordBytes w).length = 8 := by
  simp [LeanVM.Protocol.KeccakHash.wordBytes]

/-! ## Words written -/

/-- **A word written reads back** as a `usize`: word `m` of `f` from `a`, within the `N` bytes. -/
theorem usizeAt_writeWords {d : DataMem} {a : BitVec 64} {f : Nat → Nat} {N m n : Nat}
    (hN : N ≤ 2 ^ 64) (hm : 8 * m + 8 ≤ N) (hf : f m = n) (hn : n < 2 ^ 64) :
    UsizeAt (writeBytes d a (wordsByte f) N) (a + BitVec.ofNat 64 (8 * m)) n := by
  refine ⟨hn, fun j hj ↦ ?_⟩
  have hj8 : j < 8 := by rw [length_wordBytes8] at hj; exact hj
  have hoff : (a + BitVec.ofNat 64 (8 * m) + BitVec.ofNat 64 j - a).toNat = 8 * m + j := by
    rw [BitVec.add_assoc, BitVec.add_comm a, BitVec.add_sub_cancel, ← BitVec.ofNat_add,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [get?_writeBytes _ _ _ _ _ hN, hoff, ite_eq_left (by omega), wordsByte,
    show (8 * m + j) / 8 = m by omega, show (8 * m + j) % 8 = j by omega, hf, getD_of_lt _ _ (by rw [length_wordBytes8]; exact hj8)]

/-- **A list written reads back**: the `usize`s `xs` from `a`. -/
theorem usizesAt_writeWords {d : DataMem} {a : BitVec 64} {xs : List Nat}
    (hw : a.toNat + 8 * xs.length ≤ 2 ^ 64) (hx : ∀ x ∈ xs, x < 2 ^ 64) :
    UsizesAt (writeBytes d a (wordsByte fun m ↦ xs.getD m 0) (8 * xs.length)) a xs :=
  ⟨hw, fun i hi ↦ usizeAt_writeWords (by omega) (by omega)
    (by rw [getD_of_lt _ _ hi]) (hx _ (List.getElem_mem hi))⟩

/-- **Writes above keep `usize`s**: the `N` bytes from `a`, all above the `usize`s from `p`. -/
theorem usizesAt_writeBytes_below {d : DataMem} {p a : BitVec 64} {xs : List Nat} {f : Nat → UInt8}
    {N : Nat} (h : UsizesAt d p xs) (hpa : p.toNat + 8 * xs.length ≤ a.toNat)
    (haN : a.toNat + N ≤ 2 ^ 64) : UsizesAt (writeBytes d a f N) p xs := by
  refine ⟨h.1, fun i hi ↦ ⟨(h.2 i hi).1, fun j hj ↦ ?_⟩⟩
  have hj8 : j < 8 := by rw [length_wordBytes8] at hj; exact hj
  have hq : (p + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j).toNat = p.toNat + 8 * i + j := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 8 * i + j < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hsub : (p + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j - a).toNat =
      2 ^ 64 - a.toNat + (p.toNat + 8 * i + j) := by
    rw [BitVec.toNat_sub, hq, Nat.mod_eq_of_lt (by omega)]
  rw [get?_writeBytes _ _ _ _ _ (by omega), hsub, ite_eq_right (by omega)]
  exact (h.2 i hi).2 j hj

/-- **A slice of `usize`s**: `m` of them from entry `o`. -/
theorem usizesAt_slice {d : DataMem} {a : BitVec 64} {xs : List Nat} {o m : Nat}
    (h : UsizesAt d a xs) (hom : o + m ≤ xs.length) :
    UsizesAt d (a + BitVec.ofNat 64 (8 * o)) ((xs.drop o).take m) := by
  have hlen : ((xs.drop o).take m).length = m := by simp; omega
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [hlen, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := Nat.mod_le (a.toNat + 8 * o % 2 ^ 64) (2 ^ 64)
    have := Nat.mod_le (8 * o) (2 ^ 64)
    have := h.1
    omega
  · rw [hlen] at hi
    have hx := h.2 (o + i) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * o + 8 * i = 8 * (o + i) by omega]
    simp only [List.getElem_take, List.getElem_drop]
    exact hx

/-- **A group of a split** is the slice of the list at its offset (`grpOff`). -/
theorem flatten_slice {L : List (List Nat)} {l : List Nat} (hL : L.flatten = l) {i : Nat}
    (hi : i < L.length) :
    L[i] = (l.drop (grpOff L i)).take L[i].length ∧ grpOff L i + L[i].length ≤ l.length := by
  have hs : L = L.take i ++ L[i] :: L.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have h2 : l = (L.take i).flatten ++ (L[i] ++ (L.drop (i + 1)).flatten) := calc
    l = L.flatten := hL.symm
    _ = (L.take i ++ L[i] :: L.drop (i + 1)).flatten := by rw [← hs]
    _ = _ := by rw [List.flatten_append, List.flatten_cons]
  unfold grpOff
  constructor
  · conv_rhs => rw [h2]
    simp
  · rw [h2]
    simp

end

/-! ## The groups -/

public section

/-- **The groups' words written**, each group's slice in its table's `Vec` at its offset, give
`GroupsAt`. -/
theorem groupsAt_writeWords {d0 : DataMem} {a : BitVec 64} {gs : List (Nat × List Nat)}
    {sb : Nat → BitVec 64} {len : Nat → Nat} {off : Nat → Nat}
    (hw : a.toNat + 24 * gs.length ≤ 2 ^ 64)
    (hk : ∀ x ∈ gs, x.1 < 2 ^ 64 ∧ x.2.length < 2 ^ 64)
    (hs : ∀ i (hi : i < gs.length), off i + gs[i].2.length ≤ len gs[i].1 ∧
      UsizesAt (writeBytes d0 a (wordsByte (grpWord gs sb off)) (24 * gs.length))
        (sb gs[i].1 + BitVec.ofNat 64 (8 * off i)) gs[i].2) :
    GroupsAt (writeBytes d0 a (wordsByte (grpWord gs sb off)) (24 * gs.length)) a gs sb len := by
  refine ⟨hw, fun i hi ↦ ⟨_, off i, rfl, (hs i hi).1, ?_, ?_, ?_, (hs i hi).2⟩⟩
  · have hx := hk _ (List.getElem_mem hi)
    rw [show 24 * i = 8 * (3 * i) by omega]
    refine usizeAt_writeWords (by omega) (by omega) ?_ hx.1
    simp [grpWord, show 3 * i / 3 = i by omega, show 3 * i % 3 = 0 by omega, List.getElem?_eq_getElem hi]
  · rw [show 24 * i + 8 = 8 * (3 * i + 1) by omega]
    refine usizeAt_writeWords (by omega) (by omega) ?_ (BitVec.isLt _)
    simp [grpWord, show (3 * i + 1) / 3 = i by omega, show (3 * i + 1) % 3 = 1 by omega,
      List.getElem?_eq_getElem hi]
  · have hx := hk _ (List.getElem_mem hi)
    rw [show 24 * i + 16 = 8 * (3 * i + 2) by omega]
    refine usizeAt_writeWords (by omega) (by omega) ?_ hx.2
    simp [grpWord, show (3 * i + 2) / 3 = i by omega, show (3 * i + 2) % 3 = 2 by omega,
      List.getElem?_eq_getElem hi]

end

/-! ## The witness at the model's slots and groups -/

@[expose] public section

/-- The tables' buffers: table `0`'s from `2^61`, table `1`'s from `2^61 + 2^59`. -/
def scSb (k : Nat) : BitVec 64 :=
  if k = 0 then BitVec.ofNat 64 (2 ^ 61) else BitVec.ofNat 64 (2 ^ 61 + 2 ^ 59)

/-- The groups' offsets: table `0`'s groups of `l0`, then table `1`'s of `l1`. -/
def scOff (l0 l1 : List Nat) (i : Nat) : Nat :=
  if i < (splitGroups l0.length l0).length then grpOff (splitGroups l0.length l0) i
  else grpOff (splitGroups l1.length l1) (i - (splitGroups l0.length l0).length)

/-- The witness's memory: the two tables' slots, then the groups from `2^62`. -/
def scMem (l0 l1 : List Nat) : DataMem :=
  writeBytes
    (writeBytes (writeBytes ∅ (scSb 0) (wordsByte fun m ↦ l0.getD m 0) (8 * l0.length))
      (scSb 1) (wordsByte fun m ↦ l1.getD m 0) (8 * l1.length))
    (BitVec.ofNat 64 (2 ^ 62)) (wordsByte (grpWord (grps 0 l0 ++ grps 1 l1) scSb (scOff l0 l1)))
    (24 * (grps 0 l0 ++ grps 1 l1).length)

end

public section

theorem length_splitGroups (l : List Nat) : (splitGroups l.length l).length ≤ l.length := by
  have h := ProverAsm.Model.KeccakGkr.splitGroups_spec l.length l le_rfl
  have hl : ∀ L : List (List Nat), (∀ g ∈ L, 1 ≤ g.length) → L.length ≤ L.flatten.length := by
    intro L hL
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.length_cons, List.flatten_cons, List.length_append]
      have := hL a List.mem_cons_self
      have := ih fun g hg ↦ hL g (List.mem_cons_of_mem _ hg)
      omega
  have := hl _ fun g hg ↦ (h.2 g hg).1
  rw [h.1] at this
  exact this

theorem toNat_scSb0 : (scSb 0).toNat = 2 ^ 61 := by
  rw [scSb, ite_eq_left rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)]

theorem toNat_scSb1 : (scSb 1).toNat = 2 ^ 61 + 2 ^ 59 := by
  rw [scSb, ite_eq_right (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)]

theorem toNat_scG : (BitVec.ofNat 64 (2 ^ 62)).toNat = 2 ^ 62 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)]

/-- **The layouts hold together**: for slots `l0`, `l1` of at most `2^40` entries each, below
`2^64`, the memory `scMem` holds table `0`'s slots from `2^61`, table `1`'s from `2^61 + 2^59`, and
the groups `grps 0 l0 ++ grps 1 l1` from `2^62`, each a slice of its table's slots. -/
theorem layout_witness {l0 l1 : List Nat} {len : Nat → Nat} (h0 : l0.length ≤ 2 ^ 40)
    (h1 : l1.length ≤ 2 ^ 40) (hx0 : ∀ x ∈ l0, x < 2 ^ 64) (hx1 : ∀ x ∈ l1, x < 2 ^ 64)
    (hl0 : len 0 = l0.length) (hl1 : len 1 = l1.length) :
    UsizesAt (scMem l0 l1) (scSb 0) l0 ∧ UsizesAt (scMem l0 l1) (scSb 1) l1 ∧
      GroupsAt (scMem l0 l1) (BitVec.ofNat 64 (2 ^ 62)) (grps 0 l0 ++ grps 1 l1) scSb len := by
  have hL0 := length_splitGroups l0
  have hL1 := length_splitGroups l1
  have hgl : (grps 0 l0 ++ grps 1 l1).length =
      (splitGroups l0.length l0).length + (splitGroups l1.length l1).length := by simp [grps]
  have hGw : 2 ^ 62 + 24 * (grps 0 l0 ++ grps 1 l1).length ≤ 2 ^ 64 := by rw [hgl]; omega
  -- the slots, written first, kept by the writes above them
  have m0 : UsizesAt (writeBytes ∅ (scSb 0) (wordsByte fun m ↦ l0.getD m 0) (8 * l0.length))
      (scSb 0) l0 := usizesAt_writeWords (by rw [toNat_scSb0]; omega) hx0
  have m01 := usizesAt_writeBytes_below (a := scSb 1) (f := wordsByte fun m ↦ l1.getD m 0)
    (N := 8 * l1.length) m0 (by rw [toNat_scSb0, toNat_scSb1]; omega) (by rw [toNat_scSb1]; omega)
  have m1 : UsizesAt (writeBytes (writeBytes ∅ (scSb 0) (wordsByte fun m ↦ l0.getD m 0)
      (8 * l0.length)) (scSb 1) (wordsByte fun m ↦ l1.getD m 0) (8 * l1.length)) (scSb 1) l1 :=
    usizesAt_writeWords (by rw [toNat_scSb1]; omega) hx1
  have t0 : UsizesAt (scMem l0 l1) (scSb 0) l0 :=
    usizesAt_writeBytes_below m01 (by rw [toNat_scSb0, toNat_scG]; omega) (by rw [toNat_scG]; exact hGw)
  have t1 : UsizesAt (scMem l0 l1) (scSb 1) l1 :=
    usizesAt_writeBytes_below m1 (by rw [toNat_scSb1, toNat_scG]; omega) (by rw [toNat_scG]; exact hGw)
  refine ⟨t0, t1, groupsAt_writeWords (by rw [toNat_scG]; exact hGw) (fun x hx ↦ ?_) fun i hi ↦ ?_⟩
  · -- the groups' tables and lengths are small
    simp only [grps, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · have := (ProverAsm.Model.KeccakGkr.splitGroups_spec l0.length l0 le_rfl).2 y hy
      exact ⟨by show 0 < 2 ^ 64; decide, by show y.length < 2 ^ 64; omega⟩
    · have := (ProverAsm.Model.KeccakGkr.splitGroups_spec l1.length l1 le_rfl).2 y hy
      exact ⟨by show 1 < 2 ^ 64; decide, by show y.length < 2 ^ 64; omega⟩
  · -- group `i`: table `0`'s group `i`, or table `1`'s group `i - |L0|`
    have hflat0 := (ProverAsm.Model.KeccakGkr.splitGroups_spec l0.length l0 le_rfl).1
    have hflat1 := (ProverAsm.Model.KeccakGkr.splitGroups_spec l1.length l1 le_rfl).1
    by_cases hlt : i < (splitGroups l0.length l0).length
    · have hgi : (grps 0 l0 ++ grps 1 l1)[i] = (0, (splitGroups l0.length l0)[i]) := by
        simp only [grps]
        rw [List.getElem_append_left (by simpa using hlt)]
        simp
      obtain ⟨hsl, hle⟩ := flatten_slice hflat0 hlt
      have hoff : scOff l0 l1 i = grpOff (splitGroups l0.length l0) i := by
        rw [scOff, ite_eq_left hlt]
      rw [hgi, hoff]
      refine ⟨by rw [hl0]; exact hle, ?_⟩
      show UsizesAt _ (scSb 0 + _) _
      rw [hsl]
      exact usizesAt_slice t0 hle
    · have hj : i - (splitGroups l0.length l0).length < (splitGroups l1.length l1).length := by
        omega
      have hgi : (grps 0 l0 ++ grps 1 l1)[i] =
          (1, (splitGroups l1.length l1)[i - (splitGroups l0.length l0).length]) := by
        simp only [grps]
        rw [List.getElem_append_right (by simpa using hlt)]
        simp
      obtain ⟨hsl, hle⟩ := flatten_slice hflat1 hj
      have hoff : scOff l0 l1 i =
          grpOff (splitGroups l1.length l1) (i - (splitGroups l0.length l0).length) := by
        rw [scOff, ite_eq_right hlt]
      rw [hgi, hoff]
      refine ⟨by rw [hl1]; exact hle, ?_⟩
      show UsizesAt _ (scSb 1 + _) _
      rw [hsl]
      exact usizesAt_slice t1 hle

end

/-! ## At a call -/

public section

variable [Kraken.Labels]

/-- **`P702`'s and `GrpDone`'s layouts are satisfiable** for every call whose weight tables have
fewer than `2^64` weights and at most `2^40` weighted slots: with the slots' buffers at `scSb`, a
memory holds both tables' `Vec`s and the model's groups `groupsM c`, each a slice of its table's. -/
theorem p702_layout_witness (c : Call) (h0 : (slotsM c 0).length ≤ 2 ^ 40)
    (h1 : (slotsM c 1).length ≤ 2 ^ 40) (hs0 : (cwM c).size < 2 ^ 64)
    (hs1 : c.output.blockWeights.size < 2 ^ 64) :
    ∃ d : DataMem, UsizesAt d (scSb 0) (slotsM c 0) ∧ UsizesAt d (scSb 1) (slotsM c 1) ∧
      GroupsAt d (BitVec.ofNat 64 (2 ^ 62)) (groupsM c) scSb fun k ↦ (slotsM c k).length := by
  have hx0 : ∀ x ∈ slotsM c 0, x < 2 ^ 64 := fun x hx ↦ by
    have h : x < (wM c 0).size / 64 := ProverAsm.Model.KeccakGkr.lt_of_mem_slotsUpto hx
    have := Nat.div_le_self (wM c 0).size 64
    rw [wM_zero] at h this
    omega
  have hx1 : ∀ x ∈ slotsM c 1, x < 2 ^ 64 := fun x hx ↦ by
    have h : x < (wM c 1).size / 64 := ProverAsm.Model.KeccakGkr.lt_of_mem_slotsUpto hx
    have := Nat.div_le_self (wM c 1).size 64
    rw [wM_one] at h this
    omega
  obtain ⟨t0, t1, tg⟩ := layout_witness (len := fun k ↦ (slotsM c k).length) h0 h1 hx0 hx1 rfl rfl
  exact ⟨_, t0, t1, by rw [groupsM_eq]; exact tg⟩

/-- **Phase `b`'s `Vec` is satisfiable**: a memory holds the weighted slots below any slot `s`
(at most `2^40` of them, each below `2^64`) from table `k`'s buffer. -/
theorem vecB_witness (c : Call) (k s : Nat) (hs : (slotsUpto (wM c k) s).length ≤ 2 ^ 40)
    (hx : ∀ x ∈ slotsUpto (wM c k) s, x < 2 ^ 64) :
    ∃ d : DataMem, UsizesAt d (scSb k) (slotsUpto (wM c k) s) := by
  have hb : (scSb k).toNat ≤ 2 ^ 61 + 2 ^ 59 := by
    unfold scSb
    split
    · rw [BitVec.toNat_ofNat]; exact (Nat.mod_le _ _).trans (by decide)
    · rw [BitVec.toNat_ofNat]; exact (Nat.mod_le _ _).trans (by decide)
  exact ⟨_, usizesAt_writeWords (d := ∅) (by omega) hx⟩

/-- **`GrpDone` at the start** of table `0`'s groups: no group yet, any memory; and at table `1`'s
start, table `0`'s groups done. -/
theorem grpDone_start {c : Call} {g : Nat → BitVec 64} {d : MachineData} (h102 : g 102 = 0)
    (h72 : g 72 = slotsBuf g 0) : GrpDone c 0 0 [] g d :=
  ⟨Nat.zero_le _, by rw [groupsM_eq]; simp [tblGroups], groupsAt_nil, h102, Nat.zero_le _,
    by rw [h72]; simp⟩

end

#guard_axioms layout_witness
#guard_axioms p702_layout_witness
#guard_axioms vecB_witness
#guard_axioms grpDone_start
#guard_axioms P702.of_scan
#guard_axioms malloc_stepX
#guard_axioms edge_stepX

end ProverX64V3Clmul.KeccakGkr.Prove
