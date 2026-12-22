module

public import ProverAsm.Contract.Bus.BalanceCallees
public import ProverAsm.Witness.Commit

/-!
# `build_leaves`' job invariant holds

`leaves_inv`: one memory `dm` and one job `wy` on which `LeavesInv` holds, so `BuildLeavesJobSpec` is not vacuous;
`leaves_filled`: the job meets `LeavesFilled`. The job has one task, rows `0 .. 16` of its one group, which holds one
block (height `2^4`, sixteen real rows, no terms, not `onto`), no columns, sixteen leaves per side; its level buffers
are nine zeroed regions from `0x20000`. The inputs are the regions `inEnts` (their bytes alone, `reads_of`), the labels
`ProverAsm.Witness.Commit`'s (`F192::ONE` at `0x80370`; `products_into`'s two constants, which that table does not
place, both at `0`, where their bytes, the same, are). The memory is the bytes of a list of apart regions
(`storeAll`), whose layout is checked once (`layOk`).
-/

@[expose] public section

namespace ProverAsm.Witness.Leaves

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Model.Bus.Leaves ProverAsm.Witness.Commit XmssAsm.Witness

/-- The block: side `0` at offset `0`, height `2^4`, sixteen real rows, no terms, not `onto`. -/
def lb : LeafBlock := ⟨0, 0, 4, 16, 0, #[], false⟩

/-- Level `l`'s buffer of side `s`. -/
def base (l s : Nat) : BitVec 64 := BitVec.ofNat 64 (0x20000 + 0x1000 * (3 * l + s))

/-- The inputs: the environment, the captures, the tasks' and groups' `Vec`s and buffers, the block, the columns'
slice (empty), the level pointers, `F192::ONE`, `products_into`'s constants. -/
def inEnts : List Ent := [
  (0x10000, 8, w 0x10100),
  (0x10100, 8, w 0x10200), (0x10108, 8, w 0x10300), (0x10110, 8, w 0x10400), (0x10118, 8, w 0x10500),
  (0x10208, 8, w 0x10600), (0x10210, 8, w 1),
  (0x10600, 8, w 0), (0x10608, 8, w 0), (0x10610, 8, w 16),
  (0x10308, 8, w 0x10700), (0x10310, 8, w 1),
  (0x10708, 8, w 0x10800), (0x10710, 8, w 1),
  (0x10800, 8, w 0), (0x10808, 8, w 8), (0x10810, 8, w 0), (0x10818, 8, w 0), (0x10820, 8, w 0),
  (0x10828, 8, w 4), (0x10830, 8, w 16), (0x10838, 24, (0 : E).toBytes), (0x10850, 1, [0]),
  (0x10408, 8, w 0x10900), (0x10410, 8, w 0),
  (0x10500, 8, w 0x20000), (0x10508, 8, w 0x21000), (0x10510, 8, w 0x22000),
  (0x10518, 8, w 0x23000), (0x10520, 8, w 0x24000), (0x10528, 8, w 0x25000),
  (0x10530, 8, w 0x26000), (0x10538, 8, w 0x27000), (0x10540, 8, w 0x28000),
  (0x80370, 24, (1 : E).toBytes), (0, 32, Statement.Bus.reduceNibbles ++ Statement.Bus.reduceNibbles)]

/-- The level buffers: sixteen leaves, four products of four, one of sixteen, per side. -/
def outRegs : List (BitVec 64 × Nat) := [
  (0x20000, 384), (0x21000, 384), (0x22000, 384), (0x23000, 96), (0x24000, 96), (0x25000, 96),
  (0x26000, 24), (0x27000, 24), (0x28000, 24)]

/-- The level buffers, zeroed. -/
def outEnts : List Ent := outRegs.map fun r ↦ (r.1, r.2, z r.2)

/-- The inputs' regions. -/
def inRegs : List (BitVec 64 × Nat) := inEnts.map fun e ↦ (e.1, e.2.1)

/-- The job. -/
def wy : LeavesJob where
  tasks := [(0, 0, 16)]
  groups := [[lb]]
  cols := []
  lens _ := 16
  data := 0x10000
  c := 0x10100
  tv := 0x10200
  gv := 0x10300
  cv := 0x10400
  pv := 0x10500
  tp := 0x10600
  gp := 0x10700
  cp := 0x10900
  bps _ := 0x10800
  tps _ _ := 8
  cs := []
  bases := base
  ins := inRegs

theorem layOk : LayOk ((inEnts ++ outEnts).map fun e ↦ (e.1, e.2.1)) := by decide +kernel

theorem ents_len : ∀ e ∈ inEnts ++ outEnts, e.2.2.length = e.2.1 := by decide +kernel

/-- The memory. -/
def dm : DataMem := storeAll {} (inEnts ++ outEnts)

theorem hold {e : Ent} (h : e ∈ inEnts ++ outEnts) : HoldsAt dm e.1 e.2.2 :=
  holdsAt_storeAll _ {} ents_len layOk e h

theorem addr_one : addrOf oneLabel = (0x80370 : BitVec 64) := by decide

theorem addr_tables : ∀ t ∈ Statement.Bus.productsIntoRodata, addrOf t.1 = (0 : BitVec 64) ∧ t.2 = Statement.Bus.reduceNibbles ++ Statement.Bus.reduceNibbles := by
  decide

section

variable {d : DataMem} (hI : ∀ e ∈ inEnts, HoldsAt d e.1 e.2.2)
include hI

theorem usizeMem {a : BitVec 64} {n : Nat} (hm : (a, 8, w n) ∈ inEnts) (hn : n < 2 ^ 64) : UsizeAt d a n :=
  ⟨hn, hI _ hm⟩

theorem bytesMem {a : BitVec 64} {bs : List UInt8} (hm : (a, bs.length, bs) ∈ inEnts) : BytesAt d a bs :=
  hI _ hm

/-- **What the job reads**, from the bytes of the regions `inEnts` alone. -/
theorem reads_of : wy.ReadsAt d := by
  refine ⟨usizeMem hI (by decide +revert) (by decide +revert), usizeMem hI (by decide +revert) (by decide +revert),
    usizeMem hI (by decide +revert) (by decide +revert), usizeMem hI (by decide +revert) (by decide +revert), usizeMem hI (by decide +revert) (by decide +revert),
    by unfold NoWrap; decide, by unfold NoWrap; decide, by unfold NoWrap; decide, by unfold NoWrap; decide,
    by unfold NoWrap; decide, by unfold NoWrap; decide,
    usizeMem hI (by decide +revert) (by decide +revert), usizeMem hI (by decide +revert) (by decide +revert), by unfold NoWrap; decide, fun i h ↦ ?_,
    usizeMem hI (by decide +revert) (by decide +revert), usizeMem hI (by decide +revert) (by decide +revert), by unfold NoWrap; decide, fun g h ↦ ?_,
    usizeMem hI (by decide +revert) (by decide +revert), usizeMem hI (by decide +revert) (by decide +revert),
    ⟨by unfold NoWrap; decide, rfl, fun i h ↦ absurd h (by decide +revert)⟩, fun l hl s hs ↦ ?_, ?_, fun t ht ↦ ?_⟩
  · obtain rfl : i = 0 := by simpa [wy] using h
    exact ⟨usizeMem hI (by decide +revert) (by decide +revert), usizeMem hI (by decide +revert) (by decide +revert),
      usizeMem hI (by decide +revert) (by decide +revert)⟩
  · obtain rfl : g = 0 := by simpa [wy] using h
    refine ⟨usizeMem hI (by decide +revert) (by decide +revert), usizeMem hI (by decide +revert) (by decide +revert), by unfold NoWrap; decide +revert, fun j h' ↦ ?_⟩
    obtain rfl : j = 0 := by simpa [wy] using h'
    exact ⟨⟨⟨0, usizeMem hI (by decide +revert) (by decide +revert), usizeMem hI (by decide +revert) (by decide +revert),
        usizeMem hI (by decide +revert) (by decide +revert), by decide +revert, by decide, by decide, by decide⟩,
        fun i h ↦ absurd h (by decide +revert)⟩,
      usizeMem hI (by decide +revert) (by decide +revert), usizeMem hI (by decide +revert) (by decide +revert),
      usizeMem hI (by decide +revert) (by decide +revert), usizeMem hI (by decide +revert) (by decide +revert), bytesMem hI (by decide +revert),
      bytesMem hI (by decide +revert)⟩
  · interval_cases l <;> interval_cases s <;> exact usizeMem hI (by decide +revert) (by decide +revert)
  · rw [addr_one]; exact bytesMem hI (by decide +revert)
  · obtain ⟨ha, hb⟩ := addr_tables t ht
    rw [ha, hb]; exact bytesMem hI (by decide +revert)

end

/-- A byte of an input region is an input. -/
theorem inputs_of {e : Ent} (he : e ∈ inEnts) {j : Nat} (hj : j < e.2.1) :
    InRegions inRegs (e.1 + BitVec.ofNat 64 j) := by
  refine ⟨(e.1, e.2.1), List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
  have hn := layOk.1 (e.1, e.2.1) (List.mem_map.mpr ⟨e, List.mem_append_left _ he, rfl⟩)
  have : e.1 + BitVec.ofNat 64 j - e.1 = BitVec.ofNat 64 j := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp only [InRange, this, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by simp only at hn; omega)]
  exact hj

theorem out_mem : ∀ l < 3, ∀ s < 3, (wy.bases l s, 24 * wy.levelLen l s) ∈ outRegs := by
  intro l hl s hs
  interval_cases l <;> interval_cases s <;> decide

theorem out_regs {l s : Nat} (hl : l < 3) (hs : s < 3) :
    (wy.bases l s, 24 * wy.levelLen l s, z (24 * wy.levelLen l s)) ∈ outEnts :=
  List.mem_map.mpr ⟨_, out_mem l hl s hs, rfl⟩

theorem out_in : ∀ p, InRegions outRegs p → ¬ InRegions inRegs p :=
  regionsApart_of outRegs inRegs (by decide)

theorem one_in {i : Nat} (hi : i < 24) : InRegions inRegs (addrOf oneLabel + BitVec.ofNat 64 i) := by
  rw [addr_one]
  exact inputs_of (e := (0x80370, 24, (1 : E).toBytes)) (by simp [inEnts]) hi

/-- The input regions are mapped and do not wrap around. -/
theorem inputs_mapped : ∀ r ∈ inRegs, Mapped dm r.1 r.2 ∧ NoWrap r.1 r.2 := by
  intro r hr
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
  exact ⟨mapped_of (hold (List.mem_append_left _ he)) e.2.1 (ents_len e (List.mem_append_left _ he)).ge,
    layOk.1 (e.1, e.2.1) (List.mem_map.mpr ⟨e, List.mem_append_left _ he, rfl⟩)⟩

/-- `products_into`'s constants: not wrapping around, aligned, inputs. -/
theorem tables_ok : ∀ t ∈ Statement.Bus.productsIntoRodata, NoWrap (addrOf t.1) t.2.length ∧ (addrOf t.1).toNat % Statement.tableAlign t.1 = 0 ∧
    ∀ i < t.2.length, InRegions inRegs (addrOf t.1 + BitVec.ofNat 64 i) := by
  intro t ht
  obtain ⟨ha, hb⟩ := addr_tables t ht
  refine ⟨by rw [ha, hb]; unfold NoWrap; decide, by rw [ha]; rfl, fun i hi ↦ ?_⟩
  rw [ha]
  rw [hb] at hi
  exact inputs_of (e := (0, 32, Statement.Bus.reduceNibbles ++ Statement.Bus.reduceNibbles)) (by simp [inEnts]) hi

/-- The job's one task copies its one chunk, rows `0 .. 16`, into the sixteen leaves of side `0`. -/
theorem tasks_fit : TasksFit wy.tasks wy.groups wy.lens := by
  intro t ht blk hb z0 hz
  obtain rfl : t = 0 := by simpa [wy] using ht
  simp only [wy, List.getElem_cons_zero, List.getD_cons_zero, List.mem_singleton] at hb hz ⊢
  obtain rfl := hb
  rw [show (16 - 0 + chunk - 1) / chunk = 1 by decide] at hz
  obtain rfl : z0 = 0 := by simpa using hz
  decide

theorem out_ok : ∀ l < 3, ∀ s < 3, NoWrap (wy.bases l s) (24 * wy.levelLen l s) ∧
    ∀ l' < 3, ∀ s' < 3, (l, s) ≠ (l', s') →
      Apart (wy.bases l s) (24 * wy.levelLen l s) (wy.bases l' s') (24 * wy.levelLen l' s') := by
  intro l hl s hs
  refine ⟨?_, fun l' hl' s' hs' hne ↦ ?_⟩
  · unfold NoWrap; interval_cases l <;> interval_cases s <;> decide
  · unfold Apart
    interval_cases l <;> interval_cases s <;> interval_cases l' <;> interval_cases s' <;> first | decide | exact absurd rfl hne

theorem one_noWrap : NoWrap (addrOf oneLabel) 24 := by
  rw [addr_one]; unfold NoWrap; decide

theorem rows_ok : ∀ grp ∈ wy.groups, ∀ blk ∈ grp, blk.rows + 15 < 2 ^ 64 := by
  intro grp hg blk hb
  simp only [wy, List.mem_singleton] at hg
  subst hg
  simp only [List.mem_singleton] at hb
  subst hb
  decide

theorem bases_align : ∀ l < 3, ∀ s < 3, (wy.bases l s).toNat % 8 = 0 := by
  intro l hl s hs
  interval_cases l <;> interval_cases s <;> decide

/-- **`build_leaves`' job invariant holds** on `dm`. -/
theorem leaves_inv : LeavesInv wy dm := by
  refine ⟨reads_of fun e he ↦ hold (List.mem_append_left _ he), fun d' hd ↦ reads_of fun e he j hj ↦ ?_,
    inputs_mapped, fun p ⟨l, hl, s, hs, hp⟩ ↦ ?_, fun i hi ↦ ?_,
    one_noWrap, tables_ok, tasks_fit, rows_ok,
    fun l hl s hs ↦ ⟨?_, (out_ok l hl s hs).1, bases_align l hl s hs, (out_ok l hl s hs).2⟩⟩
  · have hl := ents_len e (List.mem_append_left _ he)
    rw [hd _ (inputs_of he (by omega))]
    exact hold (List.mem_append_left _ he) j hj
  · exact out_in p ⟨_, out_mem l hl s hs, hp⟩
  · exact one_in hi
  · exact mapped_of (hold (List.mem_append_right _ (out_regs hl hs))) _ (by simp)

/-- The job's one group starts with a block that is not `onto`. -/
theorem leaves_filled : LeavesFilled wy := by
  intro grp hg b hb
  simp only [wy, List.mem_singleton] at hg
  subst hg
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
  subst hb
  rfl

end ProverAsm.Witness.Leaves

end
