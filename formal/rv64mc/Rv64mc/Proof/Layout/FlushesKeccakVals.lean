/-
  Rv64mc.Proof.Layout.FlushesKeccakVals

  What `flushes_keccak`'s (187) functional proof carries beside `FlushesKeccakT`'s invariants. The Model's value is
  cut at the binary's loop heads: `flB` after `bytecode`, `flS j` at the start of pass `j`, `flC j k` before cell `k`
  of pass `j` (`flC_succ`, `flC_13`, `fl_eq`). `self` at `top - 0x4b0` holds its value as `SelfIn` (a `FlIn` at a
  bound below `NEXT`), kept by a call or a store that writes neither `self` nor below the bound (`SelfIn.call`,
  `SelfIn.store`) and set by a `Flushes` step (`SelfIn.step`). The two `keccak_cell_lanes` tables and the passes'
  words in the frame are `FD`, kept by any memory agreeing on `[top - 1152, top - 232)` (`FD.congr`).

  ## Main definitions

  * `ops`, `fl0`, `flB`, `lanesOf`, `flagOf`, `missOf`, `cellF`, `flS`, `flC`, `addrF`, `SelfIn`, `PassAt`, `FD`

  ## Main results

  * `flC_succ`, `flS_one`, `fl_eq`, `SelfIn.keep`, `SelfIn.call`, `SelfIn.store`, `SelfIn.step`, `SelfIn.get`,
    `lanesAt_congr`, `FD.congr`, `optW_lane`
-/

import Rv64mc.Proof.Layout.FlushesKeccakT
import Rv64mc.Proof.Layout.FlushesInBuild
import Rv64mc.Proof.Layout.KeccakCellLanesW
import Rv64mc.Proof.Layout.LayoutLimbF

namespace Rv64mc.Proof.Layout.FlushesKeccakVals

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.PairW (FlushesIn)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.FlushesInBuild (FlIn keep_call)
open Rv64mc.Proof.Layout.FlushesKeccakBaseT (KInv)
open Rv64mc.Proof.Layout.KeccakCellLanesW (OptUsizeAt CellAt LanesAt)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-! ## The Model's value at the loop heads -/

/-- The twelve operands `col(2..13, 0)`. -/
def ops : List Form :=
  open Model.KeccakCol in
  (oM ++ [oTail, oB8, oCap, oOut, oddIn, oddOut, outTwo, outAll]).map (Model.colRust · 0)

theorem ops_len : ops.length = 12 := rfl

theorem ops_get (j : Nat) (hj : j < 12) : ops[j]'(by rw [ops_len]; exact hj) = Model.colRust (j + 2) 0 := by
  interval_cases j <;> rfl

/-- After `state_step`. -/
def fl0 : Flushes := Model.FlushesRust.stateStep {} 0 1

/-- After `bytecode`. -/
def flB : Flushes := Model.FlushesRust.bytecode fl0 0 91 5 ops

/-- Pass `j`'s lanes' base. -/
def lanesOf (j : Nat) : Nat := if j = 0 then 15 else 40

/-- Pass `j`'s flag column. -/
def flagOf (j : Nat) : Nat := if j = 0 then 10 else 11

/-- Pass `j`'s `missing`. -/
def missOf (j : Nat) : Option Nat := if j = 0 then some 14 else none

/-- One cell of pass `j`. -/
def cellF (j : Nat) : Flushes → Nat → Flushes := Model.keccakCellRust j (lanesOf j) (flagOf j) (missOf j)

/-- The `Flushes` at the start of pass `j`. -/
def flS (j : Nat) : Flushes := if j = 0 then flB else (List.range 13).foldl (cellF 0) flB

/-- The `Flushes` before cell `k` of pass `j`. -/
def flC (j k : Nat) : Flushes := (List.range k).foldl (cellF j) (flS j)

theorem flC_zero (j : Nat) : flC j 0 = flS j := rfl

theorem flC_succ (j k : Nat) : flC j (k + 1) = cellF j (flC j k) k := by
  unfold flC; rw [List.range_succ, List.foldl_append]; rfl

theorem flS_one : flS 1 = flC 0 13 := rfl

/-- **The value after both passes is the Model's.** -/
theorem fl_eq : flC 1 13 = Model.flushesKeccakRust := by
  unfold flC flS Model.flushesKeccakRust
  simp only [List.foldl_cons, List.foldl_nil, one_ne_zero, ↓reduceIte]
  rfl

/-- `memory`'s address of cell `k` of pass `j`. -/
def addrF (j k : Nat) : Form := if j = 0 then Model.keccakAddressRust k else Model.prodRust 1 9 k

/-- A lane option of a table, moved by pass `j`'s lanes' base. -/
def laneOf (j : Nat) (l : Option Nat) : Option Nat := l.map (lanesOf j + ·)

/-- Cell `k`'s first value on pass `j`. -/
def limbA (j k : Nat) : Form :=
  Model.layoutLimbRust (laneOf j (Model.keccakCellLanesRust false k).1) (laneOf j (Model.keccakCellLanesRust true k).1)
    (flagOf j) (missOf j)

/-- Cell `k`'s second value on pass `j`. -/
def limbB (j k : Nat) : Form :=
  Model.layoutLimbRust (laneOf j (Model.keccakCellLanesRust false k).2) (laneOf j (Model.keccakCellLanesRust true k).2)
    (flagOf j) (missOf j)

/-- Cell `k`'s two values on pass `j`. -/
def limbs (j k : Nat) : List Form := [limbA j k, limbB j k]

/-- **A `memory` cell**: the first pass, or the second's first cell. -/
theorem cellF_mem {j k : Nat} (fl : Flushes) (hj : j = 0 ∨ (j = 1 ∧ k = 0)) :
    cellF j fl k = Model.FlushesRust.memory fl (addrF j k) (65 + 13 * j + k) (limbs j k) := by
  rcases hj with rfl | ⟨rfl, rfl⟩ <;> rfl

/-- **A `memory_if` cell**: the second pass's cells after the first. -/
theorem cellF_mi {k : Nat} (fl : Flushes) (hk : k ≠ 0) :
    cellF 1 fl k = Model.FlushesRust.memoryIf fl (if k = 1 then 12 else 13) (Model.prodRust 1 9 k) (78 + k)
      (limbs 1 k) := by
  unfold cellF Model.keccakCellRust
  simp only [one_ne_zero, ↓reduceIte, hk]
  rfl

/-! ## `self`'s value -/

/-- **`self` at `top - 0x4b0` holds `fl`**, as of a bound below `NEXT`. -/
def SelfIn (env : Env) (top : Word) (M : MachineState) (fl : Flushes) : Prop :=
  ∃ N, FlIn env N M (top + 18446744073709550416#64) fl ∧ N ≤ (env.next M).toNat

/-- **Kept** by a memory agreeing below `NEXT` and on `self`, `NEXT` no lower. -/
theorem SelfIn.keep {M M' : MachineState} {top : Word} {fl : Flushes} (h : SelfIn env top M fl)
    (ht : 1248 ≤ top.toNat) (hn : (env.next M).toNat ≤ (env.next M').toNat)
    (hk : ∀ x : Word, x.toNat < (env.next M).toNat → M'.getMem x = M.getMem x)
    (hs : ∀ b : Word, top.toNat - 1200 ≤ b.toNat → b.toNat < top.toNat - 1152 → M'.getMem b = M.getMem b) :
    SelfIn env top M' fl := by
  obtain ⟨N, h, hN⟩ := h
  have a := top_sub (top := top) (c := 18446744073709550416#64) (k := 1200) rfl (by omega)
  exact ⟨N, h.keep (fun x hx => hk x (by omega)) (fun b l1 l2 => hs b (by omega) (by omega)), by omega⟩

/-- **Kept by a call** from `t` at or below `self` whose writes lie at or above `t`, outside `self`. -/
theorem SelfIn.call {M M' : MachineState} {top t : Word} {out : Word → Prop} {fl : Flushes}
    (h : SelfIn env top M fl) (ht : 1248 ≤ top.toNat) (hf : env.Frame t out M M')
    (hlim : env.stackLimit.toNat ≤ t.toNat) (htt : t.toNat ≤ top.toNat - 1200)
    (ho : ∀ x, out x → t.toNat ≤ x.toNat ∧ (x.toNat < top.toNat - 1200 ∨ top.toNat - 1152 ≤ x.toNat)) :
    SelfIn env top M' fl := by
  have hlay := env.layout
  have h1 := hf.1
  have h2 := hf.2.1
  refine h.keep ht h1 (fun x hx => keep_call hf hlim (.inr hx) fun hx' => ?_)
    fun b l1 l2 => keep_call hf hlim (.inl (by omega)) fun hb => ?_
  · have := (ho x hx').1; omega
  · have := (ho b hb).2; omega

/-- **Kept by a store** at or above `NEXT`, outside `self`. -/
theorem SelfIn.store {M : MachineState} {top a v : Word} {fl : Flushes} (h : SelfIn env top M fl)
    (ht : 1248 ≤ top.toNat) (hna : env.nextAddr.toNat ≠ a.toNat) (ha : (env.next M).toNat ≤ a.toNat)
    (hs : a.toNat + 8 ≤ top.toNat - 1200 ∨ top.toNat - 1152 ≤ a.toNat) :
    SelfIn env top (M.setMem a v) fl := by
  have hn : env.next (M.setMem a v) = env.next M := get_ne hna
  exact h.keep ht (by rw [hn]) (fun x hx => get_ne (by omega)) fun b l1 l2 => get_ne (by omega)

/-- **A `Flushes` step**: `self` holding `fl` and `KInv` at the step's end. -/
theorem SelfIn.step {M : MachineState} {top : Word} {fl : Flushes}
    (hK : PairFormT.FlushesFormT env M (top + 18446744073709550416#64))
    (h : FlushesIn env M (top + 18446744073709550416#64) fl) : SelfIn env top M fl :=
  ⟨_, FlIn.of h hK.1 hK.2.1, Nat.le_refl _⟩

theorem SelfIn.get {M : MachineState} {top : Word} {fl : Flushes} (h : SelfIn env top M fl) :
    FlushesIn env M (top + 18446744073709550416#64) fl := by
  obtain ⟨N, h, hN⟩ := h
  exact h.get hN

/-! ## The frame's tables and words -/

theorem optUsizeAt_congr' {M M' : MachineState} {a : Word} {o : Option Nat} (ha : a.toNat + 16 < 2 ^ 64)
    (h : ∀ x : Word, a.toNat ≤ x.toNat → x.toNat < a.toNat + 16 → M'.getMem x = M.getMem x)
    (hM : OptUsizeAt M a o) : OptUsizeAt M' a o :=
  KeccakCellLanesW.optUsizeAt_congr (h a (Nat.le_refl _) (by omega))
    (h _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)) hM

/-- **The thirteen cells at `a` kept** by a memory agreeing on their 416 bytes. -/
theorem lanesAt_congr {M M' : MachineState} {a : Word} {odd : Bool} (ha : a.toNat + 416 < 2 ^ 64)
    (h : ∀ x : Word, a.toNat ≤ x.toNat → x.toNat < a.toNat + 416 → M'.getMem x = M.getMem x)
    (hM : LanesAt M a odd) : LanesAt M' a odd := by
  intro c hc
  obtain ⟨h1, h2⟩ := hM c hc
  have e1 : (a + BitVec.ofNat 64 (32 * c)).toNat = a.toNat + 32 * c := toNat_add_ofNat (by omega)
  have e2 : (a + BitVec.ofNat 64 (32 * c + 16)).toNat = a.toNat + 32 * c + 16 := toNat_add_ofNat (by omega)
  exact ⟨optUsizeAt_congr' (by omega) (fun x l1 l2 => h x (by omega) (by omega)) h1,
    optUsizeAt_congr' (by omega) (fun x l1 l2 => h x (by omega) (by omega)) h2⟩

/-- The passes' nine words at `top - 304` (instructions 198 to 210): pass `j`'s side, lanes' base, flag column and
    `missing`'s tag and value (the second pass's value unset). -/
def PassAt (M : MachineState) (top : Word) : Prop :=
  M.getMem (top + 18446744073709551312#64) = 0#64 ∧ M.getMem (top + 18446744073709551320#64) = 15#64 ∧
    M.getMem (top + 18446744073709551328#64) = 10#64 ∧ M.getMem (top + 18446744073709551336#64) = 1#64 ∧
    M.getMem (top + 18446744073709551344#64) = 14#64 ∧ M.getMem (top + 18446744073709551352#64) = 1#64 ∧
    M.getMem (top + 18446744073709551360#64) = 40#64 ∧ M.getMem (top + 18446744073709551368#64) = 11#64 ∧
    M.getMem (top + 18446744073709551376#64) = 0#64

/-- **The frame's data**: `keccak_cell_lanes(false)` at `top - 1152`, `keccak_cell_lanes(true)` at `top - 736`, the
    passes' words. -/
def FD (M : MachineState) (top : Word) : Prop :=
  LanesAt M (top + 18446744073709550464#64) false ∧ LanesAt M (top + 18446744073709550880#64) true ∧ PassAt M top

/-- **Kept** by a memory agreeing on `[top - 1152, top - 232)`. -/
theorem FD.congr {M M' : MachineState} {top : Word} (ht : 1248 ≤ top.toNat) (htl : top.toNat ≤ 0xc0000000)
    (h : ∀ x : Word, top.toNat - 1152 ≤ x.toNat → x.toNat < top.toNat - 232 → M'.getMem x = M.getMem x)
    (hM : FD M top) : FD M' top := by
  have q := fun c k (hc : (c : Word).toNat + k = 2 ^ 64) (hk : k ≤ 1248) => top_sub (top := top) hc (by omega)
  have a1 := q 18446744073709550464#64 1152 rfl (by omega)
  have a2 := q 18446744073709550880#64 736 rfl (by omega)
  obtain ⟨l1, l2, p0, p1, p2, p3, p4, p5, p6, p7, p8⟩ := hM
  refine ⟨lanesAt_congr (by omega) (fun x m1 m2 => h x (by omega) (by omega)) l1,
    lanesAt_congr (by omega) (fun x m1 m2 => h x (by omega) (by omega)) l2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h _ (by rw [q _ 304 rfl (by omega)]; omega) (by rw [q _ 304 rfl (by omega)]; omega)]; exact p0
  · rw [h _ (by rw [q _ 296 rfl (by omega)]; omega) (by rw [q _ 296 rfl (by omega)]; omega)]; exact p1
  · rw [h _ (by rw [q _ 288 rfl (by omega)]; omega) (by rw [q _ 288 rfl (by omega)]; omega)]; exact p2
  · rw [h _ (by rw [q _ 280 rfl (by omega)]; omega) (by rw [q _ 280 rfl (by omega)]; omega)]; exact p3
  · rw [h _ (by rw [q _ 272 rfl (by omega)]; omega) (by rw [q _ 272 rfl (by omega)]; omega)]; exact p4
  · rw [h _ (by rw [q _ 264 rfl (by omega)]; omega) (by rw [q _ 264 rfl (by omega)]; omega)]; exact p5
  · rw [h _ (by rw [q _ 256 rfl (by omega)]; omega) (by rw [q _ 256 rfl (by omega)]; omega)]; exact p6
  · rw [h _ (by rw [q _ 248 rfl (by omega)]; omega) (by rw [q _ 248 rfl (by omega)]; omega)]; exact p7
  · rw [h _ (by rw [q _ 240 rfl (by omega)]; omega) (by rw [q _ 240 rfl (by omega)]; omega)]; exact p8

/-! ## The registers `layout_limb` reads -/

/-- **An `Option<usize>` read from a table, its value moved by a lanes' base `l`.** -/
theorem optW_lane {M : MachineState} {a : Word} {o : Option Nat} {l : Nat} (h : OptUsizeAt M a o)
    (hb : ∀ v, o = some v → v + l < 2 ^ 64) :
    LayoutLimbF.optW (M.getMem a) (M.getMem (a + 8#64) + BitVec.ofNat 64 l) = o.map (l + ·) := by
  unfold LayoutLimbF.optW
  cases o with
  | none =>
    unfold OptUsizeAt at h
    rw [h]; rfl
  | some v =>
    obtain ⟨h0, h8⟩ := h
    have := hb v rfl
    simp only [h0, h8, ↓reduceIte, Option.map_some, Option.some.injEq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

/-- The lanes `keccak_cell_lanes` names are below `26`. -/
theorem lanes_lt (odd : Bool) (c : Nat) :
    (∀ v, (Model.keccakCellLanesRust odd c).1 = some v → v < 2 * c + 1) ∧
      ∀ v, (Model.keccakCellLanesRust odd c).2 = some v → v < 2 * c + 2 := by
  unfold Model.keccakCellLanesRust
  constructor <;> intro v hv <;> split_ifs at hv <;> simp at hv <;> omega

end Rv64mc.Proof.Layout.FlushesKeccakVals
