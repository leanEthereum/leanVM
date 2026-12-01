/-
  Rv64mc.Proof.Layout.KeccakCellLanesW

  `verifier::layout::keccak_cell_lanes(sret, odd)` returns `Model.keccakCellLanesRust odd`: a total contract with the
  thirteen cells' lanes in its postcondition (`CellLanesF`), from which the windowed partial contract follows
  (`specW`). Cell `c`'s pair sits at `sret + 32 c`, each `Option<usize>` its tag (`0` for `None`, `1` for `Some`) and,
  under `Some`, its value 8 bytes on (`OptUsizeAt`). The loop is `KeccakCellLanesT`'s, its invariant carrying the
  cells written so far and the lanes the registers hold for the next store.

  ## Main definitions

  * `OptUsizeAt`, `CellAt`, `LanesAt`, `PreF`, `PostF`, `CellLanesF`, `specW`

  ## Main results

  * `loop_ok`, `total`, `ofT`
-/

import Rv64mc.Proof.Layout.KeccakCellLanesT
import Rv64mc.Core.HoldsOfHoldsTStop
import Rv64mc.Spec.Layout.Basic
import Rv64mc.Model.Layout

namespace Rv64mc.Proof.Layout.KeccakCellLanesW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open Rv64mc.Proof.Runtime.MemsetT (InWin Kept)
open Rv64mc.Proof.Layout.KeccakCellLanesT (cellBytes CellPreT CellOut KInv)
open Rv64mc.Gen.Verifier.Layout.KeccakCellLanes (Link tmpl)

/-- **The `Option<usize>` `o` at `a`**: its tag, and its value under `Some`. -/
def OptUsizeAt (m : MachineState) (a : Word) : Option Nat → Prop
  | none => m.getMem a = 0#64
  | some v => m.getMem a = 1#64 ∧ m.getMem (a + 8#64) = BitVec.ofNat 64 v

/-- Cell `c`'s pair of lanes, at `a + 32 c`. -/
def CellAt (m : MachineState) (a : Word) (odd : Bool) (c : Nat) : Prop :=
  OptUsizeAt m (a + BitVec.ofNat 64 (32 * c)) (Model.keccakCellLanesRust odd c).1 ∧
    OptUsizeAt m (a + BitVec.ofNat 64 (32 * c + 16)) (Model.keccakCellLanesRust odd c).2

/-- **`keccak_cell_lanes(odd)` at `a`**: its thirteen cells. -/
def LanesAt (m : MachineState) (a : Word) (odd : Bool) : Prop := ∀ c < 13, CellAt m a odd c

/-- The functional precondition: the total one, and `odd` in `a1`. -/
def PreF (env : Env) (odd : Bool) (regs : Reg → Word) (m : MachineState) : Prop :=
  CellPreT env regs m ∧ regs .x11 = Spec.Layout.ofBool odd

/-- The lanes at `sret`. -/
def PostF (odd : Bool) (regs : Reg → Word) (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  LanesAt m' (regs .x10) odd

/-- **The functional total contract.** -/
def CellLanesF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ odd, HoldsT env p i need (PreF env odd) (PostF odd) CellOut

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ odd, HoldsW env p i need (PreF env odd) (PostF odd) CellOut

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : CellLanesF env p i need) : specW env p i need :=
  fun odd => (h odd).holds_stop_code fun _ _ _ _ _ h => h.elim

/-- An `Option<usize>` held in two registers: its tag `t`, and its value `v` under `Some`. -/
def OptRegs (t v : Word) : Option Nat → Prop
  | none => t = 0#64
  | some n => t = 1#64 ∧ v = BitVec.ofNat 64 n

/-- The registers the loop stores for cell `c`: `(x12, x5)` and `(x17, x6)`. -/
def RegLanes (odd : Bool) (c : Nat) (r : Reg → Word) : Prop :=
  OptRegs (r .x12) (r .x5) (Model.keccakCellLanesRust odd c).1 ∧
    OptRegs (r .x17) (r .x6) (Model.keccakCellLanesRust odd c).2

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

variable {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}

theorem getMem_setMem_toNat {M : MachineState} {b x v : Word} (h : b.toNat ≠ x.toNat) :
    (M.setMem b v).getMem x = M.getMem x :=
  MachineState.getMem_setMem_ne fun he => h (by rw [he])

/-- The four stores of a cell keep every word below them. -/
theorem stores_below {M : MachineState} {y x v1 v2 v3 v4 : Word} (hy : 24 ≤ y.toNat) (hx : x.toNat + 24 < y.toNat) :
    ((((M.setMem (y + 0xffffffffffffffe8#64) v1).setMem (y + 0xfffffffffffffff0#64) v2).setMem
      (y + 0xfffffffffffffff8#64) v3).setMem y v4).getMem x = M.getMem x := by
  have e24 : (y + 0xffffffffffffffe8#64).toNat = y.toNat - 24 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have e16 : (y + 0xfffffffffffffff0#64).toNat = y.toNat - 16 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have e8 : (y + 0xfffffffffffffff8#64).toNat = y.toNat - 8 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  rw [getMem_setMem_toNat (by omega), getMem_setMem_toNat (by omega), getMem_setMem_toNat (by omega),
    getMem_setMem_toNat (by omega)]

/-- The four stores of a cell, read back. -/
theorem stores_read {M : MachineState} {y v1 v2 v3 v4 : Word} (hy : 24 ≤ y.toNat) :
    let M' := (((M.setMem (y + 0xffffffffffffffe8#64) v1).setMem (y + 0xfffffffffffffff0#64) v2).setMem
      (y + 0xfffffffffffffff8#64) v3).setMem y v4
    M'.getMem (y + 0xffffffffffffffe8#64) = v1 ∧ M'.getMem (y + 0xffffffffffffffe8#64 + 8#64) = v2 ∧
      M'.getMem (y + 0xffffffffffffffe8#64 + 16#64) = v3 ∧
        M'.getMem (y + 0xffffffffffffffe8#64 + 16#64 + 8#64) = v4 := by
  intro M'
  have e24 : (y + 0xffffffffffffffe8#64).toNat = y.toNat - 24 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have e16 : (y + 0xfffffffffffffff0#64).toNat = y.toNat - 16 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have e8 : (y + 0xfffffffffffffff8#64).toNat = y.toNat - 8 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have a8 : y + 0xffffffffffffffe8#64 + 8#64 = y + 0xfffffffffffffff0#64 := by rw [BitVec.add_assoc]; rfl
  have a16 : y + 0xffffffffffffffe8#64 + 16#64 = y + 0xfffffffffffffff8#64 := by rw [BitVec.add_assoc]; rfl
  have a24 : y + 0xffffffffffffffe8#64 + 16#64 + 8#64 = y := by rw [BitVec.add_assoc, BitVec.add_assoc]; simp
  rw [a24, a8, a16]
  refine ⟨?_, ?_, ?_, MachineState.getMem_setMem_eq⟩
  · rw [getMem_setMem_toNat (by omega), getMem_setMem_toNat (by omega), getMem_setMem_toNat (by omega),
      MachineState.getMem_setMem_eq]
  · rw [getMem_setMem_toNat (by omega), getMem_setMem_toNat (by omega), MachineState.getMem_setMem_eq]
  · rw [getMem_setMem_toNat (by omega), MachineState.getMem_setMem_eq]

/-- A cell stored from the registers that hold its lanes. -/
theorem cellAt_of_regs {M : MachineState} {a e : Word} {odd : Bool} {c : Nat} {t0 v0 t1 v1 : Word}
    (he : e = a + BitVec.ofNat 64 (32 * c)) (h16 : e + 16#64 = a + BitVec.ofNat 64 (32 * c + 16))
    (h0 : M.getMem e = t0) (h8 : M.getMem (e + 8#64) = v0) (h16' : M.getMem (e + 16#64) = t1)
    (h24 : M.getMem (e + 16#64 + 8#64) = v1)
    (hr0 : OptRegs t0 v0 (Model.keccakCellLanesRust odd c).1)
    (hr1 : OptRegs t1 v1 (Model.keccakCellLanesRust odd c).2) : CellAt M a odd c := by
  subst he
  constructor
  · revert hr0; cases (Model.keccakCellLanesRust odd c).1 <;> intro hr0
    · exact h0.trans hr0
    · exact ⟨h0.trans hr0.1, h8.trans hr0.2⟩
  · rw [← h16]; revert hr1; cases (Model.keccakCellLanesRust odd c).2 <;> intro hr1
    · exact h16'.trans hr1
    · exact ⟨h16'.trans hr1.1, h24.trans hr1.2⟩

/-- An `Option<usize>` read only through its two words. -/
theorem optUsizeAt_congr {M M' : MachineState} {a : Word} {o : Option Nat} (h0 : M'.getMem a = M.getMem a)
    (h8 : M'.getMem (a + 8#64) = M.getMem (a + 8#64)) (h : OptUsizeAt M a o) : OptUsizeAt M' a o := by
  cases o with
  | none => exact h0.trans h
  | some v => exact ⟨h0.trans h.1, h8.trans h.2⟩

/-- After a cell's four stores at `y - 24`, the cells before it and the stored one. -/
theorem cells_after {M : MachineState} {a y : Word} {odd : Bool} {n : Nat} {r : Reg → Word}
    (hy : y.toNat = a.toNat + 32 * n + 24) (hlt : a.toNat + 32 * n + 32 < 2 ^ 64)
    (hC : ∀ c < n, CellAt M a odd c) (hR : RegLanes odd n r) :
    ∀ c < n + 1, CellAt ((((M.setMem (y + 0xffffffffffffffe8#64) (r .x12)).setMem (y + 0xfffffffffffffff0#64)
      (r .x5)).setMem (y + 0xfffffffffffffff8#64) (r .x17)).setMem y (r .x6)) a odd c := by
  intro c hc
  rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | rfl
  · have e0 : (a + BitVec.ofNat 64 (32 * c)).toNat = a.toNat + 32 * c := toNat_add_ofNat (by omega)
    have e16 : (a + BitVec.ofNat 64 (32 * c + 16)).toNat = a.toNat + 32 * c + 16 := toNat_add_ofNat (by omega)
    have e8 : (a + BitVec.ofNat 64 (32 * c) + 8#64).toNat = a.toNat + 32 * c + 8 := by
      rw [toNat_add_ofNat (by omega), e0]
    have e24 : (a + BitVec.ofNat 64 (32 * c + 16) + 8#64).toNat = a.toNat + 32 * c + 24 := by
      rw [toNat_add_ofNat (by omega), e16]
    exact ⟨optUsizeAt_congr (stores_below (by omega) (by omega)) (stores_below (by omega) (by omega)) (hC c hc).1,
      optUsizeAt_congr (stores_below (by omega) (by omega)) (stores_below (by omega) (by omega)) (hC c hc).2⟩
  · have ⟨r0, r8, r16, r24⟩ := stores_read (M := M) (v1 := r .x12) (v2 := r .x5) (v3 := r .x17) (v4 := r .x6)
      (y := y) (by omega)
    have e24 : (y + 0xffffffffffffffe8#64).toNat = y.toNat - 24 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    refine cellAt_of_regs (e := y + 0xffffffffffffffe8#64) ?_ ?_ r0 r8 r16 r24 hR.1 hR.2
    · exact BitVec.eq_of_toNat_eq (by rw [e24, toNat_add_ofNat (by omega)]; omega)
    · exact BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega), e24, toNat_add_ofNat (by omega)]; omega)

theorem lanes_hi {odd : Bool} {c : Nat} (h : 9 ≤ c ∨ (odd = true ∧ 1 ≤ c)) :
    Model.keccakCellLanesRust odd c = (some (2 * c - 1), some (2 * c)) := by
  simp only [Model.keccakCellLanesRust, h, ite_true]

theorem lanes_lo {c : Nat} (h8 : c ≠ 8) (h9 : c < 9) :
    Model.keccakCellLanesRust false c = (some (2 * c), some (2 * c + 1)) := by
  simp only [Model.keccakCellLanesRust]; split_ifs <;> simp_all <;> omega

/-- The selector the code tests, `cell < 9 && !odd`, against `0`. -/
theorem sel_eq_zero {x : Word} {b : Bool} :
    BinOp.ult.eval x 9#64 &&& Spec.Layout.ofBool b = 0#64 ↔ ¬ (x.toNat < 9 ∧ b = true) := by
  by_cases hx : x.toNat < 9 <;> cases b <;> simp [BinOp.eval, Spec.Layout.ofBool, BitVec.ult, hx]

/-- The registers after the code's first branch: `(2c - 1, 2c)`. -/
theorem regLanes_hi {odd : Bool} {c : Nat} {r : Reg → Word} {x : Word} (hx : x.toNat = c) (hc : 1 ≤ c ∧ c < 13)
    (hs : BinOp.ult.eval x 9#64 &&& Spec.Layout.ofBool (!odd) = 0#64) (h12 : r .x12 = 1#64) (h17 : r .x17 = 1#64)
    (h6 : r .x6 = x <<< 1) (h5 : r .x5 = x <<< 1 + 0xffffffffffffffff#64) : RegLanes odd c r := by
  have hs := sel_eq_zero.1 hs
  rw [RegLanes, lanes_hi (by cases odd <;> simp_all)]
  have e : x <<< 1 = BitVec.ofNat 64 (2 * c) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, hx]; simp; omega
  refine ⟨⟨h12, ?_⟩, ⟨h17, h6.trans e⟩⟩
  rw [h5, e]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add]; simp; omega

/-- The registers after the code's second branch: `(2c, 2c + 1)`. -/
theorem regLanes_lo {odd : Bool} {c : Nat} {r : Reg → Word} {x y z : Word} (hx : x.toNat = c)
    (hy : y.toNat = 2 * c + 1) (hz : z.toNat = 2 * c)
    (hs : ¬ BinOp.ult.eval x 9#64 &&& Spec.Layout.ofBool (!odd) = 0#64) (hn : y ≠ 17#64)
    (h12 : r .x12 = 1#64) (h17 : r .x17 = 1#64) (h6 : r .x6 = y) (h5 : r .x5 = z) :
    RegLanes odd c r := by
  have hs := sel_eq_zero.not.1 hs
  have h8 : c ≠ 8 := fun h => hn (BitVec.eq_of_toNat_eq (by rw [hy, h]; rfl))
  obtain ⟨h9, ho⟩ : c < 9 ∧ odd = false := by cases odd <;> simp_all
  subst ho
  rw [RegLanes, lanes_lo h8 h9]
  exact ⟨⟨h12, h5.trans (BitVec.eq_of_toNat_eq (by rw [hz]; simp; omega))⟩,
    ⟨h17, h6.trans (BitVec.eq_of_toNat_eq (by rw [hy]; simp; omega))⟩⟩

/-- The registers after the code's third branch: `(16, None)`. -/
theorem regLanes_8 {odd : Bool} {c : Nat} {r : Reg → Word} {x y : Word} (hx : x.toNat = c) (hy : y.toNat = 2 * c + 1)
    (hs : ¬ BinOp.ult.eval x 9#64 &&& Spec.Layout.ofBool (!odd) = 0#64) (he : y = 17#64)
    (h12 : r .x12 = 1#64) (h17 : r .x17 = 0#64) (h5 : r .x5 = 16#64) : RegLanes odd c r := by
  have hs := sel_eq_zero.not.1 hs
  have h8 : c = 8 := by have := congrArg BitVec.toNat he; rw [hy] at this; simp at this; omega
  obtain ⟨-, ho⟩ : c < 9 ∧ odd = false := by cases odd <;> simp_all
  subst ho h8
  exact ⟨⟨h12, h5⟩, h17⟩

/-- The loop at its head, `k` cells left after this one: `KeccakCellLanesT`'s invariant, `odd` flipped in `a1`, the
    registers holding cell `12 - k`'s lanes, and the cells before it written. -/
def KInvF (env : Env) (odd : Bool) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat)
    (r : Reg → Word) (M : MachineState) : Prop :=
  KInv env ret top regs m k r M ∧ r .x11 = Spec.Layout.ofBool (!odd) ∧ RegLanes odd (12 - k) r ∧
    ∀ c < 12 - k, CellAt M (regs .x10) odd c

/-- The continuation, with the lanes. -/
abbrev ContF (env : Env) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) (odd : Bool) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) : Prop :=
  ∀ r' m', HoldsT.post env (PostF odd) CellOut ret top regs m r' m' →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩

/-- `AbiRegs` through writes of registers it does not read. -/
local macro "abi_ok " h:term : tactic =>
  `(tactic| ((repeat rw [AbiRegs.updReg_iff (by decide)]) <;> exact $h))

/-- The cells after the first, `k` of them left after this one. -/
theorem loop_ok {odd : Bool} (hp : p[i]? = some (tmpl L)) (hk : ContF env p Q odd ret top rest regs m)
    (hpre : CellPreT env regs m) (hW : Windows env top m) :
    ∀ k r M, KInvF env odd ret top regs m k r M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, r, M⟩ := by
  refine Total.loop (I := rvIsa) (KInvF env odd ret top regs m)
    fun k r M ⟨⟨h1, ha, hK, hk11, h10, h13, h14, h15, h16, h12⟩, h11, hR, hC⟩ ih => ?_
  obtain ⟨hal, hw⟩ := hpre
  have hw' : InWin env (regs .x10) cellBytes := hw
  have hcode := hK.2.2
  have h416 : cellBytes = 416 := rfl
  unfold InWin at hw'
  have hb := (regs .x10).isLt
  have hl := hW.heapEnd_le
  have e24 : (r .x10 + 0xffffffffffffffe8#64).toNat = (r .x10).toNat - 24 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have e16 : (r .x10 + 0xfffffffffffffff0#64).toNat = (r .x10).toNat - 16 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have e8 : (r .x10 + 0xfffffffffffffff8#64).toNat = (r .x10).toNat - 8 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have e32 : (r .x10 + 32#64).toNat = (r .x10).toNat + 32 := toNat_add_ofNat (by omega)
  have e2 : (r .x13 + 2#64).toNat = (r .x13).toNat + 2 := toNat_add_ofNat (by omega)
  have e1 : (r .x16 + 1#64).toNat = (r .x16).toNat + 1 := toNat_add_ofNat (by omega)
  have hK4 := fun (v1 v2 v3 v4 : Word) =>
    (((hK.setMem (x := r .x10 + 0xffffffffffffffe8#64) hw' (by omega) (by omega) (by omega) v1).setMem
      (x := r .x10 + 0xfffffffffffffff0#64) hw' (by omega) (by omega) (by omega) v2).setMem
      (x := r .x10 + 0xfffffffffffffff8#64) hw' (by omega) (by omega) (by omega) v3).setMem
      (x := r .x10) hw' (by omega) (by omega) (by omega) v4
  have h27 : (r .x14).toNat = 27 := by rw [h14]; rfl
  have hne : ¬ (r .x13 + 2#64) = r .x14 → k ≠ 0 := fun h hk0 =>
    h (BitVec.eq_of_toNat_eq (by rw [e2, h27, h13]; omega))
  have hcells := cells_after (y := r .x10) (by omega) (by omega) hC hR
  have back := fun (h : k ≠ 0) {r' : Reg → Word}
      (hr : r' .x1 = ret ∧ AbiRegs top regs r' ∧ (r' .x10).toNat = (r .x10).toNat + 32 ∧
        (r' .x13).toNat = (r .x13).toNat + 2 ∧ r' .x14 = r .x14 ∧ r' .x15 = r .x15 ∧
        (r' .x16).toNat = (r .x16).toNat + 1 ∧ r' .x12 = r .x12 ∧ r' .x11 = r .x11)
      (hL : RegLanes odd (13 - k) r') =>
    ih (k - 1) r' _ (by omega) ⟨⟨hr.1, hr.2.1, hK4 _ _ _ _, by omega, by omega, by omega,
      hr.2.2.2.2.1.trans h14, hr.2.2.2.2.2.1.trans h15, by omega, hr.2.2.2.2.2.2.2.1.trans h12⟩,
      hr.2.2.2.2.2.2.2.2.trans h11, by rwa [show 12 - (k - 1) = 13 - k by omega],
      fun c hc => hcells c (by omega)⟩
  have hx : (r .x16 + 1#64).toNat = 13 - k := by omega
  have hy : (r .x13 + 2#64).toNat = 2 * (13 - k) + 1 := by omega
  rv_symT hp stop [72, 78]
  · exact ha.1
  · obtain ⟨hF, hs, hc'⟩ := hK4 _ _ _ _
    have hk0 : k = 0 := by have := congrArg BitVec.toNat hc; rw [e2, h27] at this; omega
    subst hk0
    exact hk _ _ ⟨⟨by abi_ok ha, hF, hs, hcells⟩, hc'⟩
  on_goal 1 => rv_symT hp stop [78]
  · rw [h11] at hc
    exact back (hne hc_1) ⟨by tnorm; exact h1, by abi_ok ha, by tnorm; exact e32, by tnorm; exact e2,
      by tnorm, by tnorm, by tnorm; exact e1, by tnorm, by tnorm⟩
      (regLanes_hi hx (by have := hne hc_1; omega) hc (by tnorm; exact h12) (by tnorm) (by tnorm) (by tnorm))
  · rw [h11] at hc_2
    exact back (hne hc_1) ⟨by tnorm; exact h1, by abi_ok ha, by tnorm; exact e32, by tnorm; exact e2,
      by tnorm, by tnorm, by tnorm; exact e1, by tnorm, by tnorm⟩
      (regLanes_lo hx hy (z := r .x13 + 1#64) (by rw [toNat_add_ofNat (by omega)]; omega) hc_2
        (by rw [← h15]; exact hc) (by tnorm; exact h12) (by tnorm) (by tnorm)
        (by tnorm))
  · rw [h11] at hc_2
    exact back (hne hc_1) ⟨by tnorm; exact h1, by abi_ok ha, by tnorm; exact e32, by tnorm; exact e2,
      by tnorm, by tnorm, by tnorm; exact e1, by tnorm, by tnorm⟩
      (regLanes_8 hx hy hc_2 (hc.trans h15) (by tnorm; exact h12) (by tnorm) (by tnorm))

/-- Cell `0`, stored by the code's first four stores: `(!odd, 0)` as tag and value, then `(1, !odd)`. -/
theorem cell0 {M : MachineState} {a : Word} {odd : Bool} :
    CellAt ((((M.setMem a (Spec.Layout.ofBool odd ^^^ 1#64)).setMem (a + 8#64) 0#64).setMem (a + 16#64) 1#64).setMem
      (a + 24#64) (Spec.Layout.ofBool odd ^^^ 1#64)) a odd 0 := by
  have h24 : a + 16#64 + 8#64 = a + 24#64 := by rw [BitVec.add_assoc]; rfl
  have e0 : a + BitVec.ofNat 64 (32 * 0) = a := by simp
  have e16 : a + BitVec.ofNat 64 (32 * 0 + 16) = a + 16#64 := rfl
  rw [CellAt, e0, e16]
  have r0 : ((((M.setMem a (Spec.Layout.ofBool odd ^^^ 1#64)).setMem (a + 8#64) 0#64).setMem (a + 16#64)
      1#64).setMem (a + 24#64) (Spec.Layout.ofBool odd ^^^ 1#64)).getMem a = Spec.Layout.ofBool odd ^^^ 1#64 := by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_add rfl), MachineState.getMem_setMem_ne (Tactic.ne_add rfl),
      MachineState.getMem_setMem_ne (Tactic.ne_add rfl), MachineState.getMem_setMem_eq]
  have r8 : ((((M.setMem a (Spec.Layout.ofBool odd ^^^ 1#64)).setMem (a + 8#64) 0#64).setMem (a + 16#64)
      1#64).setMem (a + 24#64) (Spec.Layout.ofBool odd ^^^ 1#64)).getMem (a + 8#64) = 0#64 := by
    rw [MachineState.getMem_setMem_ne (Tactic.add_ne_add rfl), MachineState.getMem_setMem_ne (Tactic.add_ne_add rfl),
      MachineState.getMem_setMem_eq]
  have r16 : ((((M.setMem a (Spec.Layout.ofBool odd ^^^ 1#64)).setMem (a + 8#64) 0#64).setMem (a + 16#64)
      1#64).setMem (a + 24#64) (Spec.Layout.ofBool odd ^^^ 1#64)).getMem (a + 16#64) = 1#64 := by
    rw [MachineState.getMem_setMem_ne (Tactic.add_ne_add rfl), MachineState.getMem_setMem_eq]
  cases odd
  · exact ⟨⟨r0, r8⟩, ⟨r16, by rw [h24, MachineState.getMem_setMem_eq]; rfl⟩⟩
  · exact ⟨r0, ⟨r16, by rw [h24, MachineState.getMem_setMem_eq]; rfl⟩⟩

set_option rv_sym.heap true in
/-- **`keccak_cell_lanes` returns `keccakCellLanesRust odd`**, with no stack. -/
theorem total (hp : p[i]? = some (tmpl L)) : CellLanesF env p i 0 := by
  intro odd
  rv_autoT hp stop [72, 78]
  all_goals
    have hw' : InWin env (regs .x10) cellBytes := hpre_7
    have h416 : cellBytes = 416 := rfl
    have hl := hpre_10.heapEnd_le
    have hK0 : Kept env top (regs .x10) cellBytes m m := ⟨Env.Frame.refl hpre_5, hpre_4, rfl⟩
    unfold InWin at hw'
  on_goal 1 => rv_symT hp stop [78]
  all_goals
    refine loop_ok hp hk ⟨hpre_6, hpre_7⟩ hpre_10 11 _ _
      ⟨⟨rfl, AbiRegs.refl rfl, ?_, le_rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
    · repeat (refine Proof.Runtime.MemsetT.Kept.setMem ?_ hw' ?_ ?_ ?_ _)
      all_goals first | exact hK0 | (rw [toNat_add_ofNat (by omega)]; omega) | omega
    · dsimp only [Tactic.rf]; rw [toNat_add_ofNat (by omega)]
    · dsimp only [Tactic.rf]; cases odd <;> rfl
    · cases odd <;> first
        | (simp [Spec.Layout.ofBool, BinOp.eval, BitVec.ult] at hc; done)
        | (simp [Spec.Layout.ofBool, BinOp.eval, BitVec.ult] at hc_1; done)
        | exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    · intro c hc
      obtain rfl : c = 0 := by omega
      exact cell0

end Rv64mc.Proof.Layout.KeccakCellLanesW
