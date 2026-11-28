/-
  Rv64mc.Proof.Layout.MemoryColsF

  `Flushes::memory_cols(&mut self, address, count, columns)` returns `Model.FlushesRust.memoryCols`:
  `MemoryColsT`'s total contract with `self` holding `fl`, `address` holding `addr` (every buffer below `NEXT`),
  `count`'s value `c` and `columns` holding the words `cols` in its precondition, and `self` holding
  `memoryCols fl addr count (cols.map toNat)` in its postcondition. The proof is `MemoryColsT.total`'s run with
  `memory` taken by its functional contract (`MemoryF`) at the Model's two limbs (`valsM`): on either branch the
  array at `sp` holds them, `col(columns[0], 0)` moved from `top - 80` and either `col(columns[1], 0)` moved from
  `top - 80` or `constant(ZERO)` moved from `top - 208` (`finA_vals`, `finB_vals`).

  ## Main definitions

  * `ColsKept`, `PreF`, `PostF`, `SpecF`, `specW`, `valsM`

  ## Main results

  * `valsM_one`, `valsM_two`, `finA_vals`, `finB_vals`, `totalF`
-/

import Rv64mc.Proof.Layout.MemoryColsT
import Rv64mc.Proof.Layout.MemoryF

namespace Rv64mc.Proof.Layout.MemoryColsF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Layout.FormReprT (FormT vecT_lt)
open Rv64mc.Proof.Layout.PairT (FlushesT OutT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.FormInKeep (formIn_move formIn_keep)
open Rv64mc.Proof.Layout.AddScaledVals (formIn_mono)
open Rv64mc.Proof.Layout.ConcatFormF (SliceV formIn_lo)
open Rv64mc.Proof.Layout.PairW (FlushesIn)
open Rv64mc.Proof.Layout.StateDerivedF (flushesIn_keep)
open Rv64mc.Proof.Layout.MemoryColsT
open Rv64mc.Gen.Verifier.Layout.Flushes.MemoryCols (Link tmpl)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-- **`n` bytes at `a` no call from `top` writes**: below `NEXT`, at or above `top` (a caller's frame), or between
    the heap's end and `NEXT`'s word (the static data). -/
def ColsKept (env : Env) (m : MachineState) (top a : Word) (n : Nat) : Prop :=
  a.toNat + n ≤ (env.next m).toNat ∨ top.toNat ≤ a.toNat ∨
    (env.heapEnd.toNat ≤ a.toNat ∧ a.toNat + n ≤ env.nextAddr.toNat)

/-- **The functional precondition**: `PreT`, `self` holding `fl`, `address` holding `addr` (buffers below `NEXT`),
    `count` the number `c`, `columns` holding the words `cols` where no call writes them (`ColsKept`). -/
def PreF (env : Env) (fl : Flushes) (addr : Form) (c : Nat) (cols : List Word) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  PreT env regs m ∧ FlushesIn env m (regs .x10) fl ∧ FormIn 0#64 (env.next m) m (regs .x11) addr ∧
    (regs .x12).toNat = c ∧ WordsAt m (regs .x13) cols ∧ (regs .x14).toNat = cols.length ∧
    ColsKept env m (regs .x2) (regs .x13) (8 * cols.length)

/-- **The functional postcondition**: `StateDerivedT.PostT`, `self` holding
    `memoryCols fl addr count (cols.map toNat)`. -/
def PostF (env : Env) (fl : Flushes) (addr : Form) (cols : List Word) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  StateDerivedT.PostT env regs m r' m' ∧
    FlushesIn env m' (regs .x10) (Model.FlushesRust.memoryCols fl addr (regs .x12).toNat (cols.map BitVec.toNat))

/-- **The functional total contract of `Flushes::memory_cols`.** -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fl addr c cols, HoldsT env p i need (PreF env fl addr c cols) (PostF env fl addr cols) OutT AbortStop

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fl addr c cols, HoldsW env p i need (PreF env fl addr c cols) (PostF env fl addr cols) OutT

theorem ofF {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecF env p i need) : specW env p i need :=
  fun fl addr c cols => (h fl addr c cols).holds_abort_code

/-- **The Model's two limbs** for the columns `cols`. -/
def valsM (cols : List Word) : List Form :=
  (List.range 2).map fun limb =>
    match (cols.map BitVec.toNat)[limb]? with
    | some column => Model.colRust column 0
    | none => Model.constantRust 0

theorem valsM_one {cols : List Word} (h : cols.length = 1) :
    valsM cols = [Model.colRust (cols[0]'(by omega)).toNat 0, Model.constantRust 0] := by
  match cols, h with
  | [a], _ => rfl

theorem valsM_two {cols : List Word} (h : 2 ≤ cols.length) :
    valsM cols = [Model.colRust (cols[0]'(by omega)).toNat 0, Model.colRust (cols[1]'(by omega)).toNat 0] := by
  match cols, h with
  | a :: b :: _, _ => rfl

theorem ofLimbsW_zero : Model.ofLimbsW (0#64, 0#64) = 0 := by
  rw [show ((0#64, 0#64) : Model.Limbs) = Model.limbs 0 from Model.limbs_zero.symm, Model.ofLimbsW_limbs]


/-! ## Values across the body -/

/-- **`self`'s and `address`'s values kept** by a memory the frame relates to the entry. -/
theorem mvals {m M : MachineState} {top : Word} {regs : Reg → Word} {fl : Flushes} {addr : Form}
    (hP : PreT env regs m) (h2 : regs .x2 = top) (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 208 ≤ top.toNat) (hF : env.Frame top Tactic.F m M)
    (hFl : FlushesIn env m (regs .x10) fl) (ha : FormIn 0#64 (env.next m) m (regs .x11) addr) :
    FlushesIn env M (regs .x10) fl ∧ FormIn 0#64 (env.next M) M (regs .x11) addr := by
  obtain ⟨⟨hV1, hV2, ⟨ha1, ha2⟩, -⟩, -, -, ⟨ho1, ho2⟩, -⟩ := hP
  rw [h2] at ha1 ho1
  have hlay := env.layout
  have htl := hW.top_le
  have hlt := vecT_lt hV1
  have kM := Rv64mc.Proof.Layout.ConcatFormT.keepM (by omega) hF
  refine ⟨flushesIn_keep hV1 hV2 hFl hF.1 (fun x hx => kM x (.inl hx)) (fun x l1 l2 => kM x (.inr (by omega))),
    formIn_mono (formIn_keep ha (fun j hj => kM _ (.inr ?_)) fun x _ h2 => kM x (.inl h2)) hF.1⟩
  rw [toNat_add_ofNat (by omega)]; omega

/-- **A column's word kept** by a memory the frame relates to the entry. -/
theorem col_word {m M : MachineState} {top : Word} {regs : Reg → Word} {cols : List Word} {k : Nat}
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hF : env.Frame top Tactic.F m M)
    (hO : ColsKept env m top (regs .x13) (8 * cols.length)) (hw : WordsAt m (regs .x13) cols)
    (hk : k < cols.length) : M.getMem (regs .x13 + BitVec.ofNat 64 (8 * k)) = cols[k] := by
  have := hw.1
  have hlay := env.layout
  have hx := hF.2.1
  have hn := hF.1
  have e : (regs .x13 + BitVec.ofNat 64 (8 * k)).toNat = (regs .x13).toNat + 8 * k := toNat_add_ofNat (by omega)
  rw [hF.2.2 _ fun hw' => by
    rcases hw' with hw' | hw' | hw' | hw'
    · rw [e] at hw'; unfold ColsKept at hO; omega
    · rw [e] at hw'; unfold ColsKept at hO; omega
    · rw [hw'] at e; unfold ColsKept at hO; omega
    · exact hw']
  exact hw.2 k hk

/-- **The array after `finB`**: `col(columns[0], 0)` moved from `top - 80` in `M2`, `constant(ZERO)` from
    `top - 208` in `M3`. -/
theorem finB_vals {M2 M3 : MachineState} {top lo0 : Word} {f0 f1 : Form}
    (hlim : env.stackLimit.toNat + 208 ≤ top.toNat) (hx3 : (env.next M3).toNat ≤ env.heapEnd.toNat)
    (n23 : (env.next M2).toNat ≤ (env.next M3).toNat)
    (k32 : ∀ x : Word, x.toNat < (env.next M2).toNat → M3.getMem x = M2.getMem x)
    (e0 : FormIn lo0 (env.next M2) M2 (top + 18446744073709551536#64) f0)
    (e1 : FormIn (env.next M2) (env.next M3) M3 (top + 18446744073709551408#64) f1) :
    SliceV env (finB M3 M2 top) (top + 18446744073709551408#64) 2#64 [f0, f1] := by
  have hlay := env.layout
  have t208 := top_sub (top := top) (c := 18446744073709551408#64) (k := 208) rfl (by omega)
  have t200 := top_sub (top := top) (c := 18446744073709551416#64) (k := 200) rfl (by omega)
  have t192 := top_sub (top := top) (c := 18446744073709551424#64) (k := 192) rfl (by omega)
  have t184 := top_sub (top := top) (c := 18446744073709551432#64) (k := 184) rfl (by omega)
  have t176 := top_sub (top := top) (c := 18446744073709551440#64) (k := 176) rfl (by omega)
  have t168 := top_sub (top := top) (c := 18446744073709551448#64) (k := 168) rfl (by omega)
  have t112 := top_sub (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t96 := top_sub (top := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  have t88 := top_sub (top := top) (c := 18446744073709551528#64) (k := 88) rfl (by omega)
  have t80 := top_sub (top := top) (c := 18446744073709551536#64) (k := 80) rfl (by omega)
  have t72 := top_sub (top := top) (c := 18446744073709551544#64) (k := 72) rfl (by omega)
  have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
  have g : ∀ x : Word, x.toNat < top.toNat - 208 → (finB M3 M2 top).getMem x = M3.getMem x := fun x hx => by
    unfold finB; repeat rw [get_ne (by omega)]
  have nB : env.next (finB M3 M2 top) = env.next M3 := g _ (by omega)
  refine ⟨rfl, by simp only [List.length_cons, List.length_nil]; omega, fun k hk => ?_⟩
  simp only [List.length_cons, List.length_nil] at hk
  rw [nB]
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero]
    refine formIn_mono (formIn_lo (formIn_move e0 (fun j hj => ?_) fun x _ h2 => by
      rw [g x (by omega), k32 x h2]) (by simp)) n23
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · show (finB M3 M2 top).getMem (top + 18446744073709551408#64 + 0#64) =
        M2.getMem (top + 18446744073709551536#64 + 0#64)
      rw [BitVec.add_zero, BitVec.add_zero]
      unfold finB; repeat rw [get_ne (by omega)]
      rw [MachineState.getMem_setMem_eq]
    · show (finB M3 M2 top).getMem (top + 18446744073709551408#64 + 8#64) =
        M2.getMem (top + 18446744073709551536#64 + 8#64)
      rw [show top + 18446744073709551408#64 + 8#64 = top + 18446744073709551416#64 by rw [BitVec.add_assoc]; rfl,
        show top + 18446744073709551536#64 + 8#64 = top + 18446744073709551544#64 by rw [BitVec.add_assoc]; rfl]
      unfold finB; repeat rw [get_ne (by omega)]
      rw [MachineState.getMem_setMem_eq]
    · show (finB M3 M2 top).getMem (top + 18446744073709551408#64 + 16#64) =
        M2.getMem (top + 18446744073709551536#64 + 16#64)
      rw [show top + 18446744073709551408#64 + 16#64 = top + 18446744073709551424#64 by
        rw [BitVec.add_assoc]; rfl, show top + 18446744073709551536#64 + 16#64 = top + 18446744073709551552#64 by
        rw [BitVec.add_assoc]; rfl]
      unfold finB; repeat rw [get_ne (by omega)]
      rw [MachineState.getMem_setMem_eq]
  · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    rw [show top + 18446744073709551408#64 + BitVec.ofNat 64 (24 * 1) = top + 18446744073709551432#64 by
      rw [BitVec.add_assoc]; rfl]
    refine formIn_lo (formIn_move e1 (fun j hj => ?_) fun x _ h2 => g x (by omega)) (by simp)
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · show (finB M3 M2 top).getMem (top + 18446744073709551432#64 + 0#64) =
        M3.getMem (top + 18446744073709551408#64 + 0#64)
      rw [BitVec.add_zero, BitVec.add_zero]
      unfold finB; repeat rw [get_ne (by omega)]
      rw [MachineState.getMem_setMem_eq]
    · show (finB M3 M2 top).getMem (top + 18446744073709551432#64 + 8#64) =
        M3.getMem (top + 18446744073709551408#64 + 8#64)
      rw [show top + 18446744073709551432#64 + 8#64 = top + 18446744073709551440#64 by rw [BitVec.add_assoc]; rfl,
        show top + 18446744073709551408#64 + 8#64 = top + 18446744073709551416#64 by rw [BitVec.add_assoc]; rfl]
      unfold finB; repeat rw [get_ne (by omega)]
      rw [MachineState.getMem_setMem_eq]
    · show (finB M3 M2 top).getMem (top + 18446744073709551432#64 + 16#64) =
        M3.getMem (top + 18446744073709551408#64 + 16#64)
      rw [show top + 18446744073709551432#64 + 16#64 = top + 18446744073709551448#64 by
        rw [BitVec.add_assoc]; rfl, show top + 18446744073709551408#64 + 16#64 = top + 18446744073709551424#64 by
        rw [BitVec.add_assoc]; rfl]
      unfold finB; rw [MachineState.getMem_setMem_eq]

/-- **The array after `finA`**: `col(columns[0], 0)` moved from `top - 80` in `M2`, `col(columns[1], 0)` from
    `top - 80` in `M6`. -/
theorem finA_vals {M2 M6 : MachineState} {top lo0 lo1 : Word} {f0 f1 : Form}
    (hlim : env.stackLimit.toNat + 208 ≤ top.toNat) (hx3 : (env.next M6).toNat ≤ env.heapEnd.toNat)
    (n23 : (env.next M2).toNat ≤ (env.next M6).toNat)
    (k32 : ∀ x : Word, x.toNat < (env.next M2).toNat → M6.getMem x = M2.getMem x)
    (e0 : FormIn lo0 (env.next M2) M2 (top + 18446744073709551536#64) f0)
    (e1 : FormIn lo1 (env.next M6) M6 (top + 18446744073709551536#64) f1) :
    SliceV env (finA M6 M2 top) (top + 18446744073709551408#64) 2#64 [f0, f1] := by
  have hlay := env.layout
  have t208 := top_sub (top := top) (c := 18446744073709551408#64) (k := 208) rfl (by omega)
  have t200 := top_sub (top := top) (c := 18446744073709551416#64) (k := 200) rfl (by omega)
  have t192 := top_sub (top := top) (c := 18446744073709551424#64) (k := 192) rfl (by omega)
  have t184 := top_sub (top := top) (c := 18446744073709551432#64) (k := 184) rfl (by omega)
  have t176 := top_sub (top := top) (c := 18446744073709551440#64) (k := 176) rfl (by omega)
  have t168 := top_sub (top := top) (c := 18446744073709551448#64) (k := 168) rfl (by omega)
  have t112 := top_sub (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t96 := top_sub (top := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  have t88 := top_sub (top := top) (c := 18446744073709551528#64) (k := 88) rfl (by omega)
  have t80 := top_sub (top := top) (c := 18446744073709551536#64) (k := 80) rfl (by omega)
  have t72 := top_sub (top := top) (c := 18446744073709551544#64) (k := 72) rfl (by omega)
  have t64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
  have g : ∀ x : Word, x.toNat < top.toNat - 208 → (finA M6 M2 top).getMem x = M6.getMem x := fun x hx => by
    unfold finA; repeat rw [get_ne (by omega)]
  have nB : env.next (finA M6 M2 top) = env.next M6 := g _ (by omega)
  refine ⟨rfl, by simp only [List.length_cons, List.length_nil]; omega, fun k hk => ?_⟩
  simp only [List.length_cons, List.length_nil] at hk
  rw [nB]
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero]
    refine formIn_mono (formIn_lo (formIn_move e0 (fun j hj => ?_) fun x _ h2 => by
      rw [g x (by omega), k32 x h2]) (by simp)) n23
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · show (finA M6 M2 top).getMem (top + 18446744073709551408#64 + 0#64) =
        M2.getMem (top + 18446744073709551536#64 + 0#64)
      rw [BitVec.add_zero, BitVec.add_zero]
      unfold finA; repeat rw [get_ne (by omega)]
      rw [MachineState.getMem_setMem_eq]
    · show (finA M6 M2 top).getMem (top + 18446744073709551408#64 + 8#64) =
        M2.getMem (top + 18446744073709551536#64 + 8#64)
      rw [show top + 18446744073709551408#64 + 8#64 = top + 18446744073709551416#64 by rw [BitVec.add_assoc]; rfl,
        show top + 18446744073709551536#64 + 8#64 = top + 18446744073709551544#64 by rw [BitVec.add_assoc]; rfl]
      unfold finA; repeat rw [get_ne (by omega)]
      rw [MachineState.getMem_setMem_eq]
    · show (finA M6 M2 top).getMem (top + 18446744073709551408#64 + 16#64) =
        M2.getMem (top + 18446744073709551536#64 + 16#64)
      rw [show top + 18446744073709551408#64 + 16#64 = top + 18446744073709551424#64 by
        rw [BitVec.add_assoc]; rfl, show top + 18446744073709551536#64 + 16#64 = top + 18446744073709551552#64 by
        rw [BitVec.add_assoc]; rfl]
      unfold finA; repeat rw [get_ne (by omega)]
      rw [MachineState.getMem_setMem_eq]
  · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    rw [show top + 18446744073709551408#64 + BitVec.ofNat 64 (24 * 1) = top + 18446744073709551432#64 by
      rw [BitVec.add_assoc]; rfl]
    refine formIn_lo (formIn_move e1 (fun j hj => ?_) fun x _ h2 => g x (by omega)) (by simp)
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · show (finA M6 M2 top).getMem (top + 18446744073709551432#64 + 0#64) =
        M6.getMem (top + 18446744073709551536#64 + 0#64)
      rw [BitVec.add_zero, BitVec.add_zero]
      unfold finA; repeat rw [get_ne (by omega)]
      rw [MachineState.getMem_setMem_eq]
    · show (finA M6 M2 top).getMem (top + 18446744073709551432#64 + 8#64) =
        M6.getMem (top + 18446744073709551536#64 + 8#64)
      rw [show top + 18446744073709551432#64 + 8#64 = top + 18446744073709551440#64 by rw [BitVec.add_assoc]; rfl,
        show top + 18446744073709551536#64 + 8#64 = top + 18446744073709551544#64 by rw [BitVec.add_assoc]; rfl]
      unfold finA; repeat rw [get_ne (by omega)]
      rw [MachineState.getMem_setMem_eq]
    · show (finA M6 M2 top).getMem (top + 18446744073709551432#64 + 16#64) =
        M6.getMem (top + 18446744073709551536#64 + 16#64)
      rw [show top + 18446744073709551432#64 + 16#64 = top + 18446744073709551448#64 by
        rw [BitVec.add_assoc]; rfl, show top + 18446744073709551536#64 + 16#64 = top + 18446744073709551552#64 by
        rw [BitVec.add_assoc]; rfl]
      unfold finA; rw [MachineState.getMem_setMem_eq]

/-- `memory`'s functional precondition, sealed so that the executor leaves it as one goal. -/
@[irreducible] def MPreF (env : Env) (fl : Flushes) (addr : Form) (c : Nat) (vals : List Form) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  MemoryF.PreF env fl addr c vals regs m

/-- `memory`'s functional postcondition, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def MPostF (env : Env) (fl : Flushes) (addr : Form) (vals : List Form) (regs : Reg → Word)
    (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  MemoryF.PostF env fl addr vals regs m r' m'

theorem mPostF_flushes {fl : Flushes} {addr : Form} {vals : List Form} {regs r' : Reg → Word} {m m' : MachineState}
    {a : Word} (h : MPostF env fl addr vals regs m r' m') (ha : regs .x10 = a) :
    FlushesIn env m' a (Model.FlushesRust.memory fl addr (regs .x12).toNat vals) := by
  unfold MPostF at h; rw [← ha]; exact h.2

/-- The frame up to the first `constant`'s return. -/
theorem frame1 {m S m1 : MachineState} {top : Word} {R1 : Reg → Word} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 208 ≤ top.toNat) (hF0 : env.Frame top Tactic.F m S)
    (d1 : env.Frame (top + 18446744073709551408#64) (Spec.Layout.Term.Out R1 S) S m1)
    (r1 : R1 .x10 = top + 18446744073709551408#64) : env.Frame top Tactic.F m m1 := by
  have hlay := env.layout
  have htl := hW.top_le
  have t208 := top_sub (top := top) (c := 18446744073709551408#64) (k := 208) rfl (by omega)
  have o1 := out_of (M := S) (k := 208) rfl (by omega) r1
  exact hF0.trans d1 (by omega) fun x hx => .inl (by have := o1 x hx; omega)

theorem mPostF_post {fl : Flushes} {addr : Form} {vals : List Form} {regs r' : Reg → Word} {m m' : MachineState}
    (h : MPostF env fl addr vals regs m r' m') : MPost env regs m r' m' := by
  unfold MPostF at h; unfold MPost; exact h.1

/-- The functional precondition, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def PreFS (env : Env) (fl : Flushes) (addr : Form) (c : Nat) (cols : List Word) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  PreF env fl addr c cols regs m

theorem preFS_eq {fl : Flushes} {addr : Form} {c : Nat} {cols : List Word} :
    PreFS env fl addr c cols = PreF env fl addr c cols := by unfold PreFS; rfl

set_option rv_sym.heap true in
/-- **`Flushes::memory_cols` returns `Model.FlushesRust.memoryCols`.** -/
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needM : Nat} (hnK : 208 + Constant.need ≤ need) (hnC : 208 + needC ≤ need)
    (hnM : 208 + needM ≤ need)
    (hconst : ConstantAlT.specT env p L.constant.idx) (hcol : ColAlT.colSpecT env p L.col.idx needC)
    (hmem : MemoryF.SpecF env p L.memory.idx needM) : SpecF env p i need := by
  intro fl addr c cols
  have hmem' : HoldsT env p L.memory.idx needM (MPreF env fl addr c (valsM cols)) (MPostF env fl addr (valsM cols))
      OutT AbortStop := by
    unfold MPreF MPostF; exact hmem _ _ _ _
  suffices h : HoldsT env p i need (PreFS env fl addr c cols) (PostF env fl addr cols) OutT AbortStop by
    rwa [preFS_eq] at h
  rv_autoT hp with [hL, hnK, hnC, hnM] using [hconst (Model.ofLimbsW (0#64, 0#64)), hcol, hmem']
  all_goals
    have hP0 : PreF env fl addr c cols regs m := by rw [← preFS_eq]; exact hpre_6
    have hP := hP0.1
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 208 ≤ top.toNat := by omega
    have hc1 : 1 ≤ (regs .x14).toNat := hP.2.2.2.2.2.1
    have hcw := hP.2.2.2.2.2.2.1
    have hca : (regs .x13).toNat % 8 = 0 := hP.2.2.2.2.2.2.2
    rw [inWindow_iff] at hcw
  all_goals try (rw [inWindow_iff]; omega)
  all_goals try omega
  all_goals try
    have x8 : (regs .x13 + 8#64).toNat = (regs .x13).toNat + 8 := toNat_add_ofNat (by omega)
    have one : (1#64).toNat = 1 := rfl
    rw [BitVec.lt_def, one] at hc
    first
      | (rw [inWindow_iff, x8]; omega)
      | (rw [x8]; omega)
  all_goals
    obtain ⟨F2, S2, G0⟩ := at2 hpre_8 hpre_7 hlim (saved_frame (ret := ret) (regs := regs) hpre_5 hlim)
      hret1_14 rfl hret2_14 hret2_16 ⟨hret2_17, hret2_18⟩ rfl
    have hF1 := frame1 hpre_8 hlim (saved_frame (ret := ret) (regs := regs) hpre_5 hlim) hret1_14 rfl
    have hl : (regs .x14).toNat = cols.length := hP0.2.2.2.2.2.1
    have hO : ColsKept env m top (regs .x13) (8 * cols.length) := by rw [← hpre_2]; exact hP0.2.2.2.2.2.2
    have hw := hP0.2.2.2.2.1
    have hw0 : m1.getMem (regs .x13) = cols[0]'(by omega) := by
      have := col_word (k := 0) (by omega) hF1 hO hw (by omega); simpa using this
    have e0 : FormIn (env.next m1) (env.next m2) m2 (top + 18446744073709551536#64)
        (Model.colRust (cols[0]'(by omega)).toNat 0) := by
      have h := (hret2_16 : FormIn (env.next m1) (env.next m2) m2 (top + 18446744073709551536#64)
        (Model.colRust (m1.getMem (regs .x13)).toNat (0#64).toNat))
      rw [hw0] at h; exact h
  all_goals first
    | (obtain ⟨F3, S3, G1, n23, k32⟩ := at3 hpre_8 hpre_7 hlim F2 S2 hret3_14 rfl hret3_16 ⟨hret3_17, hret3_18⟩
       obtain ⟨FB, SB, PB⟩ := finB_ok hP hpre_2 hpre_8 hpre_7 hlim F3 S3 G0 G1 n23 k32
       first
         | (unfold MPreF MemoryF.PreF
            have hlen : cols.length = 1 := by
              rw [BitVec.le_def] at hc; have : (1#64).toNat = 1 := rfl; omega
            have e1 : FormIn (env.next m2) (env.next m3) m3 (top + 18446744073709551408#64) (Model.constantRust 0) := by
              have h := (hret3_16 : FormIn (env.next m2) (env.next m3) m3 (top + 18446744073709551408#64)
                (Model.constantRust (Model.ofLimbsW (0#64, 0#64))))
              rw [ofLimbsW_zero] at h; exact h
            obtain ⟨v1, v2⟩ := mvals hP hpre_2 hpre_8 hlim FB hP0.2.1 hP0.2.2.1
            refine ⟨PB _ rfl rfl rfl rfl, v1, v2, hP0.2.2.2.1, ?_⟩
            rw [valsM_one hlen]
            exact finB_vals hlim F3.2.1 n23 k32 e0 e1)
         | (obtain ⟨k4, F4, hPost⟩ := post hP hpre_2 hpre_8 hlim FB hret4_14 (mPostF_post hret4_16) rfl
            obtain ⟨s8, s16, s24, s32, s40, s48, s56⟩ := saved_read (ret := ret) (regs := regs) hlim
              fun x l1 l2 => (k4 x l1 l2).trans (SB x l1 l2)
            first
              | exact s8
              | exact ⟨⟨rfl, s16, s24, s32, s40, s48, s56, rfl, rfl, rfl, rfl, rfl, rfl⟩, F4, hret4_15, hPost _,
                by have h := mPostF_flushes hret4_16 rfl; unfold valsM at h; exact h⟩))
    | (obtain ⟨F5, S5, -, n25, k52⟩ := at3 hpre_8 hpre_7 hlim F2 S2 hret5_14 rfl hret5_16 ⟨hret5_17, hret5_18⟩
       obtain ⟨F6, S6, G1, n26, k62⟩ := at6 hpre_8 hpre_7 hlim F5 S5 n25 k52 hret6_14 rfl hret6_16
         ⟨hret6_17, hret6_18⟩
       obtain ⟨FA, SA, PA⟩ := finA_ok hP hpre_2 hpre_8 hpre_7 hlim F6 S6 G0 G1 n26 k62
       first
         | (unfold MPreF MemoryF.PreF
            have hlen : 2 ≤ cols.length := by
              rw [BitVec.lt_def] at hc; have : (1#64).toNat = 1 := rfl; omega
            have hw1 : m5.getMem (regs .x13 + 8#64) = cols[1]'(by omega) := by
              have := col_word (k := 1) (by omega) F5 hO hw (by omega); simpa using this
            have e1 : FormIn (env.next m5) (env.next m6) m6 (top + 18446744073709551536#64)
                (Model.colRust (cols[1]'(by omega)).toNat 0) := by
              have h := (hret6_16 : FormIn (env.next m5) (env.next m6) m6 (top + 18446744073709551536#64)
                (Model.colRust (m5.getMem (regs .x13 + 8#64)).toNat (0#64).toNat))
              rw [hw1] at h; exact h
            obtain ⟨v1, v2⟩ := mvals hP hpre_2 hpre_8 hlim FA hP0.2.1 hP0.2.2.1
            refine ⟨PA _ rfl rfl rfl rfl, v1, v2, hP0.2.2.2.1, ?_⟩
            rw [valsM_two hlen]
            exact finA_vals hlim F6.2.1 n26 k62 e0 e1)
         | (obtain ⟨k7, F7, hPost⟩ := post hP hpre_2 hpre_8 hlim FA hret7_14 (mPostF_post hret7_16) rfl
            obtain ⟨s8, s16, s24, s32, s40, s48, s56⟩ := saved_read (ret := ret) (regs := regs) hlim
              fun x l1 l2 => (k7 x l1 l2).trans (SA x l1 l2)
            first
              | exact s8
              | exact ⟨⟨rfl, s16, s24, s32, s40, s48, s56, rfl, rfl, rfl, rfl, rfl, rfl⟩, F7, hret7_15, hPost _,
                by have h := mPostF_flushes hret7_16 rfl; unfold valsM at h; exact h⟩))

end Rv64mc.Proof.Layout.MemoryColsF

/-- info: 'Rv64mc.Proof.Layout.MemoryColsF.totalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.MemoryColsF.totalF
