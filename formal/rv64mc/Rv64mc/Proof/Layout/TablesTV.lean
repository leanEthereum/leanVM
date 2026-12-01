/-
  Rv64mc.Proof.Layout.TablesTV

  The values of a `Table` that `tables` (function 175) builds, as its join invariants carry them (`TV`): the `Table`
  at `T` has a `Vec<E>` holding `pad` in a buffer below `NEXT` off the block `[B, B + 480)`, and a `Flushes` at
  `T + 24` holding `fl` robustly (`FlushesRobust.FR`) on a set that, below its bound, avoids the block. So it is kept
  by a memory agreeing on the `Table`'s 72 bytes and below `NEXT` off the block (`TV.keep`), which is all that the
  copies into the block leave (`TablesT.Copy`), and moved by a copy of its nine words (`TV.move`); at the end it
  gives the `Vec<E>`'s list and `FlushesIn` (`TV.get`).

  `GF` and `BTF` are `TablesT.Mid.G` and `TablesT.Copy.BT` with every `Table` built so far `TV` at the Model's value
  (`TablesVals.tab_eq`, `tab5_eq`).

  ## Main definitions

  * `TV`, `padOf`, `flOf`, `GF`, `BTF`

  ## Main results

  * `TV.keep`, `TV.move`, `TV.get`, `TV.ofFR`, `GF.agree`
-/

import Rv64mc.Proof.Layout.TablesT.Copy
import Rv64mc.Proof.Layout.TablesVals
import Rv64mc.Proof.Layout.FlushesRobust

namespace Rv64mc.Proof.Layout.TablesT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecHdrT (vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Runtime.SavedT (MemOk)
open Rv64mc.Proof.Layout.PairW (FlushesIn)
open Rv64mc.Proof.Layout.StateDerivedT (top_sub)
open Rv64mc.Proof.Layout.FlushesRobust (FR Words6)
open Rv64mc.Proof.Layout.TablesVals (padW widthW flW)
open Rv64mc.Proof.Layout.TablesBaseT
open LeanVM.Protocol.Verifier (Flushes)

variable {env : Env}

/-- **The values of the `Table` at `T`**: its `Vec<E>` holding `pad` in a buffer below `NEXT` off the block, its
    `Flushes` holding `fl` robustly on a set avoiding the block below its bound, at most `NEXT`. -/
def TV (env : Env) (B : Word) (M : MachineState) (T : Word) (pad : List (Word × Word)) (fl : Flushes) : Prop :=
  (∃ (S : Word → Prop) (N : Nat), (∀ x : Word, S x → x.toNat < N → x.toNat < B.toNat ∨ B.toNat + 480 ≤ x.toNat) ∧
    N ≤ (env.next M).toNat ∧ FR env S N M (T + 24#64) fl) ∧
  (vecLen M T).toNat = pad.length ∧ EListAt M (vecPtr M T) pad ∧
  (vecPtr M T).toNat + 16 * pad.length ≤ (env.next M).toNat ∧
  ((vecPtr M T).toNat + 16 * pad.length ≤ B.toNat ∨ B.toNat + 480 ≤ (vecPtr M T).toNat)

/-- `TV` from its parts, the `Flushes`' value robust on `[L, N)` with `L` past the block. -/
theorem TV.ofFR {B : Word} {M : MachineState} {T : Word} {pad : List (Word × Word)} {fl : Flushes} {L N : Nat}
    (hF : FR env (fun x => L ≤ x.toNat) N M (T + 24#64) fl) (hL : B.toNat + 480 ≤ L ∨ N ≤ B.toNat)
    (hN : N ≤ (env.next M).toNat) (hl : (vecLen M T).toNat = pad.length) (hE : EListAt M (vecPtr M T) pad)
    (hb : (vecPtr M T).toNat + 16 * pad.length ≤ (env.next M).toNat)
    (hB : (vecPtr M T).toNat + 16 * pad.length ≤ B.toNat ∨ B.toNat + 480 ≤ (vecPtr M T).toNat) :
    TV env B M T pad fl :=
  ⟨⟨_, N, fun x (hx : L ≤ x.toNat) hxN => by omega, hN, hF⟩, hl, hE, hb, hB⟩

/-- **Kept** by a memory agreeing on the `Table`'s 72 bytes and below `NEXT` off the block, `NEXT` no lower. -/
theorem TV.keep {B : Word} {M M' : MachineState} {T : Word} {pad : List (Word × Word)} {fl : Flushes}
    (h : TV env B M T pad fl) (hn : (env.next M).toNat ≤ (env.next M').toNat) (hT : T.toNat + 72 < 2 ^ 64)
    (hs : ∀ b : Word, T.toNat ≤ b.toNat → b.toNat < T.toNat + 72 → M'.getMem b = M.getMem b)
    (hk : ∀ x : Word, x.toNat < (env.next M).toNat → (x.toNat < B.toNat ∨ B.toNat + 480 ≤ x.toNat) →
      M'.getMem x = M.getMem x) :
    TV env B M' T pad fl := by
  obtain ⟨⟨S, N, hS, hN, hF⟩, hl, hE, hb, hB⟩ := h
  have e8 : (T + 8#64).toNat = T.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (T + 16#64).toNat = T.toNat + 16 := toNat_add_ofNat (by omega)
  have e24 : (T + 24#64).toNat = T.toNat + 24 := toNat_add_ofNat (by omega)
  have ep : vecPtr M' T = vecPtr M T := by rw [vecPtr_eq, vecPtr_eq, hs _ (by omega) (by omega)]
  have el : vecLen M' T = vecLen M T := by rw [vecLen_eq, vecLen_eq, hs _ (by omega) (by omega)]
  refine ⟨⟨S, N, hS, by omega, hF.keep (fun x hx hxN => hk x (by omega) (hS x hx hxN)) (by omega)
    fun b l1 l2 => hs b (by omega) (by omega)⟩, by rw [el]; exact hl, ?_, by rw [ep]; omega, by rw [ep]; exact hB⟩
  rw [ep]
  exact hE.keep fun b hb' => by
    unfold InRange at hb'; simp only [Layouts.E.byteSize] at hb'; exact hk b (by omega) (by omega)

/-- **Moved** to `D` of `M'`: its nine words copied, `NEXT` no lower, below `NEXT` off the block kept. -/
theorem TV.move {B : Word} {M M' : MachineState} {T D : Word} {pad : List (Word × Word)} {fl : Flushes}
    (h : TV env B M T pad fl) (hn : (env.next M).toNat ≤ (env.next M').toNat)
    (hc : ∀ w, w < 9 → M'.getMem (D + BitVec.ofNat 64 (8 * w)) = M.getMem (T + BitVec.ofNat 64 (8 * w)))
    (hk : ∀ x : Word, x.toNat < (env.next M).toNat → (x.toNat < B.toNat ∨ B.toNat + 480 ≤ x.toNat) →
      M'.getMem x = M.getMem x) :
    TV env B M' D pad fl := by
  obtain ⟨⟨S, N, hS, hN, hF⟩, hl, hE, hb, hB⟩ := h
  have e : ∀ (x : Word) (j : Nat), x + 24#64 + BitVec.ofNat 64 (8 * j) = x + BitVec.ofNat 64 (8 * (j + 3)) :=
    fun x j => by rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega
  have c : ∀ j, j < 6 → M'.getMem (D + 24#64 + BitVec.ofNat 64 (8 * j)) =
      M.getMem (T + 24#64 + BitVec.ofNat 64 (8 * j)) := fun j hj => by rw [e, e]; exact hc _ (by omega)
  have hw : Words6 M' (D + 24#64) M (T + 24#64) := by
    have c0 := c 0 (by omega); have c1 := c 1 (by omega); have c2 := c 2 (by omega)
    have c3 := c 3 (by omega); have c4 := c 4 (by omega); have c5 := c 5 (by omega)
    simp only [Nat.mul_zero, BitVec.add_zero] at c0
    exact ⟨c0, c1, c2, c3, c4, c5⟩
  have ep : vecPtr M' D = vecPtr M T := hc 1 (by omega)
  have el : vecLen M' D = vecLen M T := hc 2 (by omega)
  refine ⟨⟨S, N, hS, by omega, hF.move (fun x hx hxN => hk x (by omega) (hS x hx hxN)) hw⟩, by rw [el]; exact hl,
    ?_, by rw [ep]; omega, by rw [ep]; exact hB⟩
  rw [ep]
  exact hE.keep fun b hb' => by
    unfold InRange at hb'; simp only [Layouts.E.byteSize] at hb'; exact hk b (by omega) (by omega)

/-- **The values**: the `Vec<E>`'s length and list, the `Flushes` holding `fl`. -/
theorem TV.get {B : Word} {M : MachineState} {T : Word} {pad : List (Word × Word)} {fl : Flushes}
    (h : TV env B M T pad fl) :
    (vecLen M T).toNat = pad.length ∧ EListAt M (vecPtr M T) pad ∧ FlushesIn env M (T + 24#64) fl := by
  obtain ⟨⟨S, N, -, hN, hF⟩, hl, hE, -, -⟩ := h
  exact ⟨hl, hE, hF.get hN⟩

/-- The padding of the `Table` `i`, as limbs. -/
def padOf (i : Nat) : List (Word × Word) := (Model.tablesRust.getD i default).padding.map Model.limbs

/-- The flushes of the `Table` `i`. -/
def flOf (i : Nat) : Flushes := (Model.tablesRust.getD i default).flushes

theorem padOf_lt {i : Nat} (hi : i < 5) : padOf i = List.replicate (widthW i) (0#64, 0#64) := by
  rw [padOf, TablesVals.tab_eq hi, TablesVals.pad_rep]

theorem flOf_lt {i : Nat} (hi : i < 5) : flOf i = flW i := by rw [flOf, TablesVals.tab_eq hi]

theorem padOf_five : padOf 5 = padW 25 := by rw [padOf, TablesVals.tab5_eq, TablesVals.padW_25]

theorem flOf_five : flOf 5 = Model.flushesKeccakRust := by rw [flOf, TablesVals.tab5_eq]

/-- **`G` with values**: the `KECCAK` `Table` at `top - 920` and the `k` frame `Table`s from `top - 400` at the
    Model's values. -/
def GF (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (B : Word) (k : Nat) (M : MachineState) :
    Prop :=
  G env top ret regs m B k M ∧ TV env B M (top + 18446744073709550696#64) (padOf 5) (flOf 5) ∧
    ∀ j, j < k → TV env B M (top + tw j) (padOf j) (flOf j)

/-- **`GF` kept** by a memory agreeing on the `Table`s and below `NEXT` off the block. -/
theorem GF.agree {m M M1 : MachineState} {top ret B : Word} {regs : Reg → Word} {k : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 928 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hk4 : k ≤ 4) (h : GF env top ret regs m B k M) (hM1 : MemOk env top Tactic.F cs (vs ret regs) m M1)
    (hn : (env.next M).toNat ≤ (env.next M1).toNat)
    (hk : ∀ x : Word, (Prot top k x ∨ x.toNat < (env.next M).toNat ∧ (x.toNat < B.toNat ∨ B.toNat + 480 ≤ x.toNat)) →
      M1.getMem x = M.getMem x) :
    GF env top ret regs m B k M1 := by
  obtain ⟨hG, hK, hT⟩ := h
  have htl := hW.top_le
  have q920 := top_sub (top := top) (c := 18446744073709550696#64) (k := 920) rfl (by omega)
  refine ⟨hG.agree hW hlim h16 hk4 hM1 hn hk, hK.keep hn (by omega)
    (fun b l1 l2 => hk b (.inl (.inl ⟨by omega, by omega⟩))) (fun x l1 l2 => hk x (.inr ⟨l1, l2⟩)),
    fun j hj => (hT j hj).keep hn ?_ (fun b l1 l2 => hk b (.inl (.inr ?_))) (fun x l1 l2 => hk x (.inr ⟨l1, l2⟩))⟩
  · have := tw_nat (top := top) (by omega : j < 4) (by omega); omega
  · have := tw_nat (top := top) (by omega : j < 4) (by omega); omega

/-- **`BT` with values**: the first `c` `Table`s of the buffer at the Model's values. -/
def BTF (env : Env) (B : Word) (M : MachineState) (c : Nat) : Prop :=
  BT env B M c ∧ ∀ i, i < c → TV env B M (B + BitVec.ofNat 64 (80 * i)) (padOf i) (flOf i)

end Rv64mc.Proof.Layout.TablesT
