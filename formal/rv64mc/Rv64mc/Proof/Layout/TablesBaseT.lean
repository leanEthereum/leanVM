/-
  Rv64mc.Proof.Layout.TablesBaseT

  The contract of `tables` (function 175) and what its proof carries of the `Table`s it builds. `tables` builds six
  `Table`s in its frame, each a `Vec<E>` (`from_elem`) and a `Flushes` (`flushes_*`), allocates their buffer `B`
  (`480` bytes) after the first builder and before the others, and copies each `Table` into `B` (with its tag after
  it), then writes the header `(6, B, 6)` at `sret`.

  `FB env B M a`: the `Flushes` at `a` is a `Flushes` of `Form`s whose footprint (`FlushesMoveT.FFoot`) avoids `B`'s
  block; any memory agreeing below `NEXT` off that block, and on the 48 bytes, keeps it (`FB.move`, `FB.keep`), which
  is what the copies into `B` need. `TB`: a frame `Table`, its `Vec<E>` a vector and its `Flushes` `FB`. `KI`: the
  first builder's `Flushes` before `B` exists, its footprint below a bound `N` at most `NEXT` (`KI.keep`, `KI.fb`).

  ## Main definitions

  * `PreT`, `TabT`, `PostT`, `SpecT`, `FB`, `TB`, `KI`

  ## Main results

  * `FB.move`, `FB.keep`, `TB.copy`, `TB.keep`, `KI.keep`, `KI.fb`, `vkeep`
-/

import Rv64mc.Proof.Layout.FlushesSetT
import Rv64mc.Proof.Layout.SumFlatT

namespace Rv64mc.Proof.Layout.TablesBaseT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Proof.Layout.PairFormT (FlushesFormT)
open Rv64mc.Proof.Layout.FlushesMoveT (FFoot)

variable {env : Env}

/-- The total precondition: `sret` (`a0`) a caller's frame object of 24 bytes, 8-byte aligned. -/
def PreT (_env : Env) (regs : Reg → Word) (_m : MachineState) : Prop :=
  StackObj (regs .x2) (regs .x10) 24 ∧ (regs .x10).toNat % 8 = 0

/-- **The `Table` `i` of the buffer at `q`** (80 bytes each): its `Vec<E>` a vector, its `Flushes` (at `+ 24`) a
    `Flushes` of `Form`s, its tag (at `+ 72`) `i`. -/
def TabT (env : Env) (m : MachineState) (q : Word) (i : Nat) : Prop :=
  VecT env m (q + BitVec.ofNat 64 (80 * i)) 16 ∧ FlushesFormT env m (q + BitVec.ofNat 64 (80 * i + 24)) ∧
    m.getMem (q + BitVec.ofNat 64 (80 * i + 72)) = BitVec.ofNat 64 i

/-- The total postcondition: the `Vec<Table>` at `sret` a vector of six 80-byte elements, capacity six, its buffer
    fresh, each `Table` `TabT`. -/
def PostT (env : Env) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  VecT env m' (regs .x10) 80 ∧ vecCap m' (regs .x10) = 6#64 ∧ vecLen m' (regs .x10) = 6#64 ∧
    env.Fresh m m' (vecPtr m' (regs .x10)) 480 ∧ ∀ i, i < 6 → TabT env m' (vecPtr m' (regs .x10)) i

/-- **The total contract of `tables`**: it writes `sret`'s 24 bytes besides its stack and fresh memory, or the guest
    aborts. -/
def SpecT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostT env) SretVecOut AbortStop

/-- **A `Flushes` of `Form`s at `a` whose footprint avoids the block `[B, B + 480)`.** -/
def FB (env : Env) (B : Word) (M : MachineState) (a : Word) : Prop :=
  FlushesFormT env M a ∧ ∀ x, FFoot M a x → x.toNat < B.toNat ∨ B.toNat + 480 ≤ x.toNat

/-- **Moved** to `d`: the six words copied, `NEXT` no lower, every word below `NEXT` off the block kept. -/
theorem FB.move {B : Word} {M M' : MachineState} {a d : Word} (h : FB env B M a)
    (hn : (env.next M).toNat ≤ (env.next M').toNat) (hw : InWin env d 48) (hal : d.toNat % 8 = 0)
    (h0 : M'.getMem d = M.getMem a) (h8 : M'.getMem (d + 8#64) = M.getMem (a + 8#64))
    (h16 : M'.getMem (d + 16#64) = M.getMem (a + 16#64)) (h24 : M'.getMem (d + 24#64) = M.getMem (a + 24#64))
    (h32 : M'.getMem (d + 32#64) = M.getMem (a + 32#64)) (h40 : M'.getMem (d + 40#64) = M.getMem (a + 40#64))
    (hk : ∀ x : Word, x.toNat < (env.next M).toNat → (x.toNat < B.toNat ∨ B.toNat + 480 ≤ x.toNat) →
      M'.getMem x = M.getMem x) :
    FB env B M' d := by
  obtain ⟨hF, hb⟩ := h
  obtain ⟨hF', hsub, -⟩ := FlushesMoveT.move hF hn hw hal h0 h8 h16 h24 h32 h40
    fun x hx => hk x (FlushesMoveT.FFoot.lt hF hx) (hb x hx)
  exact ⟨hF', fun x hx => hb x (hsub x hx)⟩

/-- **Kept** by a memory agreeing on its 48 bytes and below `NEXT` off the block. -/
theorem FB.keep {B : Word} {M M' : MachineState} {a : Word} (h : FB env B M a)
    (hn : (env.next M).toNat ≤ (env.next M').toNat) (hw : InWin env a 48) (hal : a.toNat % 8 = 0)
    (hs : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 48 → M'.getMem b = M.getMem b)
    (hk : ∀ x : Word, x.toNat < (env.next M).toNat → (x.toNat < B.toNat ∨ B.toNat + 480 ≤ x.toNat) →
      M'.getMem x = M.getMem x) :
    FB env B M' a := by
  have hlt : a.toNat + 48 < 2 ^ 64 := by have := env.heapEnd.isLt; unfold InWin at hw; omega
  obtain ⟨w0, w8, w16, w24, w32, w40⟩ := StateDerivedT.kept48 hlt hs
  exact h.move hn hw hal w0 w8 w16 w24 w32 w40 hk

/-- **A `Table` at `a`**: its `Vec<E>` a vector, its `Flushes` `FB`. -/
def TB (env : Env) (B : Word) (M : MachineState) (a : Word) : Prop :=
  VecT env M a 16 ∧ FB env B M (a + 24#64)

/-- **Copied** to `d`: its nine words copied, `NEXT` no lower, every word below `NEXT` off the block kept. -/
theorem TB.copy {B : Word} {M M' : MachineState} {a d : Word} (h : TB env B M a)
    (hn : (env.next M).toNat ≤ (env.next M').toNat) (hw : InWin env d 72) (hal : d.toNat % 8 = 0)
    (hc : ∀ w, w < 9 → M'.getMem (d + BitVec.ofNat 64 (8 * w)) = M.getMem (a + BitVec.ofNat 64 (8 * w)))
    (hk : ∀ x : Word, x.toNat < (env.next M).toNat → (x.toNat < B.toNat ∨ B.toNat + 480 ≤ x.toNat) →
      M'.getMem x = M.getMem x) :
    TB env B M' d := by
  obtain ⟨hV, hF⟩ := h
  have hd : d.toNat + 72 < 2 ^ 64 := by have := env.heapEnd.isLt; unfold InWin at hw; omega
  have e24 : (d + 24#64).toNat = d.toNat + 24 := toNat_add_ofNat (by omega)
  have e : ∀ (x : Word) (j : Nat), j < 9 → 3 ≤ j →
      x + 24#64 + BitVec.ofNat 64 (8 * j - 24) = x + BitVec.ofNat 64 (8 * j) :=
    fun x j h1 h2 => by rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega
  have c0 := hc 0 (by omega)
  simp only [Nat.mul_zero, BitVec.add_zero] at c0
  have c3 := hc 3 (by omega)
  refine ⟨CloneFormsT.vecT_copy hV (InWin.sub hw (Nat.le_refl _) (by omega)) hal hn c0 (hc 1 (by omega))
    (hc 2 (by omega)), hF.move hn (InWin.sub hw (by omega) (by omega)) (by omega) c3 ?_ ?_ ?_ ?_ ?_ hk⟩
  · rw [show (8#64 : Word) = BitVec.ofNat 64 (8 * 4 - 24) from rfl, e d 4 (by omega) (by omega),
      e a 4 (by omega) (by omega)]; exact hc 4 (by omega)
  · rw [show (16#64 : Word) = BitVec.ofNat 64 (8 * 5 - 24) from rfl, e d 5 (by omega) (by omega),
      e a 5 (by omega) (by omega)]; exact hc 5 (by omega)
  · rw [show (24#64 : Word) = BitVec.ofNat 64 (8 * 6 - 24) from rfl, e d 6 (by omega) (by omega),
      e a 6 (by omega) (by omega)]; exact hc 6 (by omega)
  · rw [show (32#64 : Word) = BitVec.ofNat 64 (8 * 7 - 24) from rfl, e d 7 (by omega) (by omega),
      e a 7 (by omega) (by omega)]; exact hc 7 (by omega)
  · rw [show (40#64 : Word) = BitVec.ofNat 64 (8 * 8 - 24) from rfl, e d 8 (by omega) (by omega),
      e a 8 (by omega) (by omega)]; exact hc 8 (by omega)

/-- **Kept** by a memory agreeing on its 72 bytes and below `NEXT` off the block. -/
theorem TB.keep {B : Word} {M M' : MachineState} {a : Word} (h : TB env B M a)
    (hn : (env.next M).toNat ≤ (env.next M').toNat) (hw : InWin env a 72) (hal : a.toNat % 8 = 0)
    (hs : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 72 → M'.getMem b = M.getMem b)
    (hk : ∀ x : Word, x.toNat < (env.next M).toNat → (x.toNat < B.toNat ∨ B.toNat + 480 ≤ x.toNat) →
      M'.getMem x = M.getMem x) :
    TB env B M' a := by
  have hlt : a.toNat + 72 < 2 ^ 64 := by have := env.heapEnd.isLt; unfold InWin at hw; omega
  exact h.copy hn hw hal (fun w hw' => hs _ (by rw [toNat_add_ofNat (by omega)]; omega)
    (by rw [toNat_add_ofNat (by omega)]; omega)) hk

/-- **The first builder's `Flushes`** before the block exists: a `Flushes` of `Form`s whose footprint lies below
    `N`, at most `NEXT`. -/
def KI (env : Env) (N : Nat) (M : MachineState) (a : Word) : Prop :=
  FlushesFormT env M a ∧ (∀ x, FFoot M a x → x.toNat < N) ∧ N ≤ (env.next M).toNat

/-- **Kept** by a memory agreeing on its 48 bytes and below `N`, `NEXT` no lower. -/
theorem KI.keep {N : Nat} {M M' : MachineState} {a : Word} (h : KI env N M a)
    (hn : (env.next M).toNat ≤ (env.next M').toNat) (hw : InWin env a 48) (hal : a.toNat % 8 = 0)
    (hs : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 48 → M'.getMem b = M.getMem b)
    (hk : ∀ x : Word, x.toNat < N → M'.getMem x = M.getMem x) :
    KI env N M' a := by
  obtain ⟨hF, hb, hN⟩ := h
  have hlt : a.toNat + 48 < 2 ^ 64 := by have := env.heapEnd.isLt; unfold InWin at hw; omega
  obtain ⟨w0, w8, w16, w24, w32, w40⟩ := StateDerivedT.kept48 hlt hs
  obtain ⟨hF', hsub, -⟩ := FlushesMoveT.move hF hn hw hal w0 w8 w16 w24 w32 w40 fun x hx => hk x (hb x hx)
  exact ⟨hF', fun x hx => hb x (hsub x hx), by omega⟩

/-- **The block allocated at or above `N`**: the footprint avoids it. -/
theorem KI.fb {N : Nat} {M : MachineState} {a B : Word} (h : KI env N M a) (hB : N ≤ B.toNat) : FB env B M a :=
  ⟨h.1, fun x hx => .inl (by have := h.2.1 x hx; omega)⟩

/-- **A vector kept** by a memory agreeing on its header, `NEXT` no lower. -/
theorem vkeep {M M' : MachineState} {a : Word} {sz : Nat} (h : VecT env M a sz) (hw : InWin env a 24)
    (hal : a.toNat % 8 = 0) (hn : (env.next M).toNat ≤ (env.next M').toNat)
    (hs : ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + 24 → M'.getMem b = M.getMem b) :
    VecT env M' a sz := by
  have hlt : a.toNat + 24 < 2 ^ 64 := by have := env.heapEnd.isLt; unfold InWin at hw; omega
  exact CloneFormsT.vecT_copy h hw hal hn (hs a (Nat.le_refl _) (by omega))
    (hs _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega))
    (hs _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega))

end Rv64mc.Proof.Layout.TablesBaseT
