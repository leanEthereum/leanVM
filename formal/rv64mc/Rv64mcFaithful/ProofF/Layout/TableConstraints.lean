/-
  Rv64mcFaithful.ProofF.Layout.TableConstraints

  **`Table::constraints` meets `ConstraintsC`** (wave B1b), over any program holding its template, on the image's
  allocator, from `clmul`'s frozen `ClmulC` (track F, pending copy) and `panic_bounds_check`'s `AbortsH` (track T);
  and at the faithful image (`total_image`).

  The run: thirteen saves; for any opcode but `JUMP` the empty `Vec` `(0, 8, 0)`; for `JUMP` the two index checks
  (each panicking exactly where the columns stop at 13 or before), the loads of columns 5, 12 and 13 (column 13's low
  limb spilled to `sp + 8`), the inlined allocation of 32 bytes (`alloc_site`), two `E` products of three `clmul`s
  each with the reduction inlined, the four words into the block, and the header. The executor stops twice: after the
  loads (pc 61), where the loaded registers are renamed to the columns' words at entry (`total_upd`; `x9`, reloaded
  after the spill, through one `getMem_setMem_ne` step), and before the stores (pc 305), where the run is handed to
  `tail` with the four results named by the Model's limbs (`val24`, `val25`, `val13`, `val10`, each
  `eMul_eq_halves`, `field_norm`, `ac_rfl`); `tail` runs from there to the return over an abstract register file,
  so that its terms stay small.

  ## Main results

  * `jump_limbs`, `val24`, `val25`, `val13`, `val10`: the Model's constraints as the code's words
  * `tail`: from the stores (pc 305) to the return; `run`: the exact contract over a fixed ghost allocator
  * `total`, `total_image`
-/

import Rv64mcFaithful.ProofF.Runtime.Panics
import Rv64mcFaithful.ProofF.Field.Clmul
import Rv64mcFaithful.ProofF.Layout.TableConstraints.Defs
import Rv64mcFaithful.ProofF.Shared.Contracts.Field
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldBlocks
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mcFaithful.ProofF.Bus.Claim
import Rv64mcFaithful.ProofF.Shared.Lemmas.Store
import Rv64mc.GenF.Tmpl.Verifier.Layout.Table.Constraints
import Rv64mc.GenF.Link.Verifier.Layout
import Rv64mc.GenF.Needs
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitImage
import Rv64mcFaithful.ProofF.Alloc.Halt

namespace Rv64mc.ProofF.Layout.TableConstraints

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Field
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffW AffPost)
open Rv64mc.ProofF.Shared.Contracts (ClmulC)
open Rv64mc.GenF.Verifier.Layout.Table.Constraints (Link tmpl)

/-- The memory after the thirteen saves. -/
def mem0 (m : MachineState) (top ret : Word) (regs : Reg → Word) : MachineState :=
  m
    |>.setMem (top + 18446744073709551608#64) (ret)
    |>.setMem (top + 18446744073709551600#64) (regs .x8)
    |>.setMem (top + 18446744073709551592#64) (regs .x9)
    |>.setMem (top + 18446744073709551584#64) (regs .x18)
    |>.setMem (top + 18446744073709551576#64) (regs .x19)
    |>.setMem (top + 18446744073709551568#64) (regs .x20)
    |>.setMem (top + 18446744073709551560#64) (regs .x21)
    |>.setMem (top + 18446744073709551552#64) (regs .x22)
    |>.setMem (top + 18446744073709551544#64) (regs .x23)
    |>.setMem (top + 18446744073709551536#64) (regs .x24)
    |>.setMem (top + 18446744073709551528#64) (regs .x25)
    |>.setMem (top + 18446744073709551520#64) (regs .x26)
    |>.setMem (top + 18446744073709551512#64) (regs .x27)

/-- **The saves write the stack's last 104 bytes below `top`.** -/
theorem mem0_frame {env : EnvH} {m : MachineState} {top ret : Word} {regs : Reg → Word}
    (h : env.stackLimit.toNat + 104 ≤ top.toNat) :
    FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) m (mem0 m top ret regs) := by
  have e : ∀ k, 8 ≤ k → k ≤ 104 → ∀ c : Word, c.toNat + k = 2 ^ 64 →
      env.stackLimit.toNat ≤ (top + c).toNat ∧ (top + c).toNat < top.toNat := fun k h1 h2 c hc => by
    rw [toNat_neg hc (by omega)]; omega
  unfold mem0
  exact ((((((((((((((FrameW.refl _ m).setMem
      (e 8 (by omega) (by omega) _ rfl)).setMem
      (e 16 (by omega) (by omega) _ rfl)).setMem
      (e 24 (by omega) (by omega) _ rfl)).setMem
      (e 32 (by omega) (by omega) _ rfl)).setMem
      (e 40 (by omega) (by omega) _ rfl)).setMem
      (e 48 (by omega) (by omega) _ rfl)).setMem
      (e 56 (by omega) (by omega) _ rfl)).setMem
      (e 64 (by omega) (by omega) _ rfl)).setMem
      (e 72 (by omega) (by omega) _ rfl)).setMem
      (e 80 (by omega) (by omega) _ rfl)).setMem
      (e 88 (by omega) (by omega) _ rfl)).setMem
      (e 96 (by omega) (by omega) _ rfl)).setMem
      (e 104 (by omega) (by omega) _ rfl))

/-- **A `ReadAtH` range as numbers**: 8-aligned, on the caller's stack or inside the heap. -/
theorem readAt_rng {env : EnvH} {l : HoleList} {live : List Hole} {sp a : Word} {n : Nat}
    (h : ReadAtH live sp a n) (hc : Canon l live) (hb : l.bottom = env.alloc.bottom) (ht : l.top = env.alloc.top) :
    a.toNat % 8 = 0 ∧ ((sp.toNat ≤ a.toNat ∧ a.toNat + n ≤ 0xc0000000) ∨
      (env.alloc.bottom ≤ a.toNat ∧ a.toNat + n ≤ env.alloc.top)) := by
  obtain ⟨h8, h | ⟨b, hb', h1, h2⟩⟩ := h
  · exact ⟨h8, .inl h⟩
  · have := hc.block b hb'
    rw [hb, ht] at this
    simp only [Hole.stop] at this
    exact ⟨h8, .inr ⟨by omega, by omega⟩⟩

/-- A store elsewhere keeps a read. -/
theorem setMem_read {M : MachineState} {a b v w : Word} (h : b ≠ a) (h2 : M.getMem b = w) :
    (M.setMem a v).getMem b = w := by
  rw [MachineState.getMem_setMem_ne h, h2]

/-- **A `Vec` header's three stores** at `a`: the capacity `n`, the pointer `q`, the length `n`. -/
def fin3 (M : MachineState) (a n q : Word) : MachineState :=
  ((M.setMem a n).setMem (a + 8#64) q).setMem (a + 16#64) n

theorem fin3_keep {M : MachineState} {a n q y : Word} (ha : a.toNat + 24 ≤ 2 ^ 64)
    (hy : ¬ (a.toNat ≤ y.toNat ∧ y.toNat < a.toNat + 24)) : (fin3 M a n q).getMem y = M.getMem y := by
  have e : ∀ k : Nat, k < 24 → (a + BitVec.ofNat 64 k).toNat = a.toNat + k := fun k hk => toNat_add_lt (by omega)
  have ne : ∀ k : Nat, k < 24 → y ≠ a + BitVec.ofNat 64 k := fun k hk h => by
    have := congrArg BitVec.toNat h; rw [e k hk] at this; omega
  unfold fin3
  rw [MachineState.getMem_setMem_ne (ne 16 (by omega)), MachineState.getMem_setMem_ne (ne 8 (by omega)),
    MachineState.getMem_setMem_ne (by simpa using ne 0 (by omega))]

theorem fin3_frame {M : MachineState} {a n q : Word} (ha : a.toNat + 24 ≤ 2 ^ 64) :
    FrameW (fun y => a.toNat ≤ y.toNat ∧ y.toNat < a.toNat + 24) M (fin3 M a n q) := fun _ hy => fin3_keep ha hy

/-- **The header makes a `Vec<E>`**: `es` at `q` in `M` (apart from the header), its buffer `BufH`. -/
theorem evecAt_fin3 {M : MachineState} {a q : Word} {es : List (Word × Word)} {bs : List Hole}
    (ha : a.toNat + 24 ≤ 2 ^ 64) (hlen : es.length < 2 ^ 59) (hq : q.toNat + 16 * es.length < 2 ^ 64)
    (hb : BufH q (16 * es.length) bs)
    (he : ∀ k (h : k < es.length), EAtH (fin3 M a (BitVec.ofNat 64 es.length) q)
      (q + BitVec.ofNat 64 (16 * k)) es[k]) :
    EVecAtH (fin3 M a (BitVec.ofNat 64 es.length) q) a es bs := by
  have e : ∀ k : Nat, k < 24 → (a + BitVec.ofNat 64 k).toNat = a.toNat + k := fun k hk => toNat_add_lt (by omega)
  have ne : ∀ j k : Nat, j < 24 → k < 24 → j ≠ k → a + BitVec.ofNat 64 j ≠ a + BitVec.ofNat 64 k :=
    fun j k hj hk hjk h => by have := congrArg BitVec.toNat h; rw [e j hj, e k hk] at this; omega
  have n0 : ∀ k : Nat, 0 < k → k < 24 → a + BitVec.ofNat 64 k ≠ a := fun k h0 hk h => by
    have := congrArg BitVec.toNat h; rw [e k hk] at this; omega
  refine ⟨es.length, q, bs, List.replicate es.length [], ?_, ?_, ?_, le_rfl, by omega, by omega, hb, by simp,
    fun k h _ => ⟨he k (by simpa using h), by simp⟩, by simp⟩
  · show (fin3 M a _ q).getMem (a + BitVec.ofNat 64 0) = _
    rw [show a + BitVec.ofNat 64 0 = a by simp]; unfold fin3
    rw [MachineState.getMem_setMem_ne (n0 16 (by omega) (by omega)).symm,
      MachineState.getMem_setMem_ne (n0 8 (by omega) (by omega)).symm, MachineState.getMem_setMem_eq]
  · show (fin3 M a _ q).getMem (a + BitVec.ofNat 64 8) = q
    unfold fin3
    rw [MachineState.getMem_setMem_ne (ne 8 16 (by omega) (by omega) (by omega)), MachineState.getMem_setMem_eq]
  · show (fin3 M a _ q).getMem (a + BitVec.ofNat 64 16) = _
    unfold fin3; rw [MachineState.getMem_setMem_eq]

/-- **`JUMP`'s constraints as limbs**: the code's two `E`s from the columns' limbs. -/
theorem jump_limbs (cols : List E) (h : 13 < cols.length) :
    (Model.jumpConstraintsRust cols).map Model.limbs =
      [Model.eAdd (Model.limbs cols[13]) (Model.eMul (Model.limbs cols[5]) (Model.limbs cols[12])),
        Model.eMul (Model.limbs cols[5]) (Model.eAdd (Model.limbs cols[13]) Model.eOne)] := by
  simp only [Model.jumpConstraintsRust, Model.JumpCol.vCond, Model.JumpCol.w, Model.JumpCol.b, List.map_cons,
    List.map_nil, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show 5 < cols.length by omega),
    List.getElem?_eq_getElem (show 12 < cols.length by omega), List.getElem?_eq_getElem h, Option.getD_some,
    ← Model.eMul_eq, ← Model.eAdd_eq, Model.limbs_one]

/-- An `E` at `x + 16 k` as its two words. -/
theorem eAtH_pair {M : MachineState} {x : Word} {k : Nat} {e : Word × Word}
    (h : EAtH M (x + BitVec.ofNat 64 (16 * k)) e) :
    e = (M.getMem (x + BitVec.ofNat 64 (16 * k)), M.getMem (x + BitVec.ofNat 64 (16 * k + 8))) := by
  obtain ⟨h0, h1⟩ := h
  have e0 : x + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 GenF.Layouts.E.c0 = x + BitVec.ofNat 64 (16 * k) := by
    simp [GenF.Layouts.E.c0]
  have e1 : x + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 GenF.Layouts.E.c1 = x + BitVec.ofNat 64 (16 * k + 8) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [GenF.Layouts.E.c1, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [e0] at h0; rw [e1] at h1
  exact Prod.ext h0.symm h1.symm

/-- **The code's value of the first constraint's low limb, `flag + condition * inverse`** (`a`, `b`, `f`: the
limbs of columns 5, 12 and 13). -/
theorem val24 (a0 a1 b0 b1 f0 f1 : Word) :
    ((hi128 (Model.clmul (a1) (b1)) ^^^ hi128 (Model.clmul (a0) (b0))) >>> 61 ^^^ (hi128 (Model.clmul (a1) (b1)) ^^^
      hi128 (Model.clmul (a0) (b0))) >>> 60 ^^^ (hi128 (Model.clmul (a1) (b1)) ^^^ hi128 (Model.clmul (a0) (b0)))) <<<
      1 ^^^ (lo128 (Model.clmul (a1) (b1)) ^^^ lo128 (Model.clmul (a0) (b0))) ^^^ (((hi128 (Model.clmul (a1) (b1)) ^^^
      hi128 (Model.clmul (a0) (b0))) >>> 61 ^^^ (hi128 (Model.clmul (a1) (b1)) ^^^ hi128 (Model.clmul (a0) (b0))) >>>
      60 ^^^ (hi128 (Model.clmul (a1) (b1)) ^^^ hi128 (Model.clmul (a0) (b0)))) <<< 3 ^^^ ((hi128 (Model.clmul (a1)
      (b1)) ^^^ hi128 (Model.clmul (a0) (b0))) >>> 61 ^^^ (hi128 (Model.clmul (a1) (b1)) ^^^ hi128 (Model.clmul (a0)
      (b0))) >>> 60 ^^^ (hi128 (Model.clmul (a1) (b1)) ^^^ hi128 (Model.clmul (a0) (b0)))) <<< 4) ^^^ (f0 ^^^ ((hi128
      (Model.clmul (a1) (b1)) ^^^ hi128 (Model.clmul (a0) (b0))) >>> 61 ^^^ (hi128 (Model.clmul (a1) (b1)) ^^^ hi128
      (Model.clmul (a0) (b0))) >>> 60 ^^^ (hi128 (Model.clmul (a1) (b1)) ^^^ hi128 (Model.clmul (a0) (b0))))) =
      (Model.eAdd (f0, f1) (Model.eMul (a0, a1) (b0, b1))).1 := by
  rw [eMul_eq_halves]
  simp only [Model.eAdd]
  field_norm
  ac_rfl

/-- **The code's value of the first constraint's high limb** (`a`, `b`, `f`: the limbs of columns 5, 12 and 13). -/
theorem val25 (a0 a1 b0 b1 f0 f1 : Word) :
    (hi128 (Model.clmul (a1) (b1)) <<< 1 >>> 63 ^^^ (hi128 (Model.clmul (a1 ^^^ a0) (b0 ^^^ b1)) ^^^ hi128
      (Model.clmul (a0) (b0)) ^^^ (hi128 (Model.clmul (a1) (b1)) <<< 1 ||| lo128 (Model.clmul (a1) (b1)) >>> 63) ^^^
      hi128 (Model.clmul (a1) (b1))) >>> 61 ^^^ ((hi128 (Model.clmul (a1 ^^^ a0) (b0 ^^^ b1)) ^^^ hi128 (Model.clmul
      (a0) (b0)) ^^^ (hi128 (Model.clmul (a1) (b1)) <<< 1 ||| lo128 (Model.clmul (a1) (b1)) >>> 63) ^^^ hi128
      (Model.clmul (a1) (b1))) >>> 60 ^^^ (hi128 (Model.clmul (a1 ^^^ a0) (b0 ^^^ b1)) ^^^ hi128 (Model.clmul (a0)
      (b0)) ^^^ (hi128 (Model.clmul (a1) (b1)) <<< 1 ||| lo128 (Model.clmul (a1) (b1)) >>> 63) ^^^ hi128 (Model.clmul
      (a1) (b1))))) <<< 1 ^^^ (lo128 (Model.clmul (a1 ^^^ a0) (b0 ^^^ b1)) ^^^ lo128 (Model.clmul (a1) (b1)) <<< 1 ^^^
      (lo128 (Model.clmul (a1) (b1)) ^^^ lo128 (Model.clmul (a0) (b0)))) ^^^ ((hi128 (Model.clmul (a1) (b1)) <<< 1 >>>
      63 ^^^ (hi128 (Model.clmul (a1 ^^^ a0) (b0 ^^^ b1)) ^^^ hi128 (Model.clmul (a0) (b0)) ^^^ (hi128 (Model.clmul
      (a1) (b1)) <<< 1 ||| lo128 (Model.clmul (a1) (b1)) >>> 63) ^^^ hi128 (Model.clmul (a1) (b1))) >>> 61 ^^^ ((hi128
      (Model.clmul (a1 ^^^ a0) (b0 ^^^ b1)) ^^^ hi128 (Model.clmul (a0) (b0)) ^^^ (hi128 (Model.clmul (a1) (b1)) <<< 1
      ||| lo128 (Model.clmul (a1) (b1)) >>> 63) ^^^ hi128 (Model.clmul (a1) (b1))) >>> 60 ^^^ (hi128 (Model.clmul (a1
      ^^^ a0) (b0 ^^^ b1)) ^^^ hi128 (Model.clmul (a0) (b0)) ^^^ (hi128 (Model.clmul (a1) (b1)) <<< 1 ||| lo128
      (Model.clmul (a1) (b1)) >>> 63) ^^^ hi128 (Model.clmul (a1) (b1))))) <<< 3 ^^^ (hi128 (Model.clmul (a1) (b1))
      <<< 1 >>> 63 ^^^ (hi128 (Model.clmul (a1 ^^^ a0) (b0 ^^^ b1)) ^^^ hi128 (Model.clmul (a0) (b0)) ^^^ (hi128
      (Model.clmul (a1) (b1)) <<< 1 ||| lo128 (Model.clmul (a1) (b1)) >>> 63) ^^^ hi128 (Model.clmul (a1) (b1))) >>>
      61 ^^^ ((hi128 (Model.clmul (a1 ^^^ a0) (b0 ^^^ b1)) ^^^ hi128 (Model.clmul (a0) (b0)) ^^^ (hi128 (Model.clmul
      (a1) (b1)) <<< 1 ||| lo128 (Model.clmul (a1) (b1)) >>> 63) ^^^ hi128 (Model.clmul (a1) (b1))) >>> 60 ^^^ (hi128
      (Model.clmul (a1 ^^^ a0) (b0 ^^^ b1)) ^^^ hi128 (Model.clmul (a0) (b0)) ^^^ (hi128 (Model.clmul (a1) (b1)) <<< 1
      ||| lo128 (Model.clmul (a1) (b1)) >>> 63) ^^^ hi128 (Model.clmul (a1) (b1))))) <<< 4) ^^^ (f1 ^^^ (hi128
      (Model.clmul (a1) (b1)) <<< 1 >>> 63 ^^^ (hi128 (Model.clmul (a1 ^^^ a0) (b0 ^^^ b1)) ^^^ hi128 (Model.clmul
      (a0) (b0)) ^^^ (hi128 (Model.clmul (a1) (b1)) <<< 1 ||| lo128 (Model.clmul (a1) (b1)) >>> 63) ^^^ hi128
      (Model.clmul (a1) (b1))) >>> 61 ^^^ ((hi128 (Model.clmul (a1 ^^^ a0) (b0 ^^^ b1)) ^^^ hi128 (Model.clmul (a0)
      (b0)) ^^^ (hi128 (Model.clmul (a1) (b1)) <<< 1 ||| lo128 (Model.clmul (a1) (b1)) >>> 63) ^^^ hi128 (Model.clmul
      (a1) (b1))) >>> 60 ^^^ (hi128 (Model.clmul (a1 ^^^ a0) (b0 ^^^ b1)) ^^^ hi128 (Model.clmul (a0) (b0)) ^^^ (hi128
      (Model.clmul (a1) (b1)) <<< 1 ||| lo128 (Model.clmul (a1) (b1)) >>> 63) ^^^ hi128 (Model.clmul (a1) (b1)))))) =
      (Model.eAdd (f0, f1) (Model.eMul (a0, a1) (b0, b1))).2 := by
  rw [eMul_eq_halves]
  simp only [Model.eAdd]
  field_norm
  ac_rfl

/-- **The code's value of the second constraint's low limb, `condition * (flag + 1)`** (`a`, `b`, `f`: the
limbs of columns 5, 12 and 13). -/
theorem val13 (a0 a1 f0 f1 : Word) :
    ((hi128 (Model.clmul (a1) (f1)) ^^^ hi128 (Model.clmul (a0) (f0 ^^^ 1#64))) >>> 61 ^^^ (hi128 (Model.clmul (a1)
      (f1)) ^^^ hi128 (Model.clmul (a0) (f0 ^^^ 1#64))) >>> 60 ^^^ (hi128 (Model.clmul (a1) (f1)) ^^^ hi128
      (Model.clmul (a0) (f0 ^^^ 1#64)))) <<< 1 ^^^ (lo128 (Model.clmul (a1) (f1)) ^^^ lo128 (Model.clmul (a0) (f0 ^^^
      1#64))) ^^^ (((hi128 (Model.clmul (a1) (f1)) ^^^ hi128 (Model.clmul (a0) (f0 ^^^ 1#64))) >>> 61 ^^^ (hi128
      (Model.clmul (a1) (f1)) ^^^ hi128 (Model.clmul (a0) (f0 ^^^ 1#64))) >>> 60 ^^^ (hi128 (Model.clmul (a1) (f1))
      ^^^ hi128 (Model.clmul (a0) (f0 ^^^ 1#64)))) <<< 3 ^^^ ((hi128 (Model.clmul (a1) (f1)) ^^^ hi128 (Model.clmul
      (a0) (f0 ^^^ 1#64))) >>> 61 ^^^ (hi128 (Model.clmul (a1) (f1)) ^^^ hi128 (Model.clmul (a0) (f0 ^^^ 1#64))) >>>
      60 ^^^ (hi128 (Model.clmul (a1) (f1)) ^^^ hi128 (Model.clmul (a0) (f0 ^^^ 1#64)))) <<< 4) ^^^ ((hi128
      (Model.clmul (a1) (f1)) ^^^ hi128 (Model.clmul (a0) (f0 ^^^ 1#64))) >>> 61 ^^^ (hi128 (Model.clmul (a1) (f1))
      ^^^ hi128 (Model.clmul (a0) (f0 ^^^ 1#64))) >>> 60 ^^^ (hi128 (Model.clmul (a1) (f1)) ^^^ hi128 (Model.clmul
      (a0) (f0 ^^^ 1#64)))) = (Model.eMul (a0, a1) (Model.eAdd (f0, f1) Model.eOne)).1 := by
  rw [eMul_eq_halves]
  simp only [Model.eAdd, Model.eOne, BitVec.xor_zero]
  field_norm
  ac_rfl

/-- **The code's value of the second constraint's high limb** (`a`, `b`, `f`: the limbs of columns 5, 12 and 13). -/
theorem val10 (a0 a1 f0 f1 : Word) :
    (hi128 (Model.clmul (a1) (f1)) <<< 1 >>> 63 ^^^ (hi128 (Model.clmul (a1 ^^^ a0) (f1 ^^^ (f0 ^^^ 1#64))) ^^^ (hi128
      (Model.clmul (a1) (f1)) <<< 1 ||| lo128 (Model.clmul (a1) (f1)) >>> 63) ^^^ (hi128 (Model.clmul (a1) (f1)) ^^^
      hi128 (Model.clmul (a0) (f0 ^^^ 1#64)))) >>> 61 ^^^ ((hi128 (Model.clmul (a1 ^^^ a0) (f1 ^^^ (f0 ^^^ 1#64))) ^^^
      (hi128 (Model.clmul (a1) (f1)) <<< 1 ||| lo128 (Model.clmul (a1) (f1)) >>> 63) ^^^ (hi128 (Model.clmul (a1)
      (f1)) ^^^ hi128 (Model.clmul (a0) (f0 ^^^ 1#64)))) >>> 60 ^^^ (hi128 (Model.clmul (a1 ^^^ a0) (f1 ^^^ (f0 ^^^
      1#64))) ^^^ (hi128 (Model.clmul (a1) (f1)) <<< 1 ||| lo128 (Model.clmul (a1) (f1)) >>> 63) ^^^ (hi128
      (Model.clmul (a1) (f1)) ^^^ hi128 (Model.clmul (a0) (f0 ^^^ 1#64)))))) <<< 1 ^^^ (lo128 (Model.clmul (a1 ^^^ a0)
      (f1 ^^^ (f0 ^^^ 1#64))) ^^^ (lo128 (Model.clmul (a1) (f1)) <<< 1 ^^^ lo128 (Model.clmul (a0) (f0 ^^^ 1#64))) ^^^
      lo128 (Model.clmul (a1) (f1))) ^^^ ((hi128 (Model.clmul (a1) (f1)) <<< 1 >>> 63 ^^^ (hi128 (Model.clmul (a1 ^^^
      a0) (f1 ^^^ (f0 ^^^ 1#64))) ^^^ (hi128 (Model.clmul (a1) (f1)) <<< 1 ||| lo128 (Model.clmul (a1) (f1)) >>> 63)
      ^^^ (hi128 (Model.clmul (a1) (f1)) ^^^ hi128 (Model.clmul (a0) (f0 ^^^ 1#64)))) >>> 61 ^^^ ((hi128 (Model.clmul
      (a1 ^^^ a0) (f1 ^^^ (f0 ^^^ 1#64))) ^^^ (hi128 (Model.clmul (a1) (f1)) <<< 1 ||| lo128 (Model.clmul (a1) (f1))
      >>> 63) ^^^ (hi128 (Model.clmul (a1) (f1)) ^^^ hi128 (Model.clmul (a0) (f0 ^^^ 1#64)))) >>> 60 ^^^ (hi128
      (Model.clmul (a1 ^^^ a0) (f1 ^^^ (f0 ^^^ 1#64))) ^^^ (hi128 (Model.clmul (a1) (f1)) <<< 1 ||| lo128 (Model.clmul
      (a1) (f1)) >>> 63) ^^^ (hi128 (Model.clmul (a1) (f1)) ^^^ hi128 (Model.clmul (a0) (f0 ^^^ 1#64)))))) <<< 3 ^^^
      (hi128 (Model.clmul (a1) (f1)) <<< 1 >>> 63 ^^^ (hi128 (Model.clmul (a1 ^^^ a0) (f1 ^^^ (f0 ^^^ 1#64))) ^^^
      (hi128 (Model.clmul (a1) (f1)) <<< 1 ||| lo128 (Model.clmul (a1) (f1)) >>> 63) ^^^ (hi128 (Model.clmul (a1)
      (f1)) ^^^ hi128 (Model.clmul (a0) (f0 ^^^ 1#64)))) >>> 61 ^^^ ((hi128 (Model.clmul (a1 ^^^ a0) (f1 ^^^ (f0 ^^^
      1#64))) ^^^ (hi128 (Model.clmul (a1) (f1)) <<< 1 ||| lo128 (Model.clmul (a1) (f1)) >>> 63) ^^^ (hi128
      (Model.clmul (a1) (f1)) ^^^ hi128 (Model.clmul (a0) (f0 ^^^ 1#64)))) >>> 60 ^^^ (hi128 (Model.clmul (a1 ^^^ a0)
      (f1 ^^^ (f0 ^^^ 1#64))) ^^^ (hi128 (Model.clmul (a1) (f1)) <<< 1 ||| lo128 (Model.clmul (a1) (f1)) >>> 63) ^^^
      (hi128 (Model.clmul (a1) (f1)) ^^^ hi128 (Model.clmul (a0) (f0 ^^^ 1#64)))))) <<< 4) ^^^ (hi128 (Model.clmul
      (a1) (f1)) <<< 1 >>> 63 ^^^ (hi128 (Model.clmul (a1 ^^^ a0) (f1 ^^^ (f0 ^^^ 1#64))) ^^^ (hi128 (Model.clmul (a1)
      (f1)) <<< 1 ||| lo128 (Model.clmul (a1) (f1)) >>> 63) ^^^ (hi128 (Model.clmul (a1) (f1)) ^^^ hi128 (Model.clmul
      (a0) (f0 ^^^ 1#64)))) >>> 61 ^^^ ((hi128 (Model.clmul (a1 ^^^ a0) (f1 ^^^ (f0 ^^^ 1#64))) ^^^ (hi128
      (Model.clmul (a1) (f1)) <<< 1 ||| lo128 (Model.clmul (a1) (f1)) >>> 63) ^^^ (hi128 (Model.clmul (a1) (f1)) ^^^
      hi128 (Model.clmul (a0) (f0 ^^^ 1#64)))) >>> 60 ^^^ (hi128 (Model.clmul (a1 ^^^ a0) (f1 ^^^ (f0 ^^^ 1#64))) ^^^
      (hi128 (Model.clmul (a1) (f1)) <<< 1 ||| lo128 (Model.clmul (a1) (f1)) >>> 63) ^^^ (hi128 (Model.clmul (a1)
      (f1)) ^^^ hi128 (Model.clmul (a0) (f0 ^^^ 1#64)))))) =
      (Model.eMul (a0, a1) (Model.eAdd (f0, f1) Model.eOne)).2 := by
  rw [eMul_eq_halves]
  simp only [Model.eAdd, Model.eOne, BitVec.xor_zero]
  field_norm
  ac_rfl

/-- **The four stores of the two constraints** into the block at `q`. -/
def blk4 (M : MachineState) (q w0 w1 w2 w3 : Word) : MachineState :=
  (((M.setMem q w0).setMem (q + 8#64) w1).setMem (q + 16#64) w2).setMem (q + 24#64) w3

theorem blk4_keep {M : MachineState} {q w0 w1 w2 w3 y : Word} (hq : q.toNat + 32 ≤ 2 ^ 64)
    (hy : ¬ (q.toNat ≤ y.toNat ∧ y.toNat < q.toNat + 32)) : (blk4 M q w0 w1 w2 w3).getMem y = M.getMem y := by
  have e : ∀ k : Nat, k < 32 → (q + BitVec.ofNat 64 k).toNat = q.toNat + k := fun k hk => toNat_add_lt (by omega)
  have ne : ∀ k : Nat, k < 32 → y ≠ q + BitVec.ofNat 64 k := fun k hk h => by
    have := congrArg BitVec.toNat h; rw [e k hk] at this; omega
  unfold blk4
  rw [MachineState.getMem_setMem_ne (ne 24 (by omega)), MachineState.getMem_setMem_ne (ne 16 (by omega)),
    MachineState.getMem_setMem_ne (ne 8 (by omega)), MachineState.getMem_setMem_ne (by simpa using ne 0 (by omega))]

theorem blk4_frame {M : MachineState} {q w0 w1 w2 w3 : Word} (hq : q.toNat + 32 ≤ 2 ^ 64) :
    FrameW (fun y => q.toNat ≤ y.toNat ∧ y.toNat < q.toNat + 32) M (blk4 M q w0 w1 w2 w3) :=
  fun _ hy => blk4_keep hq hy

/-- The four words read back. -/
theorem blk4_read {M : MachineState} {q w0 w1 w2 w3 : Word} (hq : q.toNat + 32 ≤ 2 ^ 64) :
    (blk4 M q w0 w1 w2 w3).getMem q = w0 ∧ (blk4 M q w0 w1 w2 w3).getMem (q + 8#64) = w1 ∧
      (blk4 M q w0 w1 w2 w3).getMem (q + 16#64) = w2 ∧ (blk4 M q w0 w1 w2 w3).getMem (q + 24#64) = w3 := by
  have e : ∀ k : Nat, k < 32 → (q + BitVec.ofNat 64 k).toNat = q.toNat + k := fun k hk => toNat_add_lt (by omega)
  have ne : ∀ j k : Nat, j < 32 → k < 32 → j ≠ k → q + BitVec.ofNat 64 j ≠ q + BitVec.ofNat 64 k :=
    fun j k hj hk hjk h => by have := congrArg BitVec.toNat h; rw [e j hj, e k hk] at this; omega
  have n0 : ∀ k : Nat, 0 < k → k < 32 → q + BitVec.ofNat 64 k ≠ q := fun k h0 hk h => by
    have := congrArg BitVec.toNat h; rw [e k hk] at this; omega
  unfold blk4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [MachineState.getMem_setMem_ne (n0 24 (by omega) (by omega)).symm,
      MachineState.getMem_setMem_ne (n0 16 (by omega) (by omega)).symm,
      MachineState.getMem_setMem_ne (n0 8 (by omega) (by omega)).symm, MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (ne 8 24 (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (ne 8 16 (by omega) (by omega) (by omega)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (ne 16 24 (by omega) (by omega) (by omega)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_eq]

/-- `allocate_first_fit`'s arguments at the call. -/
def affR (L : Link) (top : Word) : Reg → Word
  | .x10 => top + 18446744073709551488#64
  | .x11 => L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64
  | .x12 => 8#64
  | .x13 => 32#64
  | _ => 0

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat}

set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option maxHeartbeats 250000 in -- one executor stretch from the stores to the return, its post
set_option rv_sym.heap true in
/-- **From the stores to the return** (pc 305): the two constraints' four words into the block, the header, the
saves restored, and `ConstraintsPost` on return, from the registers named by the Model's limbs (`hR`). -/
theorem tail {env : EnvH} {p : Lprog (Op Reg) Reg} {i : ℕ} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {g : LHeap} {live : List Hole} {τ : ℕ} {t : Model.TableRust} {cols : List E}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ (r' : Reg → Word) (m' : MachineState),
      HoldsTH.post env
          (fun regs m r' m' =>
            HeapPost env.alloc live [] τ (constraintsP t regs m) (ConstraintsPost t cols live [] τ regs m r' m') m')
          (HeapW env live [] ConstraintsOut) ret top regs m r' m' →
        rvIsa.Total p stmtCtx (WinOk p) Q { «stack» := rest, regs := r', m := m' })
    (hpre_2 : regs .x2 = top) (hlim : env.stackLimit.toNat + 144 ≤ top.toNat)
    (hpre_6 : (regs .x2).toNat ≤ (regs .x10).toNat) (hpre_7 : (regs .x10).toNat + 24 ≤ 3221225472)
    (hpre_8 : (regs .x10).toNat % 8 = 0) (hx2 : top.toNat ≤ (regs .x10).toNat) (hpre_27 : top.toNat % 16 = 0)
    {q : ℕ} {g' : LHeap}
    (hg : galloc g 32 8 = some (q, g')) (hpr : PostRel live [] τ 32 (⟨q, 32⟩ :: live))
    (hfresh : (⟨q, 32⟩ : Hole) ∉ live) {Qw : Word} (hQ : Qw.toNat = q) (hqb : env.alloc.bottom ≤ q)
    (hqt : q + 32 ≤ env.alloc.top) (hq8 : q % 8 = 0) (hop4 : t.opcode = 4) (hlen : 13 < cols.length)
    (h5 : Model.limbs cols[5] = (m.getMem (regs .x12 + BitVec.ofNat 64 (16 * 5)),
      m.getMem (regs .x12 + BitVec.ofNat 64 (16 * 5 + 8))))
    (h12 : Model.limbs cols[12] = (m.getMem (regs .x12 + BitVec.ofNat 64 (16 * 12)),
      m.getMem (regs .x12 + BitVec.ofNat 64 (16 * 12 + 8))))
    (h13 : Model.limbs cols[13] = (m.getMem (regs .x12 + BitVec.ofNat 64 (16 * 13)),
      m.getMem (regs .x12 + BitVec.ofNat 64 (16 * 13 + 8))))
    (R : Reg → Word) (M : MachineState)
    (hR : R .x2 = top + 18446744073709551472#64 ∧ R .x8 = regs .x10 ∧
      R .x24 = (Model.eAdd (m.getMem (regs .x12 + 208#64), m.getMem (regs .x12 + 216#64))
        (Model.eMul (m.getMem (regs .x12 + 80#64), m.getMem (regs .x12 + 88#64))
          (m.getMem (regs .x12 + 192#64), m.getMem (regs .x12 + 200#64)))).1 ∧
      R .x25 = (Model.eAdd (m.getMem (regs .x12 + 208#64), m.getMem (regs .x12 + 216#64))
        (Model.eMul (m.getMem (regs .x12 + 80#64), m.getMem (regs .x12 + 88#64))
          (m.getMem (regs .x12 + 192#64), m.getMem (regs .x12 + 200#64)))).2 ∧
      R .x13 = (Model.eMul (m.getMem (regs .x12 + 80#64), m.getMem (regs .x12 + 88#64))
        (Model.eAdd (m.getMem (regs .x12 + 208#64), m.getMem (regs .x12 + 216#64)) Model.eOne)).1 ∧
      R .x10 = (Model.eMul (m.getMem (regs .x12 + 80#64), m.getMem (regs .x12 + 88#64))
        (Model.eAdd (m.getMem (regs .x12 + 208#64), m.getMem (regs .x12 + 216#64)) Model.eOne)).2 ∧
      R .x27 = Qw)
    (hA : AllocAt env.alloc M g' (⟨q, 32⟩ :: live))
    (hFr : ∀ y, ¬ HeapW env live [] ConstraintsOut regs m y → M.getMem y = m.getMem y)
    (hup : ∀ y : Word, top.toNat - 104 ≤ y.toNat → y.toNat < top.toNat →
      M.getMem y = (mem0 m top ret regs).getMem y)
    (hSt : env.Static M) (hW : WindowsH env top M) (hcd : M.code = m.code) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 305, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hW.winFacts
  have hqb' := hqb
  rv_introT hR
  rv_symTH hp with [hL]
  -- `ra` restored
  · rv_mem
    refine (blk4_keep (M := M) (by omega) ?_).trans ?_
    · rw [hQ, toNat_neg (k := 8) rfl (by omega)]; omega
    · rw [hup _ (by rw [toNat_neg (k := 8) rfl (by omega)]; omega) (by rw [toNat_neg (k := 8) rfl (by omega)]; omega)]
      simp [mem0]
  -- the callee-saved registers restored
  · unfold AbiRegs
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rv_mem; with_reducible rfl
    all_goals
      rv_mem
      refine (blk4_keep (M := M) (by omega) ?_).trans ?_
      · rw [hQ, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      · rw [hup _ (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
          (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)]
        simp [mem0]
  -- the frame
  · intro a ha
    have hns : ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) := fun h =>
      ha (HeapW.stack h.1 (by rw [hpre_2]; exact h.2))
    have hnst : ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) := fun h =>
      ha (HeapW.static h.1 h.2)
    have hnfree : ¬ (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top ∧ ∀ b ∈ live, ¬ b.Mem a.toNat) :=
      fun h => ha (HeapW.free h.1 h.2.1 h.2.2)
    refine (fin3_keep (by omega) fun h => ha (HeapW.out h)).trans ?_
    refine (blk4_keep (by omega) fun h => ?_).trans ?_
    · rw [hQ] at h
      refine hnfree ⟨by omega, by omega, fun b hb hm => ?_⟩
      have := disj_head hA.1.2.2.1 hb
      simp only [Disj, Hole.stop, Hole.Mem] at this hm; omega
    exact hFr a ha
  -- the heap post
  · have a32' : alignSize 32 = 32 := by decide
    simp only [Nat.reduceMul, Nat.reduceAdd] at h5 h12 h13
    have hAb : AllocAt env.alloc (blk4 M Qw
        (Model.eAdd (m.getMem (regs .x12 + 208#64), m.getMem (regs .x12 + 216#64))
          (Model.eMul (m.getMem (regs .x12 + 80#64), m.getMem (regs .x12 + 88#64))
            (m.getMem (regs .x12 + 192#64), m.getMem (regs .x12 + 200#64)))).1
        (Model.eAdd (m.getMem (regs .x12 + 208#64), m.getMem (regs .x12 + 216#64))
          (Model.eMul (m.getMem (regs .x12 + 80#64), m.getMem (regs .x12 + 88#64))
            (m.getMem (regs .x12 + 192#64), m.getMem (regs .x12 + 200#64)))).2
        (Model.eMul (m.getMem (regs .x12 + 80#64), m.getMem (regs .x12 + 88#64))
          (Model.eAdd (m.getMem (regs .x12 + 208#64), m.getMem (regs .x12 + 216#64)) Model.eOne)).1
        (Model.eMul (m.getMem (regs .x12 + 80#64), m.getMem (regs .x12 + 88#64))
          (Model.eAdd (m.getMem (regs .x12 + 208#64), m.getMem (regs .x12 + 216#64)) Model.eOne)).2)
        g' (⟨q, 32⟩ :: live) :=
      allocAt_keep' hA (blk4_frame (by omega)) fun a ha => by
        rw [hQ] at ha
        refine ⟨by omega, fun g0 hg0 hm => ?_⟩
        exact (hole_free hA.1 hg0 hm).2.2 _ (List.mem_cons_self ..) ⟨ha.1, ha.2⟩
    refine ⟨g', ⟨q, 32⟩ :: live, allocAt_keep hAb (fin3_frame (by omega)) fun a ha => ⟨by omega, by omega⟩,
      by simpa [constraintsP, hop4, a32'] using hpr, fun h => by omega, [⟨q, 32⟩], rfl, by simpa using hfresh, ?_⟩
    simp only [Model.TableRust.constraints, hop4, ite_true]
    rw [jump_limbs cols hlen, h5, h12, h13]
    refine evecAt_fin3 (es := [_, _]) (by omega) (by simp) (by rw [hQ]; simp; omega)
      (.inr ⟨by simp, _, rfl, hQ.symm, by simp [a32']⟩) fun k hk => ?_
    simp only [List.length_cons, List.length_nil] at hk
    have hQk : ∀ j, j < 32 → (Qw + BitVec.ofNat 64 j).toNat = q + j :=
      fun j hj => by rw [toNat_add_lt (by rw [hQ]; omega), hQ]
    obtain ⟨r0, r1, r2, r3⟩ := blk4_read (M := M) (q := Qw)
      (w0 := (Model.eAdd (m.getMem (regs .x12 + 208#64), m.getMem (regs .x12 + 216#64))
          (Model.eMul (m.getMem (regs .x12 + 80#64), m.getMem (regs .x12 + 88#64))
            (m.getMem (regs .x12 + 192#64), m.getMem (regs .x12 + 200#64)))).1)
      (w1 := (Model.eAdd (m.getMem (regs .x12 + 208#64), m.getMem (regs .x12 + 216#64))
          (Model.eMul (m.getMem (regs .x12 + 80#64), m.getMem (regs .x12 + 88#64))
            (m.getMem (regs .x12 + 192#64), m.getMem (regs .x12 + 200#64)))).2)
      (w2 := (Model.eMul (m.getMem (regs .x12 + 80#64), m.getMem (regs .x12 + 88#64))
          (Model.eAdd (m.getMem (regs .x12 + 208#64), m.getMem (regs .x12 + 216#64)) Model.eOne)).1)
      (w3 := (Model.eMul (m.getMem (regs .x12 + 80#64), m.getMem (regs .x12 + 88#64))
          (Model.eAdd (m.getMem (regs .x12 + 208#64), m.getMem (regs .x12 + 216#64)) Model.eOne)).2)
      (by rw [hQ]; omega)
    have hfk : ∀ (M0 : MachineState) (n w y : Word), q ≤ y.toNat → y.toNat < q + 32 →
        (fin3 M0 (regs .x10) n w).getMem y = M0.getMem y := fun M0 n w y h1 h2 =>
      fin3_keep (by omega) (by omega)
    match k, hk with
    | 0, _ =>
      refine ⟨?_, ?_⟩
      · rw [show Qw + BitVec.ofNat 64 (16 * 0) +
          BitVec.ofNat 64 GenF.Layouts.E.c0 = Qw by simp [GenF.Layouts.E.c0],
          hfk _ _ _ _ (by rw [hQ]) (by rw [hQ]; omega)]; exact r0
      · rw [show Qw + BitVec.ofNat 64 (16 * 0) +
          BitVec.ofNat 64 GenF.Layouts.E.c1 = Qw + 8#64 by
            simp [GenF.Layouts.E.c1],
          hfk _ _ _ _ (by rw [hQk 8 (by omega)]; omega) (by rw [hQk 8 (by omega)]; omega)]; exact r1
    | 1, _ =>
      refine ⟨?_, ?_⟩
      · rw [show Qw + BitVec.ofNat 64 (16 * 1) +
          BitVec.ofNat 64 GenF.Layouts.E.c0 = Qw + 16#64 by
            simp [GenF.Layouts.E.c0],
          hfk _ _ _ _ (by rw [hQk 16 (by omega)]; omega) (by rw [hQk 16 (by omega)]; omega)]; exact r2
      · rw [show Qw + BitVec.ofNat 64 (16 * 1) +
          BitVec.ofNat 64 GenF.Layouts.E.c1 = Qw + 24#64 by
            rw [BitVec.add_assoc]; congr 1,
          hfk _ _ _ _ (by rw [hQk 24 (by omega)]; omega) (by rw [hQk 24 (by omega)]; omega)]; exact r3

set_option maxHeartbeats 870000 in -- two executor stretches to the stores: 150 instructions, 7 calls
set_option rv_sym.heap true in
/-- **The run over a fixed ghost allocator `g`**: `ConstraintsC`'s contract with `AllocAt g live` in place of
`HeapPre`. -/
theorem run (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    {needC needB : Nat} (hn : 144 + needC ≤ need) (hnB : 144 + needB ≤ need) (hae : env.alloc = AllocEnv.image)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hC : ClmulC env p L.clmul.idx needC)
    (hB : AbortsH env p L.panicBoundsCheck.idx needB) (hH : HaltH env p L.halt.idx) (g : LHeap)
    (live : List Hole) (τ : Nat) (t : Model.TableRust) (cols : List E) :
    HoldsTH env p i need
      (fun regs m => ConstraintsPre t cols live [] τ regs m ∧ AllocAt env.alloc m g live ∧ g.list.hi ≤ τ)
      (fun regs m r' m' => HeapPost env.alloc live [] τ (constraintsP t regs m)
        (ConstraintsPost t cols live [] τ regs m r' m') m')
      (HeapW env live [] ConstraintsOut)
      (fun regs m r' _ => r' .x10 = 2 ∧ (¬ Room env.alloc τ (constraintsP t regs m) ∨
        ConstraintsFail t cols live [] τ regs m)) := by
  have hO := offs_of_image hae
  have hF' := hF g.list.holes
  have hC' := keepAbove hC
  have hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans hD
  obtain ⟨i1, -, i3, i4, -, i6, -, -, -, -, i11, i12⟩ := imgFacts hae
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have eA8 : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = env.alloc.heap + 8 := by rw [hA8, i1]; rfl
  rv_autoTH hp stop [61] with [hL] using [hF', hC', hB, hH]
  all_goals obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hpre_28.winFacts
  all_goals
    have hgk : AllocAt env.alloc m g live := ⟨⟨hpre_16, hpre_17, hpre_18, hpre_19⟩, hpre_20, hpre_21,
      hpre_22, hpre_23, hpre_24, hpre_25⟩
  all_goals
    have hM0 : AllocAt env.alloc (mem0 m top ret regs) g live :=
      allocAt_keep hgk (mem0_frame (env := env) (by omega)) fun a ha => ⟨by omega, by omega⟩
  all_goals
    have hRo := readAt_rng (sp := regs .x2) (n := 8) ⟨hpre_9, hpre_10⟩ hpre_18 hpre_16 hpre_17
  all_goals
    have hRc : cols = [] ∨ (regs .x12).toNat % 8 = 0 ∧ (((regs .x2).toNat ≤ (regs .x12).toNat ∧
        (regs .x12).toNat + 16 * cols.length ≤ 0xc0000000) ∨ (env.alloc.bottom ≤ (regs .x12).toNat ∧
        (regs .x12).toNat + 16 * cols.length ≤ env.alloc.top)) :=
      hpre_14.imp_right fun h => readAt_rng h hpre_18 hpre_16 hpre_17
  all_goals clear hpre_9 hpre_10 hpre_14 hpre_20 hpre_21 hpre_22 hpre_23 hpre_24 hpre_25
  all_goals simp only [GenF.Layouts.Table.opcode] at hRo hpre_12
  all_goals rw [hpre_2] at hRo hRc
  all_goals have hx2 : top.toNat ≤ (regs .x10).toNat := by rw [← hpre_2]; exact hpre_6
  all_goals
    have hop : (mem0 m top ret regs).getMem (regs .x11 + 72#64) = BitVec.ofNat 64 t.opcode := by
      rw [mem0_frame (env := env) (by omega) _ (by omega)]; exact hpre_12
  -- the opcode's load
  · rw [inWindow_iff]; omega
  -- not `JUMP`: the empty `Vec`
  · intro a ha
    change (fin3 (mem0 m top ret regs) (regs .x10) 0#64 8#64).getMem a = _
    rw [fin3_keep (by omega) fun h => ha (HeapW.out h)]
    exact mem0_frame (env := env) (by omega) a fun h => ha (HeapW.stack h.1 (by rw [hpre_2]; exact h.2))
  · change ¬ (mem0 m top ret regs).getMem (regs .x11 + 72#64) = 4#64 at hc
    rw [hop] at hc
    have hne : t.opcode ≠ 4 := fun h => hc (by rw [h])
    change ∃ h' live', AllocAt env.alloc (fin3 (mem0 m top ret regs) (regs .x10) 0#64 8#64) h' live' ∧ _
    refine ⟨g, live, allocAt_keep hM0 (fin3_frame (by omega)) fun a ha => ⟨by omega, by omega⟩,
      ⟨fun b hb _ => hb, fun b hb hn => absurd hb hn⟩, fun h => hne h.1, [], rfl, by simp, ?_⟩
    simp only [Model.TableRust.constraints, hne, ite_false, List.map_nil]
    exact evecAt_fin3 (es := []) (by omega) (by simp) (by simp) (BufH.nil _) fun k h => absurd h (by simp)
  all_goals
    change (mem0 m top ret regs).getMem (regs .x11 + 72#64) = 4#64 at hc_1
  all_goals
    rw [hop] at hc_1
    have hop4 : t.opcode = 4 := by
      have := congrArg BitVec.toNat hc_1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpre_11] at this; exact this
  -- the panicking index checks
  · refine .inr ⟨hop4, ?_⟩; rw [BitVec.le_def] at hc; simp at hc; omega
  · refine .inr ⟨hop4, ?_⟩; rw [BitVec.lt_def] at hc; simp at hc; omega
  · refine .inr ⟨hop4, ?_⟩; have := congrArg BitVec.toNat hc; simp at this; omega
  all_goals
    have hl : 13 < (regs .x13).toNat := by
      have h4 := fun h => hc (BitVec.eq_of_toNat_eq h)
      rw [BitVec.le_def] at hc_3; simp at hc_3 h4; omega
    obtain ⟨h8, hR⟩ : (regs .x12).toNat % 8 = 0 ∧ ((top.toNat ≤ (regs .x12).toNat ∧
        (regs .x12).toNat + 16 * cols.length ≤ 0xc0000000) ∨ (env.alloc.bottom ≤ (regs .x12).toNat ∧
        (regs .x12).toNat + 16 * cols.length ≤ env.alloc.top)) :=
      hRc.resolve_left fun h => by rw [h] at hpre_13; simp at hpre_13; omega
  all_goals try (rw [inWindow_iff, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
  all_goals try (rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)
  -- `JUMP`: the columns named by their values at entry, then the rest of the run
  refine total_upd .x19 (v := m.getMem (regs .x12 + 80#64)) ?_ ?_
  · rv_mem
    exact mem0_frame (env := env) (by omega) _ fun ⟨h1, h2⟩ => by
      rw [BitVec.toNat_add] at h1 h2; simp only [BitVec.toNat_ofNat] at h1 h2; omega
  refine total_upd .x18 (v := m.getMem (regs .x12 + 88#64)) ?_ ?_
  · rv_mem
    exact mem0_frame (env := env) (by omega) _ fun ⟨h1, h2⟩ => by
      rw [BitVec.toNat_add] at h1 h2; simp only [BitVec.toNat_ofNat] at h1 h2; omega
  refine total_upd .x21 (v := m.getMem (regs .x12 + 192#64)) ?_ ?_
  · rv_mem
    exact mem0_frame (env := env) (by omega) _ fun ⟨h1, h2⟩ => by
      rw [BitVec.toNat_add] at h1 h2; simp only [BitVec.toNat_ofNat] at h1 h2; omega
  refine total_upd .x22 (v := m.getMem (regs .x12 + 200#64)) ?_ ?_
  · rv_mem
    exact mem0_frame (env := env) (by omega) _ fun ⟨h1, h2⟩ => by
      rw [BitVec.toNat_add] at h1 h2; simp only [BitVec.toNat_ofNat] at h1 h2; omega
  refine total_upd .x9 (v := m.getMem (regs .x12 + 216#64)) ?_ ?_
  · rv_mem
    have e216 : (regs .x12 + 216#64).toNat = (regs .x12).toNat + 216 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have e136 : (top + 18446744073709551480#64).toNat = top.toNat - 136 := toNat_neg rfl (by omega)
    refine (MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)).trans ?_
    · rw [e216, e136]; omega
    · exact mem0_frame (env := env) (by omega) _ fun ⟨h1, h2⟩ => by rw [e216] at h1 h2; omega
  rv_symTH hp stop [305] with [hL] using [hF', hC', hB, hH]
  all_goals
    have hM1 : ∀ v, AllocAt env.alloc ((mem0 m top ret regs).setMem (top + 18446744073709551480#64) v) g live :=
      fun v => allocAt_keep hM0 ((FrameW.refl (fun a : Word => env.stackLimit.toNat ≤ a.toNat ∧
        a.toNat < top.toNat) _).setMem ⟨by rw [toNat_neg (k := 136) rfl (by omega)]; omega,
          by rw [toNat_neg (k := 136) rfl (by omega)]; omega⟩) fun a ha => ⟨by omega, by omega⟩
  all_goals have e128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  all_goals have e120 : (top + 18446744073709551496#64).toNat = top.toNat - 120 := toNat_neg rfl (by omega)
  all_goals have e112 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := toNat_neg rfl (by omega)
  all_goals have e104 : (top + 18446744073709551512#64).toNat = top.toNat - 104 := toNat_neg rfl (by omega)
  -- `allocate_first_fit`'s precondition
  · rw [eA8, show env.alloc.heap + 8 + 8 = env.alloc.heap + 16 by omega]
    refine (fun v => ?_ : ∀ v, HolesAt (memNat ((mem0 m top ret regs).setMem (top + 18446744073709551480#64) v))
      0 8 (env.alloc.heap + 16) g.list.holes) _
    have := (hM1 v).2.2.2.2.2.2
    rw [i3, i4, i6] at this; exact this
  · intro h hh
    have := (holesOk_of_canon hpre_18).1 h hh
    rw [hpre_16, hpre_17] at this; exact this
  · exact (holesOk_of_canon hpre_18).2
  · exact ⟨1, rfl⟩
  all_goals
    have hpost : AffPost g.list.holes (affR L top) (mem0 m top ret regs) r1 m1 := by
      unfold AffPost affR; exact hret1_16
  all_goals
    have hs8 : (top + 18446744073709551496#64).toNat = (top + 18446744073709551488#64).toNat + 8 := by
      rw [e120, e128]; omega
  -- `Err`: no room
  · left
    have hn := alloc_site_err (regs := affR L top) (s8 := top + 18446744073709551496#64) ⟨1, rfl⟩ hpost hs8 hc
    have := galloc_none_not_room hgk.1 hpre_26 ⟨1, rfl⟩ hn
    simpa [constraintsP, hop4, affR] using this
  obtain ⟨q, g', hg, hq, hAt, hfresh, hhi, ⟨hqb, hqt, hq8⟩, hst⟩ := alloc_site (r' := r1)
    (sp := top + 18446744073709551512#64) (a := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
    (s := top + 18446744073709551504#64) (hf := hret1_14) hO (hM1 _) hpre_26
    (by show (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = _; exact eA8)
    (by show _ ≤ (top + 18446744073709551488#64).toNat; rw [e128]; omega)
    (by show (top + 18446744073709551488#64).toNat + 24 ≤ (top + 18446744073709551512#64).toNat
        rw [e128, e104]; omega)
    ⟨1, rfl⟩ (by unfold AffPost; exact hret1_16)
    (by show (top + 18446744073709551496#64).toNat = (top + 18446744073709551488#64).toNat + 8; exact hs8) hc eA
    (by show (top + 18446744073709551504#64).toNat = (top + 18446744073709551488#64).toNat + 16
        rw [e112, e128]; omega) rfl
  have a32 : alignSize (32#64 : Word).toNat = 32 := by decide
  replace hq : (m1.getMem (top + 18446744073709551488#64)).toNat = q := hq
  replace hAt : AllocAt env.alloc (m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
      (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) + m1.getMem (top + 18446744073709551504#64))) g'
      (⟨q, 32⟩ :: live) := by rw [← a32]; exact hAt
  replace hfresh : (⟨q, 32⟩ : Hole) ∉ live := by rw [← a32]; exact hfresh
  replace hhi : g'.list.hi ≤ τ + 32 := by rw [← a32]; exact hhi
  replace hqt : q + 32 ≤ env.alloc.top := by rw [← a32]; exact hqt
  replace hg : galloc g 32 8 = some (q, g') := hg
  have e208 : (regs .x12 + 208#64).toNat = (regs .x12).toNat + 208 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have e136 : (top + 18446744073709551480#64).toNat = top.toNat - 136 := toNat_neg rfl (by omega)
  have e128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have eA8' := eA8
  have hnA : ∀ (R : Reg → Word) (M : MachineState) (a : Word), R .x10 = top + 18446744073709551488#64 →
      R .x11 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64 → top.toNat - 136 ≤ a.toNat →
      a.toNat < top.toNat - 128 ∨ top.toNat - 104 ≤ a.toNat → a.toNat < top.toNat →
      ¬ AffW g.list.holes R M a := by
    intro R M a r10 r11 h1 h2 h3
    rintro (h | h | h | h | ⟨g0, hg0, hgm⟩)
    · rw [r10] at h; have := congrArg BitVec.toNat h; rw [e128] at this; omega
    · rw [r10] at h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_add, e128] at this; simp at this; omega
    · rw [r10] at h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_add, e128] at this; simp at this; omega
    · rw [r11] at h; have := congrArg BitVec.toNat h
      have hs48 : env.alloc.statSize = 48 := by rw [hae]; rfl
      rw [BitVec.toNat_add, eA8] at this; simp at this; omega
    · have hf := (hole_free hgk.1 hg0 hgm).2.1
      have h7 := w7; have h1' := w1; have h3' := hpre_3; omega
  have hsp8 : m1.getMem (top + 18446744073709551480#64) = m.getMem (regs .x12 + 208#64) := by
    rw [hret1_14 _ (hnA _ _ _ rfl rfl (by omega) (by omega) (by omega))]
    rw [MachineState.getMem_setMem_eq]
    exact mem0_frame (env := env) (by omega) _ fun ⟨h1, h2⟩ => by rw [e208] at h1 h2; omega
  have hle : ∀ a : Word, top.toNat - 144 ≤ a.toNat → top + 18446744073709551472#64 ≤ a := fun a h => by
    rw [BitVec.le_def, toNat_neg (k := 144) rfl (by omega)]; omega
  have hnS : ∀ a : Word, top.toNat - 144 ≤ a.toNat →
      ¬ StackW env (top + 18446744073709551472#64) (fun _ => False) a := fun a h hw => by
    rcases hw with ⟨-, hw⟩ | hw
    · rw [toNat_neg (k := 144) rfl (by omega)] at hw; omega
    · exact hw
  have hk8 : ∀ a : Word, ¬ StackW env (top + 18446744073709551472#64) (fun _ => False) a →
      m8.getMem a = (m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (m1.getMem (L.d_ALLOCATOR.hi +
        L.d_ALLOCATOR.lo) + m1.getMem (top + 18446744073709551504#64))).getMem a := fun a h =>
    ((((hret8_14 a h).trans (hret7_14 a h)).trans (hret6_14 a h)).trans (hret5_14 a h)).trans
      ((hret4_14 a h).trans (hret3_14 a h))
  have hup : ∀ a : Word, top.toNat - 104 ≤ a.toNat → a.toNat < top.toNat →
      m8.getMem a = (mem0 m top ret regs).getMem a := by
    intro a h1 h2
    rw [hk8 a (hnS a (by omega)), MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA]; omega)),
      hret1_14 _ (hnA _ _ _ rfl rfl (by omega) (by omega) (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e136]; omega))]
    rfl
  have hFr8 : ∀ a : Word, ¬ HeapW env live [] ConstraintsOut regs m a → m8.getMem a = m.getMem a := by
    intro a ha
    have hns : ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) := fun h =>
      ha (HeapW.stack h.1 (by rw [hpre_2]; exact h.2))
    have hnst : ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) := fun h =>
      ha (HeapW.static h.1 h.2)
    have hnfree : ¬ (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top ∧ ∀ b ∈ live, ¬ b.Mem a.toNat) :=
      fun h => ha (HeapW.free h.1 h.2.1 h.2.2)
    have hs48 : env.alloc.statSize = 48 := by rw [hae]; rfl
    rw [hk8 a fun hw => by
        rcases hw with ⟨h1, h2⟩ | hw
        · rw [toNat_neg (k := 144) rfl (by omega)] at h2; exact hns ⟨h1, by omega⟩
        · exact hw,
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat fun h => hnst ⟨by omega, by omega⟩)]
    have hnB : ∀ (R : Reg → Word) (M : MachineState), R .x10 = top + 18446744073709551488#64 →
        R .x11 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64 → ¬ AffW g.list.holes R M a := by
      intro R M r10 r11
      rintro (h | h | h | h | ⟨g0, hg0, hgm⟩)
      · rw [r10] at h; have := congrArg BitVec.toNat h; rw [e128] at this; exact hns ⟨by omega, by omega⟩
      · rw [r10] at h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_add, e128] at this; simp at this; exact hns ⟨by omega, by omega⟩
      · rw [r10] at h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_add, e128] at this; simp at this; exact hns ⟨by omega, by omega⟩
      · rw [r11] at h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_add, eA8] at this; simp at this; exact hnst ⟨by omega, by omega⟩
      · have := hole_free hgk.1 hg0 hgm
        exact hnfree ⟨this.1, this.2.1, this.2.2⟩
    rw [hret1_14 a (hnB _ _ rfl rfl),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e136]; intro h; exact hns ⟨by omega, by omega⟩))]
    exact mem0_frame (env := env) (by omega) a hns
  have hA8m : AllocAt env.alloc m8 g' (⟨q, 32⟩ :: live) :=
    allocAt_keep hAt (W := StackW env (top + 18446744073709551472#64) (fun _ => False))
      (fun a ha => (hk8 a ha)) fun a hw => by
        rcases hw with ⟨h1, h2⟩ | hw
        · rw [toNat_neg (k := 144) rfl (by omega)] at h2; exact ⟨by omega, by omega⟩
        · exact hw.elim
  have hcd8 : m8.code = m.code := by
    rw [hret8_19, hret7_19, hret6_19, hret5_19, hret4_19, hret3_19, MachineState.code_setMem, hret1_17]
    simp
  have hpr := (ghost_alloc_fresh (own := []) hgk.1 hpre_26 ⟨1, rfl⟩ hg).2.1
  rw [show alignSize 32 = 32 by decide] at hpr
  have hcol : ∀ k (h : k < cols.length), Model.limbs cols[k] =
      (m.getMem (regs .x12 + BitVec.ofNat 64 (16 * k)), m.getMem (regs .x12 + BitVec.ofNat 64 (16 * k + 8))) :=
    fun k h => eAtH_pair (hpre_15 k h)
  have hlen : 13 < cols.length := by omega
  refine tail hp hL hk hpre_2 (by omega) hpre_6 hpre_7 hpre_8 hx2 hpre_27 hg hpr hfresh hq hqb hqt hq8
    hop4 hlen (hcol 5 (by omega)) (hcol 12 (by omega)) (hcol 13 hlen) _ m8 ?_ hA8m hFr8 hup hret8_15
    (hpre_28.after hcd8) hcd8
  refine ⟨by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x8], ?_, ?_, ?_, ?_, by rw [Tactic.rf_get_x27]⟩
  · rv_mem
    rw [hsp8]; exact val24 _ _ _ _ _ _
  · rv_mem
    exact val25 _ _ _ _ _ _
  · rv_mem
    rw [hsp8]; exact val13 _ _ _ _
  · rv_mem
    rw [hsp8]; exact val10 _ _ _ _

/-- **`Table::constraints` meets `ConstraintsC`**, with 144 bytes of frame above its callees'. -/
theorem total (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    {needC needB : Nat} (hn : 144 + needC ≤ need) (hnB : 144 + needB ≤ need) (hae : env.alloc = AllocEnv.image)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hC : ClmulC env p L.clmul.idx needC)
    (hB : AbortsH env p L.panicBoundsCheck.idx needB) (hH : HaltH env p L.halt.idx) :
    ConstraintsC env p i need := by
  intro t cols live own τ
  refine HoldsTH.of_forall (fun x => run hp hL hD hn hnB hae hF hC hB hH x live τ t cols)
    fun _ _ _ _ ⟨hpre, g, hat, hown, hτ⟩ => ?_
  obtain ⟨rfl, -⟩ := id hpre
  exact ⟨g, ⟨hpre, hat, hτ⟩, fun _ _ h => h, fun _ h => h, fun _ _ h => h⟩

open MachineChecked.RiscV.Lift in
/-- **`Table::constraints` of the faithful image meets `ConstraintsC`**, from `clmul`'s `ClmulC` (track F) and
`panic_bounds_check`'s `AbortsH` (track T), for every `need` at least its 304 bytes. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : GenF.Needs.Verifier.Layout.Table.Constraints ≤ need)
    (hd : (0xa0000348#64, 0x8888888888888888#64) ∈ env.data) :
    ConstraintsC env (liftProg GenF.fns) GenF.Idx.Verifier.Layout.Table.Constraints need :=
  total GenF.Verifier.Layout.Table.Constraints.tmpl_eq GenF.Verifier.Layout.Table.Constraints.wf rfl
    (needC := GenF.Needs.Verifier.Field.Clmul) (needB := GenF.Needs.Core.Panicking.PanicBoundsCheck)
    (by unfold GenF.Needs.Verifier.Layout.Table.Constraints at hn; unfold GenF.Needs.Verifier.Field.Clmul; omega)
    (by unfold GenF.Needs.Verifier.Layout.Table.Constraints at hn
        unfold GenF.Needs.Core.Panicking.PanicBoundsCheck; omega)
    hae (Alloc.AllocateFirstFit.total_image env)
    (Field.Clmul.total_image env hd (by unfold GenF.Needs.Verifier.Field.Clmul; omega)) (Runtime.Panics.panicBoundsCheck_image env _)
    (Alloc.Halt.halt_image env)

end Rv64mc.ProofF.Layout.TableConstraints

/-- info: 'Rv64mc.ProofF.Layout.TableConstraints.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.TableConstraints.total

/-- info: 'Rv64mc.ProofF.Layout.TableConstraints.total_image' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.TableConstraints.total_image
