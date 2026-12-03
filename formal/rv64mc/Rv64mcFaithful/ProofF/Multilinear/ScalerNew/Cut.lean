/-
  Rv64mcFaithful.ProofF.Multilinear.ScalerNew.Cut

  **The states of `Scaler::new`'s table path** (the template `GenF.Verifier.Multilinear.Scaler.New`, 293
  instructions; labels are instruction indices, a label `k` at template pc `2 k`). The frame is 208 bytes: `ra` and
  `s0` to `s11` saved at `top - 8` down to `top - 104` (`pro`), the result's slot (`a0`) at `sp`, and the loops'
  locals at `sp + 0x8` to `sp + 0x48`. The table's block is `P` (`16 * 1408` bytes); its doublewords are
  `TabAt`: entry `i`'s limbs are `tabVal r i` below `K`, zero above (`cellW`).

  Every state of the table path carries `St`: `sp`, the saved words, the slot, the three constant locals
  (`sp + 0x18` the block, `sp + 0x10` its size, `sp + 0x8` a limb's bytes), the frame since the entry, the static
  data, the code, and the ghost allocator with the block in use (`Hp`).

  The loop heads' states: `I48` (a limb next), `I57` (a table next), `I227` (the inner loop), `I240` (a table
  filled), `I265` (the tables filled).

  ## Main definitions

  * `Fx`, `pro`, `Hp`, `St`, `Bk`, `LocW`, `cellW`, `TabAt`
  * `I48`, `I57`, `I227`, `I240`, `I265`

  ## Main results

  * `pw_iter`, `gsn`, `getMem_zero`
  * `TabAt.zero`, `TabAt.read`, `TabAt.frame`, `TabAt.store`, `TabAt.block`, `TabAt.list`
  * `blk_not_prot`, `blk_not_hole`, `St.keep`
-/

import Rv64mcFaithful.ProofF.Multilinear.ScalerNew.Defs
import Rv64mcFaithful.ProofF.Multilinear.ScalerNew.Table
import Rv64mcFaithful.ProofF.Multilinear.ScalerNew.Blocks
import Rv64mcFaithful.ProofF.Heap.Step
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitImage
import Rv64mcFaithful.ProofF.BytecodeNew.Defs
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mc.GenF.Tmpl.Verifier.Multilinear.Scaler.New
import Rv64mc.Core.ReprBytes
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Multilinear.ScalerNew

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.Model (Limbs eZero)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.BytecodeNew (MemsetH)
open Rv64mc.GenF.Verifier.Multilinear.Scaler.New (Link tmpl)

/-- The fixed facts: the template, its links, the callees' contracts, the image's allocator, the stack. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (needM : Nat) (top : Word)
    (m0 : MachineState) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64
  hae : env.alloc = AllocEnv.image
  hF : AffSpecT env p L.allocateFirstFit.idx
  hM : MemsetH env p L.memset.idx needM
  hH : HaltH env p L.halt.idx
  room : env.stackLimit.toNat + 208 + needM ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m0

/-- The memory after the prologue: `ra` and `s0` to `s11`. -/
def pro (m : MachineState) (top : Word) (regs : Reg → Word) : MachineState :=
  ((((((((((((m.setMem (top + 0xfffffffffffffff8#64) (regs .x1)).setMem (top + 0xfffffffffffffff0#64)
    (regs .x8)).setMem (top + 0xffffffffffffffe8#64) (regs .x9)).setMem (top + 0xffffffffffffffe0#64)
    (regs .x18)).setMem (top + 0xffffffffffffffd8#64) (regs .x19)).setMem (top + 0xffffffffffffffd0#64)
    (regs .x20)).setMem (top + 0xffffffffffffffc8#64) (regs .x21)).setMem (top + 0xffffffffffffffc0#64)
    (regs .x22)).setMem (top + 0xffffffffffffffb8#64) (regs .x23)).setMem (top + 0xffffffffffffffb0#64)
    (regs .x24)).setMem (top + 0xffffffffffffffa8#64) (regs .x25)).setMem (top + 0xffffffffffffffa0#64)
    (regs .x26)).setMem (top + 0xffffffffffffff98#64) (regs .x27)

/-- **The ghost allocator with the table's block in use**, the block fresh at the call, the top at most
`τ + 16 * 1408`. -/
def Hp (env : EnvH) (live : List Hole) (τ P : Nat) (M : MachineState) : Prop :=
  ∃ g, AllocAt env.alloc M g (⟨P, 22528⟩ :: live) ∧ g.list.hi ≤ τ + 22528

/-- **Every state of the table path.** -/
def St (env : EnvH) (top : Word) (live : List Hole) (τ : Nat) (regs : Reg → Word) (m0 : MachineState) (P : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 0xffffffffffffff30#64 ∧
    (∀ a, top + 0xffffffffffffff98#64 ≤ a → M.getMem a = (pro m0 top regs).getMem a) ∧
    M.getMem (top + 0xffffffffffffff30#64) = regs .x10 ∧
    M.getMem (top + 0xffffffffffffff48#64) = BitVec.ofNat 64 P ∧
    M.getMem (top + 0xffffffffffffff40#64) = 22528#64 ∧ M.getMem (top + 0xffffffffffffff38#64) = 11264#64 ∧
    FrameW (HeapW env live [] ScalerNewOut regs m0) m0 M ∧ env.Static M ∧ M.code = m0.code ∧ Hp env live τ P M

/-- `x^b` times a power, limb by limb. -/
theorem pw_iter (r : Limbs) (t k b : ℕ) :
    pw r t (k + b) = ((Rv64mc.Model.timesX^[b]) (pw r t k).1, (Rv64mc.Model.timesX^[b]) (pw r t k).2) := by
  rw [pw_add, ltimesX_iter]

/-- A read past a store at another offset from the same base. -/
theorem gsn {M : MachineState} {A c1 c2 v : Word} (h : c1 ≠ c2) :
    (M.setMem (A + c1) v).getMem (A + c2) = M.getMem (A + c2) :=
  MachineState.getMem_setMem_ne fun e => h (by simpa using e.symm)

/-! ## The table in memory -/

/-- Doubleword `k` of the tables filled below `K`. -/
def cellW (r : Limbs) (K k : Nat) : Word := if k % 2 = 0 then (cellV r K (k / 2)).1 else (cellV r K (k / 2)).2

/-- **The tables at `P`, filled below `K`.** -/
def TabAt (M : MachineState) (P : Nat) (r : Limbs) (K : Nat) : Prop :=
  ∀ k < 2816, ∀ w : Word, w.toNat = P + 8 * k → M.getMem w = cellW r K k

/-- **Eight zero bytes at an aligned address are a zero doubleword.** -/
theorem getMem_zero {m : MachineState} {a : Word} (ha : a.toNat % 8 = 0)
    (h : ∀ k, k < 8 → m.getByte (a + BitVec.ofNat 64 k) = 0#8) : m.getMem a = 0#64 :=
  eq_of_forall_extractByte fun k hk => by
    rw [← getByte_aligned ha hk, h k hk]
    interval_cases k <;> decide

/-- **`memset`'s zeroes are the empty tables.** -/
theorem TabAt.zero {M : MachineState} {P : Nat} {Pw : Word} (r : Limbs) (hP : Pw.toNat = P) (h8 : P % 8 = 0)
    (h : ∀ k, k < 22528 → M.getByte (Pw + BitVec.ofNat 64 k) = 0#8) : TabAt M P r 0 := by
  intro k hk w hw
  have hc : cellW r 0 k = 0#64 := by
    unfold cellW cellV; split <;> simp [eZero]
  rw [hc]
  refine getMem_zero (by omega) fun j hj => ?_
  have e : w + BitVec.ofNat 64 j = Pw + BitVec.ofNat 64 (8 * k + j) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_lt (by omega), toNat_add_lt (by omega)]; omega
  rw [e]; exact h _ (by omega)

/-- **A filled entry's limbs.** -/
theorem TabAt.read {M : MachineState} {P : Nat} {r : Limbs} {K : Nat} (h : TabAt M P r K) {i : Nat}
    (hi : i < K) (h1408 : i < 1408) {w w8 : Word} (hw : w.toNat = P + 16 * i) (hw8 : w8.toNat = P + 16 * i + 8) :
    M.getMem w = (tabVal r i).1 ∧ M.getMem w8 = (tabVal r i).2 := by
  refine ⟨?_, ?_⟩
  · rw [h (2 * i) (by omega) w (by omega)]
    simp [cellW, cellV, hi]
  · rw [h (2 * i + 1) (by omega) w8 (by omega)]
    simp [cellW, cellV, show (2 * i + 1) % 2 = 1 by omega, show (2 * i + 1) / 2 = i by omega, hi]

/-- **The tables are kept by writes outside the block.** -/
theorem TabAt.frame {M M' : MachineState} {P : Nat} {r : Limbs} {K : Nat} {W : Word → Prop} (h : TabAt M P r K)
    (hf : FrameW W M M') (hW : ∀ a : Word, W a → a.toNat < P ∨ P + 22528 ≤ a.toNat) : TabAt M' P r K :=
  fun k hk w hw => by
    rw [hf w fun hx => by have := hW w hx; omega]
    exact h k hk w hw

/-- **One entry stored**: entry `K`'s limbs at its two doublewords fill the tables below `K + 1`. -/
theorem TabAt.store {M : MachineState} {P : Nat} {r : Limbs} {K : Nat} (h : TabAt M P r K)
    {w w8 v0 v1 : Word} (hw : w.toNat = P + 16 * K) (hw8 : w8.toNat = P + 16 * K + 8) (hv0 : v0 = (tabVal r K).1)
    (hv1 : v1 = (tabVal r K).2) : TabAt ((M.setMem w v0).setMem w8 v1) P r (K + 1) := by
  intro k hk x hx
  have hc : ∀ j, j ≠ 2 * K → j ≠ 2 * K + 1 → cellW r (K + 1) j = cellW r K j := fun j h1 h2 => by
    unfold cellW cellV
    by_cases hj : j / 2 < K
    · simp [hj, show j / 2 < K + 1 by omega]
    · simp [hj, show ¬ j / 2 < K + 1 by omega]
  by_cases e1 : k = 2 * K + 1
  · subst e1
    have : x = w8 := BitVec.eq_of_toNat_eq (by omega)
    subst this
    rw [MachineState.getMem_setMem_eq, hv1]
    simp [cellW, cellV, show (2 * K + 1) % 2 = 1 by omega, show (2 * K + 1) / 2 = K by omega]
  have n1 : x ≠ w8 := fun e => by subst e; omega
  rw [MachineState.getMem_setMem_ne n1]
  by_cases e0 : k = 2 * K
  · subst e0
    have : x = w := BitVec.eq_of_toNat_eq (by omega)
    subst this
    rw [MachineState.getMem_setMem_eq, hv0]
    simp [cellW, cellV]
  have n0 : x ≠ w := fun e => by subst e; omega
  rw [MachineState.getMem_setMem_ne n0, hc k e0 e1]
  exact h k hk x hx

/-- **A block of 32 entries written**, from entry `K` on: the doublewords from `P + 16 K` to `P + 16 K + 511` are
the new cells, every other is kept. -/
theorem TabAt.block {M M' : MachineState} {P : Nat} {r : Limbs} {K : Nat} (h : TabAt M P r K)
    (hin : ∀ k, 2 * K ≤ k → k < 2 * K + 64 → ∀ w : Word, w.toNat = P + 8 * k →
      M'.getMem w = cellW r (K + 32) k)
    (hout : ∀ w : Word, P ≤ w.toNat → w.toNat < P + 22528 →
      w.toNat < P + 16 * K ∨ P + 16 * K + 512 ≤ w.toNat →
      M'.getMem w = M.getMem w) :
    TabAt M' P r (K + 32) := by
  intro k hk w hw
  by_cases hb : 2 * K ≤ k ∧ k < 2 * K + 64
  · exact hin k hb.1 hb.2 w hw
  rw [hout w (by omega) (by omega) (by omega), h k hk w hw]
  unfold cellW cellV
  by_cases hj : k / 2 < K
  · simp [hj, show k / 2 < K + 32 by omega]
  · simp [hj, show ¬ k / 2 < K + 32 by omega]

/-- **The filled tables as the `Vec`'s elements.** -/
theorem TabAt.list {M : MachineState} {P : Nat} {r : Limbs} (h : TabAt M P r 1408) (hlt : P + 22528 < 2 ^ 64) :
    ∀ k (hk : k < (part r 1408).length),
      EAtH M (BitVec.ofNat 64 P + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k)) (part r 1408)[k] := by
  intro k hk
  rw [part_length] at hk
  rw [part_getElem, cellV]
  simp only [hk, ↓reduceIte]
  have hP : (BitVec.ofNat 64 P).toNat = P := by rw [BitVec.toNat_ofNat]; omega
  have e16 : (BitVec.ofNat 64 P + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k)).toNat = P + 16 * k := by
    rw [BitVec.toNat_add, hP, BitVec.toNat_ofNat, GenF.Layouts.E.byteSize]; omega
  have e0 : (BitVec.ofNat 64 P + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k) +
      BitVec.ofNat 64 GenF.Layouts.E.c0).toNat = P + 16 * k := by
    rw [BitVec.toNat_add, e16, BitVec.toNat_ofNat, GenF.Layouts.E.c0]; omega
  have e8 : (BitVec.ofNat 64 P + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k) +
      BitVec.ofNat 64 GenF.Layouts.E.c1).toNat = P + 16 * k + 8 := by
    rw [BitVec.toNat_add, e16, BitVec.toNat_ofNat, GenF.Layouts.E.c1]; omega
  exact h.read hk hk e0 e8

end Rv64mc.ProofF.Multilinear.ScalerNew

namespace Rv64mc.ProofF.Multilinear.ScalerNew

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.Model (Limbs eZero)

/-- **The block's place**: in the heap, 8-aligned, not in use at the call. -/
def Bk (env : EnvH) (live : List Hole) (P : Nat) : Prop :=
  env.alloc.bottom ≤ P ∧ P + 22528 ≤ env.alloc.top ∧ P % 8 = 0 ∧ (⟨P, 22528⟩ : Hole) ∉ live

/-- **Label 57, table `q = 11 t + j` next**: `a4` and `a5` at its entries, its first power `pw r t (6 j)` in `s3`,
`s2`, the limb's locals (`sp + 0x20` to `sp + 0x40`), the tables filled below `64 q`. -/
def I57 (env : EnvH) (top : Word) (live : List Hole) (τ : Nat) (regs : Reg → Word) (m0 : MachineState) (P : Nat)
    (r : Limbs) (t j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  t < 2 ∧ j < 11 ∧ Bk env live P ∧ St env top live τ regs m0 P R M ∧
    (R .x14).toNat = P + 11264 * t + 1024 * j ∧ (R .x15).toNat = P + 8 + 11264 * t + 1024 * j ∧
    R .x19 = (pw r t (6 * j)).1 ∧ R .x18 = (pw r t (6 * j)).2 ∧ R .x12 = 32#64 ∧
    (M.getMem (top + 0xffffffffffffff70#64)).toNat = P + 11264 * (t + 1) ∧
    M.getMem (top + 0xffffffffffffff68#64) = (pw r t 0).2 ∧ M.getMem (top + 0xffffffffffffff60#64) = (pw r t 0).1 ∧
    (M.getMem (top + 0xffffffffffffff58#64)).toNat = P + 8 + 11264 * t ∧
    M.getMem (top + 0xffffffffffffff50#64) = BitVec.ofNat 64 (11264 * (t + 1)) ∧
    TabAt M P r (64 * (11 * t + j))

/-- **Label 227, entry `32 + low` of table `q = 11 t + j` next**: `a3` at entry `low`'s second limb, `a7 = low`,
the power `pw r t (6 j + 5)` in `a0`, `a1`, the previous one shifted in `s8`, `s6`, the tables filled below
`64 q + 32 + low`. -/
def I227 (env : EnvH) (top : Word) (live : List Hole) (τ : Nat) (regs : Reg → Word) (m0 : MachineState) (P : Nat)
    (r : Limbs) (t j low : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  t < 2 ∧ j < 11 ∧ low < 32 ∧ Bk env live P ∧ St env top live τ regs m0 P R M ∧
    (R .x14).toNat = P + 11264 * t + 1024 * j ∧ (R .x15).toNat = P + 8 + 11264 * t + 1024 * j ∧
    (R .x13).toNat = P + 8 + 11264 * t + 1024 * j + 16 * low ∧ R .x17 = BitVec.ofNat 64 low ∧
    R .x10 = (pw r t (6 * j + 5)).1 ∧ R .x11 = (pw r t (6 * j + 5)).2 ∧
    R .x24 = (pw r t (6 * j + 4)).1 <<< 1 ∧ R .x22 = (pw r t (6 * j + 4)).2 <<< 1 ∧ R .x12 = 32#64 ∧
    (M.getMem (top + 0xffffffffffffff70#64)).toNat = P + 11264 * (t + 1) ∧
    M.getMem (top + 0xffffffffffffff68#64) = (pw r t 0).2 ∧ M.getMem (top + 0xffffffffffffff60#64) = (pw r t 0).1 ∧
    (M.getMem (top + 0xffffffffffffff58#64)).toNat = P + 8 + 11264 * t ∧
    M.getMem (top + 0xffffffffffffff50#64) = BitVec.ofNat 64 (11264 * (t + 1)) ∧
    TabAt M P r (64 * (11 * t + j) + 32 + low)

/-- **What a part of the table path writes**: its stack below the saved words, and the table's block. -/
def LocW (top : Word) (P : Nat) (a : Word) : Prop :=
  (top.toNat - 208 ≤ a.toNat ∧ a.toNat < top.toNat - 104) ∨ (P ≤ a.toNat ∧ a.toNat < P + 22528)

/-- **The block is in no block in use at the call.** -/
theorem blk_not_prot {env : EnvH} {live : List Hole} {τ P : Nat} {M : MachineState} (hB : Bk env live P)
    (hH : Hp env live τ P M) {x : Nat} (hx : P ≤ x) (hx' : x < P + 22528) : ¬ Prot live [] x := by
  obtain ⟨g, hA, -⟩ := hH
  rintro ⟨b, hb, -, hbm⟩
  have := hA.1.2.2.1.eq_of_mem (List.mem_append_right _ (List.mem_cons_of_mem _ hb))
    (List.mem_append_right _ (List.mem_cons_self ..)) hbm (by simp only [Hole.Mem, Hole.stop]; omega)
  exact hB.2.2.2 (this ▸ hb)

/-- **The block is in no hole.** -/
theorem blk_not_hole {env : EnvH} {live : List Hole} {P : Nat} {M : MachineState} {g : LHeap}
    (hA : AllocAt env.alloc M g (⟨P, 22528⟩ :: live)) {x : Nat} (hx : P ≤ x) (hx' : x < P + 22528) :
    ∀ h ∈ g.list.holes, ¬ h.Mem x := fun h hh hm =>
  (hole_free hA.1 hh hm).2.2 _ (List.mem_cons_self ..) (by simp only [Hole.Mem, Hole.stop]; omega)

/-- **`St` kept by a part's writes**, given the slot and the constant locals read anew. -/
theorem St.keep {env : EnvH} {top : Word} {live : List Hole} {τ : Nat} {regs : Reg → Word} {m0 : MachineState}
    {P : Nat} {R R' : Reg → Word} {M M' : MachineState} {W : Word → Prop} (hS : St env top live τ regs m0 P R M)
    (hB : Bk env live P) (hw : WindowsH env top m0) (hroom : env.stackLimit.toNat + 208 ≤ top.toNat)
    (hr2 : regs .x2 = top)
    (hF : FrameW W M M') (hWL : ∀ a, W a → LocW top P a) (hc : M'.code = M.code) (hs : env.Static M')
    (h2 : R' .x2 = top + 0xffffffffffffff30#64) (h0 : M'.getMem (top + 0xffffffffffffff30#64) = regs .x10)
    (h18 : M'.getMem (top + 0xffffffffffffff48#64) = BitVec.ofNat 64 P)
    (h10 : M'.getMem (top + 0xffffffffffffff40#64) = 22528#64)
    (h08 : M'.getMem (top + 0xffffffffffffff38#64) = 11264#64) : St env top live τ regs m0 P R' M' := by
  obtain ⟨-, hkeep, -, -, -, -, hF0, -, hc0, g, hA, hhi⟩ := hS
  have hwf := hw.winFacts
  unfold WinFacts at hwf
  obtain ⟨hB0, hB1, -, -⟩ := id hB
  have hok := env.alloc_ok
  unfold AllocEnv.Ok at hok
  refine ⟨h2, fun a ha => ?_, h0, h18, h10, h08, ?_, hs, hc.trans hc0, g, ?_, hhi⟩
  · rw [hF a fun hx => ?_]
    · exact hkeep a ha
    · rw [BitVec.le_def, toNat_neg (k := 104) rfl (by omega)] at ha
      rcases hWL a hx with h | h <;> omega
  · refine FrameW.trans hF0 hF fun a hx => ?_
    rcases hWL a hx with h | h
    · exact HeapW.stack (by omega) (by rw [hr2]; omega)
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, blk_not_prot hB ⟨g, hA, hhi⟩ h.1 h.2⟩))
  · refine allocAt_keep' hA hF fun a hx => ?_
    rcases hWL a hx with h | h
    · exact ⟨by omega, fun h' hh hm => by
        have := hole_free hA.1 hh hm
        omega⟩
    · exact ⟨by omega, blk_not_hole hA h.1 h.2⟩

/-- **Label 48, limb `t` next**: `a0` its offset, `a5` its entries' second limbs, `y^t r` in `s3`, `s2`, the
tables filled below `704 t`. -/
def I48 (env : EnvH) (top : Word) (live : List Hole) (τ : Nat) (regs : Reg → Word) (m0 : MachineState) (P : Nat)
    (r : Limbs) (t : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  t < 2 ∧ Bk env live P ∧ St env top live τ regs m0 P R M ∧ R .x10 = BitVec.ofNat 64 (11264 * t) ∧
    (R .x15).toNat = P + 8 + 11264 * t ∧ R .x19 = (pw r t 0).1 ∧ R .x18 = (pw r t 0).2 ∧ R .x12 = 32#64 ∧
    R .x8 = 11264#64 ∧ R .x20 = 22528#64 ∧ TabAt M P r (704 * t)

/-- **Label 265, the tables filled.** -/
def I265 (env : EnvH) (top : Word) (live : List Hole) (τ : Nat) (regs : Reg → Word) (m0 : MachineState) (P : Nat)
    (r : Limbs) (R : Reg → Word) (M : MachineState) : Prop :=
  Bk env live P ∧ St env top live τ regs m0 P R M ∧ TabAt M P r 1408

/-- **Label 240, table `q = 11 t + j` filled**: as at label 227 with the tables filled below `64 q + 64`. -/
def I240 (env : EnvH) (top : Word) (live : List Hole) (τ : Nat) (regs : Reg → Word) (m0 : MachineState) (P : Nat)
    (r : Limbs) (t j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  t < 2 ∧ j < 11 ∧ Bk env live P ∧ St env top live τ regs m0 P R M ∧
    (R .x14).toNat = P + 11264 * t + 1024 * j ∧ (R .x15).toNat = P + 8 + 11264 * t + 1024 * j ∧
    R .x10 = (pw r t (6 * j + 5)).1 ∧ R .x11 = (pw r t (6 * j + 5)).2 ∧
    R .x24 = (pw r t (6 * j + 4)).1 <<< 1 ∧ R .x22 = (pw r t (6 * j + 4)).2 <<< 1 ∧ R .x12 = 32#64 ∧
    (M.getMem (top + 0xffffffffffffff70#64)).toNat = P + 11264 * (t + 1) ∧
    M.getMem (top + 0xffffffffffffff68#64) = (pw r t 0).2 ∧ M.getMem (top + 0xffffffffffffff60#64) = (pw r t 0).1 ∧
    (M.getMem (top + 0xffffffffffffff58#64)).toNat = P + 8 + 11264 * t ∧
    M.getMem (top + 0xffffffffffffff50#64) = BitVec.ofNat 64 (11264 * (t + 1)) ∧
    TabAt M P r (64 * (11 * t + j) + 64)

end Rv64mc.ProofF.Multilinear.ScalerNew
