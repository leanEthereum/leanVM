/-
  Rv64mcFaithful.ProofF.Field.Powers.Cut

  **The states of `powers(base, count)`** (the template `GenF.Verifier.Field.Powers`, 154 instructions; a label `k` at
  template pc `2 k`). The frame is 160 bytes: `ra` and `s0` to `s11` saved at `top - 8` down to `top - 104` (`pro`),
  the result's slot at `sp + 0x8`, `base`'s limbs at `sp + 0x10` and `sp + 0x18`, the `Vec`'s header at `sp + 0x20`
  (capacity, pointer, length; `allocate_first_fit`'s result before).

  The loop head is label 123 (`I123`, `k` powers pushed); the return path starts at label 130 (`I130`, the `Vec` on the
  stack). The Model's state after `k` pushes is `pst` (`Model.powersM`'s fold).

  ## Main definitions

  * `Fx`, `pro`, `pre1`, `pst`, `BufAt`, `Hp`, `Bk`, `St`, `LocW`, `I123`, `I130`

  ## Main results

  * `no_ovf`, `ovf`, `shl4`, `powersP_pos`, `not_room`: `Vec::with_capacity`'s size check
  * `pst_succ`, `pst_len`, `BufAt.push`, `BufAt.frame`, `blk_not_prot`, `blk_not_hole`, `St.keep`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Field
import Rv64mcFaithful.ProofF.Shared.Repr.Multilinear
import Rv64mcFaithful.ProofF.Heap.Step
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitImage
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldBlocks
import Rv64mcFaithful.ProofF.Shared.Lemmas.StackWords
import Rv64mcFaithful.ProofF.Field.Clmul
import Rv64mc.GenF.Tmpl.Verifier.Field.Powers
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Field.Powers

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.Model (Limbs eOne eMul)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Shared.Contracts (ClmulC powersP)
open Rv64mc.GenF.Verifier.Field.Powers (Link tmpl)

/-- The fixed facts: the template, its links, the callees' contracts, the image's allocator, the stack. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (needC : Nat) (top : Word)
    (m0 : MachineState) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64
  hae : env.alloc = AllocEnv.image
  hF : AffSpecT env p L.allocateFirstFit.idx
  hO : AbortsH env p L.capacityOverflow.idx needC
  hC : ClmulC env p L.clmul.idx needC
  hH : HaltH env p L.halt.idx
  room : env.stackLimit.toNat + 160 + needC ≤ top.toNat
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

/-- The memory at the allocation (label 31): the prologue's, then the slot and `base`'s limbs. -/
def pre1 (m : MachineState) (top : Word) (regs : Reg → Word) : MachineState :=
  (((pro m top regs).setMem (top + 0xffffffffffffff68#64) (regs .x10)).setMem (top + 0xffffffffffffff78#64)
    (regs .x12)).setMem (top + 0xffffffffffffff70#64) (regs .x11)

/-! ## `Vec::with_capacity`'s size check -/

/-- **No overflow**: `count < 2^59`. -/
theorem no_ovf {c : Word}
    (h : BinOp.ult.eval 0#64 (c >>> 60) ||| BinOp.ult.eval 9223372036854775800#64 (c <<< 4) = 0#64) :
    c.toNat < 2 ^ 59 := by
  simp only [BinOp.eval] at h
  by_contra hc
  by_cases h60 : c.toNat < 2 ^ 60
  · have e : (c <<< 4).toNat = 16 * c.toNat := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have : BitVec.ult 9223372036854775800#64 (c <<< 4) = true := by
      simp only [BitVec.ult, e, decide_eq_true_eq]; simp; omega
    rw [this] at h; split at h <;> simp at h
  · have : BitVec.ult 0#64 (c >>> 60) = true := by
      simp only [BitVec.ult, BitVec.toNat_ushiftRight, decide_eq_true_eq]; simp; omega
    rw [this] at h; simp at h

/-- **Overflow**: `count ≥ 2^59`. -/
theorem ovf {c : Word}
    (h : ¬ BinOp.ult.eval 0#64 (c >>> 60) ||| BinOp.ult.eval 9223372036854775800#64 (c <<< 4) = 0#64) :
    2 ^ 59 ≤ c.toNat := by
  simp only [BinOp.eval] at h
  by_contra hc
  have e : (c <<< 4).toNat = 16 * c.toNat := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have h1 : BitVec.ult 9223372036854775800#64 (c <<< 4) = false := by
    simp only [BitVec.ult, e, decide_eq_false_iff_not]; simp; omega
  have h2 : BitVec.ult 0#64 (c >>> 60) = false := by
    simp only [BitVec.ult, BitVec.toNat_ushiftRight, decide_eq_false_iff_not]; simp; omega
  rw [h1, h2] at h; simp at h

theorem shl4 {c : Word} (h : c.toNat < 2 ^ 59) : (c <<< 4).toNat = 16 * c.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

theorem powersP_pos {c : Nat} (h : 0 < c) : powersP c = alignSize (16 * c) := by
  unfold powersP; split_ifs <;> first | omega | rfl

/-- **No `Room` for `2^59` powers or more.** -/
theorem not_room {ae : AllocEnv} {τ c : Nat} (ht : ae.top ≤ 0x78000000) (h : 2 ^ 59 ≤ c) :
    ¬ Room ae τ (powersP c) := by
  unfold Room powersP
  have := le_alignSize (GenF.Layouts.E.byteSize * c)
  simp only [GenF.Layouts.E.byteSize] at this ⊢
  split_ifs <;> omega

/-- **The Model's state after `k` pushes**: the powers pushed and the next one (`Model.powersM`'s fold). -/
def pst (b : Limbs) (k : Nat) : List Limbs × Limbs :=
  (List.range k).foldl (fun (st : List Limbs × Limbs) _ => (st.1 ++ [st.2], eMul st.2 b)) ([], eOne)

theorem powersM_eq_pst (b : Limbs) (n : Nat) : Model.powersM b n = (pst b n).1 := rfl

theorem pst_succ (b : Limbs) (k : Nat) : pst b (k + 1) = ((pst b k).1 ++ [(pst b k).2], eMul (pst b k).2 b) := by
  rw [pst, List.range_succ, List.foldl_append]; rfl

theorem pst_len (b : Limbs) : ∀ k, (pst b k).1.length = k
  | 0 => rfl
  | k + 1 => by rw [pst_succ, List.length_append, pst_len b k]; rfl

/-- **The elements `l` from `P`**, `E`'s layout. -/
def BufAt (M : MachineState) (P : Nat) (l : List Limbs) : Prop :=
  ∀ j (h : j < l.length), EAtH M (BitVec.ofNat 64 P + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * j)) l[j]

/-- **One element pushed**: `e`'s limbs stored at `P + 16 k`, `k = l.length`. -/
theorem BufAt.push {M : MachineState} {P : Nat} {l : List Limbs} (h : BufAt M P l) {w : Word} {e : Limbs}
    (hP : P + 16 * l.length + 16 < 2 ^ 64) (hw : w.toNat = P + 16 * l.length) :
    BufAt ((M.setMem w e.1).setMem (w + 8#64) e.2) P (l ++ [e]) := by
  intro j hj
  rw [List.length_append, List.length_singleton] at hj
  have ej : ∀ c : Nat, c ≤ 8 → (BitVec.ofNat 64 P + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * j) +
      BitVec.ofNat 64 c).toNat = P + 16 * j + c := fun c hc => by
    simp only [GenF.Layouts.E.byteSize, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hw8 : (w + 8#64).toNat = P + 16 * l.length + 8 := by rw [BitVec.toNat_add, hw]; simp; omega
  unfold EAtH
  simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1]
  by_cases hjl : j < l.length
  · rw [List.getElem_append_left hjl]
    have h0 := ej 0 (by omega)
    have h1 := ej 8 (by omega)
    rw [MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; omega),
      MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; omega),
      MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; omega),
      MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; omega)]
    exact h j hjl
  · have hj' : j = l.length := by omega
    subst hj'
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    have h0 : BitVec.ofNat 64 P + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * l.length) + BitVec.ofNat 64 0 = w :=
      BitVec.eq_of_toNat_eq (by rw [ej 0 (by omega), hw]; rfl)
    have h1 : BitVec.ofNat 64 P + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * l.length) + BitVec.ofNat 64 8 =
        w + 8#64 := BitVec.eq_of_toNat_eq (by rw [ej 8 (by omega), hw8])
    rw [h0, h1, MachineState.getMem_setMem_ne (fun e => by have := congrArg BitVec.toNat e; omega),
      MachineState.getMem_setMem_eq, MachineState.getMem_setMem_eq]
    exact ⟨rfl, rfl⟩

/-- **The elements kept by writes outside `[P, P + 16 l.length)`.** -/
theorem BufAt.frame {M M' : MachineState} {P : Nat} {l : List Limbs} {W : Word → Prop} (h : BufAt M P l)
    (hP : P + 16 * l.length < 2 ^ 64) (hf : FrameW W M M')
    (hW : ∀ a : Word, W a → a.toNat < P ∨ P + 16 * l.length ≤ a.toNat) : BufAt M' P l := by
  intro j hj
  have ej : ∀ c : Nat, c ≤ 8 → (BitVec.ofNat 64 P + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * j) +
      BitVec.ofNat 64 c).toNat = P + 16 * j + c := fun c hc => by
    simp only [GenF.Layouts.E.byteSize, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨h0, h1⟩ := h j hj
  refine ⟨?_, ?_⟩
  · rw [hf _ fun hx => by have := hW _ hx; rw [ej 0 (by omega)] at this; omega]; exact h0
  · rw [hf _ fun hx => by have := hW _ hx; rw [ej 8 (by omega)] at this; omega]; exact h1

/-! ## The block and the states -/

/-- **The block's place**: in the heap, 8-aligned, not in use at the call. -/
def Bk (env : EnvH) (live : List Hole) (P A : Nat) : Prop :=
  env.alloc.bottom ≤ P ∧ P + A ≤ env.alloc.top ∧ P % 8 = 0 ∧ (⟨P, A⟩ : Hole) ∉ live

/-- **The ghost allocator with the block in use**, the top at most `τ + A`. -/
def Hp (env : EnvH) (live : List Hole) (τ P A : Nat) (M : MachineState) : Prop :=
  ∃ g, AllocAt env.alloc M g (⟨P, A⟩ :: live) ∧ g.list.hi ≤ τ + A

/-- **The block is in no block in use at the call.** -/
theorem blk_not_prot {env : EnvH} {live : List Hole} {τ P A : Nat} {M : MachineState} (hB : Bk env live P A)
    (hH : Hp env live τ P A M) {x : Nat} (hx : P ≤ x) (hx' : x < P + A) : ¬ Prot live [] x := by
  obtain ⟨g, hA, -⟩ := hH
  rintro ⟨b, hb, -, hbm⟩
  have := hA.1.2.2.1.eq_of_mem (List.mem_append_right _ (List.mem_cons_of_mem _ hb))
    (List.mem_append_right _ (List.mem_cons_self ..)) hbm (by simp only [Hole.Mem, Hole.stop]; omega)
  exact hB.2.2.2 (this ▸ hb)

/-- **The block is in no hole.** -/
theorem blk_not_hole {env : EnvH} {live : List Hole} {P A : Nat} {M : MachineState} {g : LHeap}
    (hA : AllocAt env.alloc M g (⟨P, A⟩ :: live)) {x : Nat} (hx : P ≤ x) (hx' : x < P + A) :
    ∀ h ∈ g.list.holes, ¬ h.Mem x := fun h hh hm =>
  (hole_free hA.1 hh hm).2.2 _ (List.mem_cons_self ..) (by simp only [Hole.Mem, Hole.stop]; omega)

/-- **Every state after the allocation**: `sp`, the saved words, the slot and `base`'s limbs on the stack, the `Vec`'s
capacity and pointer, `count` in `s0` and `s3`, the pointer in `s11`, the frame since the entry (no slot write yet),
the static data, the code, and the ghost allocator with the block `(P, A)` in use. -/
def St (env : EnvH) (top : Word) (live : List Hole) (τ : Nat) (regs : Reg → Word) (m0 : MachineState) (P A : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 0xffffffffffffff60#64 ∧ R .x8 = regs .x13 ∧ R .x19 = regs .x13 ∧ R .x27 = BitVec.ofNat 64 P ∧
    (∀ a, top + 0xffffffffffffff98#64 ≤ a → M.getMem a = (pro m0 top regs).getMem a) ∧
    M.getMem (top + 0xffffffffffffff68#64) = regs .x10 ∧ M.getMem (top + 0xffffffffffffff70#64) = regs .x11 ∧
    M.getMem (top + 0xffffffffffffff78#64) = regs .x12 ∧ M.getMem (top + 0xffffffffffffff80#64) = regs .x13 ∧
    M.getMem (top + 0xffffffffffffff88#64) = BitVec.ofNat 64 P ∧
    FrameW (HeapW env live [] (fun _ _ _ => False) regs m0) m0 M ∧ env.Static M ∧ M.code = m0.code ∧
    Hp env live τ P A M

/-- **What the loop body writes**: the callees' stacks below `sp`, the header's length word, and the block. -/
def LocW (env : EnvH) (top : Word) (P A : Nat) (a : Word) : Prop :=
  (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 160) ∨
    (top.toNat - 112 ≤ a.toNat ∧ a.toNat < top.toNat - 104) ∨
    (P ≤ a.toNat ∧ a.toNat < P + A)

/-- **`St` kept by the loop body's writes.** -/
theorem St.keep {env : EnvH} {top : Word} {live : List Hole} {τ : Nat} {regs : Reg → Word} {m0 : MachineState}
    {P A : Nat} {R R' : Reg → Word} {M M' : MachineState} {W : Word → Prop}
    (hS : St env top live τ regs m0 P A R M)
    (hB : Bk env live P A) (hw : WindowsH env top m0) (hroom : env.stackLimit.toNat + 160 ≤ top.toNat)
    (hr2 : regs .x2 = top) (hF : FrameW W M M') (hWL : ∀ a, W a → LocW env top P A a) (hc : M'.code = M.code)
    (hs : env.Static M') (h2 : R' .x2 = top + 0xffffffffffffff60#64) (h8 : R' .x8 = regs .x13)
    (h19 : R' .x19 = regs .x13) (h27 : R' .x27 = BitVec.ofNat 64 P) : St env top live τ regs m0 P A R' M' := by
  obtain ⟨-, -, -, -, hkeep, l68, l70, l78, l80, l88, hF0, -, hc0, g, hA, hhi⟩ := hS
  have hwf := hw.winFacts
  unfold WinFacts at hwf
  obtain ⟨hB0, hB1, -, -⟩ := id hB
  have kp : ∀ (c : Word) (k : Nat), c.toNat + k = 2 ^ 64 → 120 ≤ k → k ≤ 152 →
      M'.getMem (top + c) = M.getMem (top + c) := fun c k hc hk hk' => hF _ fun hx => by
    have ec : (top + c).toNat = top.toNat - k := by rw [BitVec.toNat_add]; omega
    rcases hWL _ hx with h | h | h <;> omega
  refine ⟨h2, h8, h19, h27, fun a ha => ?_, by rw [kp _ 152 rfl (by omega) (by omega)]; exact l68,
    by rw [kp _ 144 rfl (by omega) (by omega)]; exact l70, by rw [kp _ 136 rfl (by omega) (by omega)]; exact l78,
    by rw [kp _ 128 rfl (by omega) (by omega)]; exact l80, by rw [kp _ 120 rfl (by omega) (by omega)]; exact l88,
    ?_, hs, hc.trans hc0, g, ?_, hhi⟩
  · rw [hF a fun hx => ?_]
    · exact hkeep a ha
    · rw [BitVec.le_def, BitVec.toNat_add] at ha
      have : (0xffffffffffffff98#64 : Word).toNat = 2 ^ 64 - 104 := rfl
      rcases hWL a hx with h | h | h <;> omega
  · refine FrameW.trans hF0 hF fun a hx => ?_
    rcases hWL a hx with h | h | h
    · exact HeapW.stack (by omega) (by rw [hr2]; omega)
    · exact HeapW.stack (by omega) (by rw [hr2]; omega)
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, blk_not_prot hB ⟨g, hA, hhi⟩ h.1 h.2⟩))
  · refine allocAt_keep' hA hF fun a hx => ?_
    rcases hWL a hx with h | h | h
    · exact ⟨by omega, fun h' hh hm => by have := hole_free hA.1 hh hm; omega⟩
    · exact ⟨by omega, fun h' hh hm => by have := hole_free hA.1 hh hm; omega⟩
    · exact ⟨by omega, blk_not_hole hA h.1 h.2⟩

/-- **Label 123, `k` powers pushed** (`k < count`): the byte offset `16 k` in `s1`, `k` in `s2` and in the header's
length, the next power in `s6`, `s5`, `base`'s limbs summed in `s4`, the pushed powers in the block. -/
def I123 (env : EnvH) (top : Word) (live : List Hole) (τ : Nat) (regs : Reg → Word) (m0 : MachineState) (P : Nat)
    (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  k < (regs .x13).toNat ∧ Bk env live P (alignSize (16 * (regs .x13).toNat)) ∧
    (regs .x13).toNat < 2 ^ 59 ∧ St env top live τ regs m0 P (alignSize (16 * (regs .x13).toNat)) R M ∧
    R .x9 = BitVec.ofNat 64 (16 * k) ∧ R .x18 = BitVec.ofNat 64 k ∧
    R .x22 = (pst (regs .x11, regs .x12) k).2.1 ∧ R .x21 = (pst (regs .x11, regs .x12) k).2.2 ∧
    R .x20 = regs .x12 ^^^ regs .x11 ∧ M.getMem (top + 0xffffffffffffff90#64) = BitVec.ofNat 64 k ∧
    BufAt M P (pst (regs .x11, regs .x12) k).1

/-- **Label 130, the `Vec` built on the stack** at `sp + 0x20`, owning `bufs`, each new at the call, in the heap and
ending at most `τ + powersP count`; the ghost allocator with them in use. -/
def I130 (env : EnvH) (top : Word) (live : List Hole) (τ : Nat) (regs : Reg → Word) (m0 : MachineState)
    (bufs : List Hole) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 0xffffffffffffff60#64 ∧
    (∀ a, top + 0xffffffffffffff98#64 ≤ a → M.getMem a = (pro m0 top regs).getMem a) ∧
    M.getMem (top + 0xffffffffffffff68#64) = regs .x10 ∧
    FrameW (HeapW env live [] (fun _ _ _ => False) regs m0) m0 M ∧ env.Static M ∧ M.code = m0.code ∧
    EVecAtH M (top + 0xffffffffffffff80#64) (Model.powersM (regs .x11, regs .x12) (regs .x13).toNat) bufs ∧
    (∃ g, AllocAt env.alloc M g (bufs ++ live) ∧ g.list.hi ≤ τ + powersP (regs .x13).toNat) ∧
    ∀ b ∈ bufs, b ∉ live ∧ b.stop ≤ τ + powersP (regs .x13).toNat ∧ env.alloc.bottom ≤ b.addr ∧
      b.stop ≤ env.alloc.top

end Rv64mc.ProofF.Field.Powers
