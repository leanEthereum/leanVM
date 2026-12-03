/-
  Rv64mcFaithful.ProofF.Multilinear.EqAbove.Cut

  **The states of `Placement::eq_above(&self, point)`** (the template `GenF.Verifier.Multilinear.Placement.EqAbove`,
  102 instructions; a label `k` at template pc `2 k`). The frame is 96 bytes: `ra`, `s0` to `s7` saved at `top - 8`
  down to `top - 72` (`pro`), `allocate_first_fit`'s result at `sp` (pointer, alignment word, size). The placement is
  `pl` (`variables` in `s1`, `index` in `s5`), the point `pt` (pointer `a1`, length `a2`); `d = len - variables`
  coordinates of the selector point `selectorPointRust (index >> variables) d` go into the block `P` of
  `alignSize (16 d)` bytes (`sel`, its first `k` limbs), which the empty case does not allocate.

  The cut points: label 51 (`I51`, the selector loop, `k` coordinates written), label 59 (`I59z` without a block, `I59b`
  with the whole selector point in its block).

  ## Main definitions

  * `Fx`, `pro`, `sel`, `Sv`, `St`, `LocW`, `I51`, `I59b`, `I59z`

  ## Main results

  * `pro_getMem`, `readOk16`, `ofNat_sub`, `bit_limbs`, `sel_succ`, `sel_len`, `sel_eq`, `eqAboveP_pos`, `not_room`,
    `and63`, `bufAt_push2`, `St.keep`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Multilinear
import Rv64mcFaithful.ProofF.Shared.Lemmas.MultilinearArgs
import Rv64mcFaithful.ProofF.Shared.Lemmas.Free
import Rv64mcFaithful.ProofF.Shared.Lemmas.Slice
import Rv64mcFaithful.ProofF.Heap.Step
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitImage
import Rv64mcFaithful.ProofF.Auto.Site
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mcFaithful.ProofF.Shared.Lemmas.StackWords
import Rv64mcFaithful.ProofF.Field.Powers.Cut
import Rv64mcFaithful.ProofF.Multilinear.StackOffsets.Cut
import Rv64mc.GenF.Tmpl.Verifier.Multilinear.Placement.EqAbove
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Multilinear.EqAbove

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.Model (Limbs)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Shared.Contracts (eqAboveP EqAbovePre EqEvalC ESliceH EListAtH)
open Rv64mc.ProofF.Field.Powers (BufAt Bk Hp blk_not_prot blk_not_hole)
open Rv64mc.GenF.Verifier.Multilinear.Placement.EqAbove (Link tmpl)

/-- The fixed facts: the template, its links, the callees' contracts, the image's allocator, the stack. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (needE : Nat) (top : Word)
    (m0 : MachineState) : Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hA : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64
  hae : env.alloc = AllocEnv.image
  hF : AffSpecT env p L.allocateFirstFit.idx
  hE : EqEvalC env p L.eqEval.idx needE
  hD : DeallocSpecTC env p L.deallocate.idx needE
  hO : AbortsH env p L.capacityOverflow.idx needE
  hS : AbortsH env p L.sliceIndexFail.idx needE
  hH : HaltH env p L.halt.idx
  room : env.stackLimit.toNat + 96 + needE ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m0

/-- The memory after the prologue: `ra` and `s0` to `s7`. -/
def pro (m : MachineState) (top : Word) (regs : Reg → Word) : MachineState :=
  ((((((((m.setMem (top + 0xfffffffffffffff8#64) (regs .x1)).setMem (top + 0xfffffffffffffff0#64)
    (regs .x8)).setMem (top + 0xffffffffffffffe8#64) (regs .x9)).setMem (top + 0xffffffffffffffe0#64)
    (regs .x18)).setMem (top + 0xffffffffffffffd8#64) (regs .x19)).setMem (top + 0xffffffffffffffd0#64)
    (regs .x20)).setMem (top + 0xffffffffffffffc8#64) (regs .x21)).setMem (top + 0xffffffffffffffc0#64)
    (regs .x22)).setMem (top + 0xffffffffffffffb8#64) (regs .x23)

/-- **A word outside the saved registers' slots reads through the prologue.** -/
theorem pro_getMem {m : MachineState} {top : Word} {regs : Reg → Word} {a : Word} (ht : 72 ≤ top.toNat)
    (ha : a.toNat < top.toNat - 72 ∨ top.toNat ≤ a.toNat) : (pro m top regs).getMem a = m.getMem a := by
  have e : ∀ (c : Word) (k : Nat), c.toNat + k = 2 ^ 64 → k ≤ 72 → a ≠ top + c := fun c k hc hk h => by
    have := congrArg BitVec.toNat h; rw [toNat_neg hc (by omega)] at this; omega
  unfold pro
  rw [MachineState.getMem_setMem_ne (e _ 72 rfl le_rfl), MachineState.getMem_setMem_ne (e _ 64 rfl (by omega)),
    MachineState.getMem_setMem_ne (e _ 56 rfl (by omega)), MachineState.getMem_setMem_ne (e _ 48 rfl (by omega)),
    MachineState.getMem_setMem_ne (e _ 40 rfl (by omega)), MachineState.getMem_setMem_ne (e _ 32 rfl (by omega)),
    MachineState.getMem_setMem_ne (e _ 24 rfl (by omega)), MachineState.getMem_setMem_ne (e _ 16 rfl (by omega)),
    MachineState.getMem_setMem_ne (e _ 8 rfl (by omega))]

/-- **The saved registers**, read from a memory that agrees with the prologue's on the frame's top `72` bytes. -/
theorem pro_saved {M m0 : MachineState} {top : Word} {regs : Reg → Word} (ht : 72 ≤ top.toNat)
    (hK : ∀ a, top + 0xffffffffffffffb8#64 ≤ a → M.getMem a = (pro m0 top regs).getMem a) :
    M.getMem (top + 0xfffffffffffffff8#64) = regs .x1 ∧ M.getMem (top + 0xfffffffffffffff0#64) = regs .x8 ∧
      M.getMem (top + 0xffffffffffffffe8#64) = regs .x9 ∧ M.getMem (top + 0xffffffffffffffe0#64) = regs .x18 ∧
      M.getMem (top + 0xffffffffffffffd8#64) = regs .x19 ∧ M.getMem (top + 0xffffffffffffffd0#64) = regs .x20 ∧
      M.getMem (top + 0xffffffffffffffc8#64) = regs .x21 ∧ M.getMem (top + 0xffffffffffffffc0#64) = regs .x22 ∧
      M.getMem (top + 0xffffffffffffffb8#64) = regs .x23 := by
  have hle : ∀ (c : Word) (k : Nat), c.toNat + k = 2 ^ 64 → k ≤ 72 → top + 0xffffffffffffffb8#64 ≤ top + c :=
    fun c k hc hk => by rw [BitVec.le_def, toNat_neg (k := 72) rfl ht, toNat_neg hc (by omega)]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hK _ (hle _ 8 rfl (by omega))]; unfold pro; simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
  · rw [hK _ (hle _ 16 rfl (by omega))]; unfold pro; simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
  · rw [hK _ (hle _ 24 rfl (by omega))]; unfold pro; simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
  · rw [hK _ (hle _ 32 rfl (by omega))]; unfold pro; simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
  · rw [hK _ (hle _ 40 rfl (by omega))]; unfold pro; simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
  · rw [hK _ (hle _ 48 rfl (by omega))]; unfold pro; simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
  · rw [hK _ (hle _ 56 rfl (by omega))]; unfold pro; simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
  · rw [hK _ (hle _ 64 rfl (by omega))]; unfold pro; simp (disch := decide) only [gsn, MachineState.getMem_setMem_eq]
  · rw [hK _ (hle _ 72 rfl (by omega))]; unfold pro; simp (disch := decide) only [MachineState.getMem_setMem_eq]

/-- **The frame's top `72` bytes kept by a frame** whose write set lies below them. -/
theorem keep_frame {W : Word → Prop} {M M2 m0 : MachineState} {top : Word} {regs : Reg → Word}
    (hK : ∀ a, top + 0xffffffffffffffb8#64 ≤ a → M.getMem a = (pro m0 top regs).getMem a) (hF : FrameW W M M2)
    (ht : 72 ≤ top.toNat) (hW : ∀ a, W a → a.toNat < top.toNat - 72) :
    ∀ a, top + 0xffffffffffffffb8#64 ≤ a → M2.getMem a = (pro m0 top regs).getMem a := fun a ha => by
  rw [hF a fun h => ?_, hK a ha]
  rw [BitVec.le_def, toNat_neg (k := 72) rfl ht] at ha
  have := hW a h
  omega

/-- **The frame's top `72` bytes kept by a callee** below `sp = top - 96`. -/
theorem keep_below {env : EnvH} {M M2 m0 : MachineState} {top : Word} {regs : Reg → Word} (ht : 96 ≤ top.toNat)
    (hK : ∀ a, top + 0xffffffffffffffb8#64 ≤ a → M.getMem a = (pro m0 top regs).getMem a)
    (hF : ∀ a, ¬ StackW env (top + 0xffffffffffffffa0#64) (fun _ => False) a → M2.getMem a = M.getMem a) :
    ∀ a, top + 0xffffffffffffffb8#64 ≤ a → M2.getMem a = (pro m0 top regs).getMem a := fun a ha => by
  rw [hF a fun h => ?_, hK a ha]
  rw [BitVec.le_def, toNat_neg (k := 72) rfl (by omega)] at ha
  rcases h with h | h
  · rw [toNat_neg (k := 96) rfl ht] at h; omega
  · exact h

/-! ## The value -/

/-- **`eq_eval`'s two slices have one length**, so it does not fail. -/
theorem eqEval_ne_none (s : Word) (pt : List E) (v : Nat) :
    Model.eqEvalRust (Model.selectorPointRust s (pt.length - v)) (pt.drop v) ≠ none := by
  simp [Model.eqEvalRust, Model.selectorPointRust]

/-- **The placement's two words in a window**, from `ReadOk` of an aligned `16` bytes. -/
theorem readOk16 {env : EnvH} {sp a : Word} (h : ReadOk env sp a 16) (ha : a.toNat % 8 = 0) :
    inWindow a 8 = true ∧ inWindow (a + 8#64) 8 = true ∧ a.toNat + 16 ≤ 0xc0000000 := by
  rcases h with h | ⟨h, -⟩
  · exact absurd h (by decide)
  · have e : BitVec.ofNat 64 (a.toNat / 8 * 8) = a := BitVec.eq_of_toNat_eq (by simp; omega)
    rw [e, inWindow_iff] at h
    have e8 : (a + 8#64).toNat = a.toNat + 8 := by rw [BitVec.toNat_add]; simp; omega
    exact ⟨inWindow_iff.2 (by omega), inWindow_iff.2 (by rw [e8]; omega), by omega⟩

/-- `len - variables` as the code computes it. -/
theorem ofNat_sub {a b : Nat} (h : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-! ## Values -/

/-- **The selector point's first `k` coordinates**, as limbs. -/
def sel (s : Word) (k : Nat) : List Limbs := (List.range k).map fun j => Model.limbs (Model.bitE s j)

theorem sel_succ (s : Word) (k : Nat) : sel s (k + 1) = sel s k ++ [Model.limbs (Model.bitE s k)] := by
  rw [sel, List.range_succ, List.map_append]; rfl

theorem sel_len (s : Word) (k : Nat) : (sel s k).length = k := by simp [sel]

theorem sel_eq (s : Word) (d : Nat) : sel s d = (Model.selectorPointRust s d).map Model.limbs := by
  simp [sel, Model.selectorPointRust]

theorem shift_amt (k : Nat) : (BitVec.ofNat 64 k &&& 63#64).toNat = k % 64 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (63#64).toNat = 2 ^ 6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by norm_num)]

/-- Bit `k` of the selector as the code computes it. -/
theorem bit_limbs (n : Word) (k : Nat) :
    Model.limbs (Model.bitE n k) = ((n >>> (BitVec.ofNat 64 k &&& 63#64).toNat) &&& 1#64, 0#64) := by
  rw [Model.bitE, Model.eNew, Model.limbs_ofK, BF64.toBitVec_ofBitVec, shift_amt]

/-- The selector's shift: `index >> (variables & 63)`. -/
theorem and63 (x : Word) : (x &&& 63#64).toNat = x.toNat % 64 := by
  rw [BitVec.toNat_and, show (63#64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem eqAboveP_pos {d : Nat} (h : 0 < d) : eqAboveP d = alignSize (16 * d) := by
  unfold eqAboveP; split_ifs <;> first | omega | rfl

/-- **No `Room` for `2^59` coordinates or more**, at a heap ending below `2^31`. -/
theorem not_room {ae : AllocEnv} {τ d : Nat} (ht : ae.top ≤ 0x78000000) (h : 2 ^ 59 ≤ d) :
    ¬ Room ae τ (eqAboveP d) := by
  unfold Room eqAboveP
  have := le_alignSize (GenF.Layouts.E.byteSize * d)
  simp only [GenF.Layouts.E.byteSize] at this ⊢
  split_ifs <;> omega

/-- **One coordinate written** at `w1`, `w2`: `BufAt.push` with the high limb's address given apart. -/
theorem bufAt_push2 {M : MachineState} {P : Nat} {l : List Limbs} (h : BufAt M P l) {w1 w2 : Word} {e : Limbs}
    (hP : P + 16 * l.length + 16 < 2 ^ 64) (h1 : w1.toNat = P + 16 * l.length)
    (h2 : w2.toNat = P + 16 * l.length + 8) : BufAt ((M.setMem w1 e.1).setMem w2 e.2) P (l ++ [e]) := by
  have : w2 = w1 + 8#64 := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, h1, h2]; simp; omega)
  subst this
  exact h.push hP h1

/-! ## The slices `eq_eval` reads -/

/-- **A slice kept by a frame** that writes none of its bytes, for a callee with a stack pointer no higher. -/
theorem eslice_frame {env : EnvH} {sp sp' ptr len : Word} {xs : List E} {m M : MachineState} {W : Word → Prop}
    (h : ESliceH env sp ptr len xs m) (hF : FrameW W m M)
    (hW : ∀ a : Word, ptr.toNat ≤ a.toNat → a.toNat < ptr.toNat + 16 * xs.length → ¬ W a)
    (hsp : sp'.toNat ≤ sp.toNat) : ESliceH env sp' ptr len xs M := by
  have hb := h.bound
  refine ⟨h.1, ⟨h.2.1.1, fun k hk => ?_⟩, ?_⟩
  · simp only [List.length_map] at hk
    have hk' : k < xs.length := hk
    obtain ⟨h0, h1⟩ := h.2.1.2 k (by simpa using hk)
    have e0 := h.toNat_elem hk' 0 (by omega)
    have e8 := h.toNat_elem hk' 8 le_rfl
    refine ⟨?_, ?_⟩
    · rw [hF _ (hW _ (by simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c0] at e0 ⊢; omega)
        (by simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c0] at e0 ⊢; omega))]; exact h0
    · rw [hF _ (hW _ (by simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c1] at e8 ⊢; omega)
        (by simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c1] at e8 ⊢; omega))]; exact h1
  · rcases h.2.2 with h0 | ⟨ha, hw, hs⟩
    · exact .inl h0
    · exact .inr ⟨ha, hw, by omega⟩

/-- **The point's suffix from `variables`**, as the code passes it: the pointer `ptr + (variables << 4)`, the length
`len - variables`, for a callee with a stack pointer no higher. -/
theorem eslice_drop {env : EnvH} {sp sp' ptr : Word} {xs : List E} {m : MachineState} {v : Nat}
    (h : ESliceH env sp ptr (BitVec.ofNat 64 xs.length) xs m) (hv : v ≤ xs.length) (hsp : sp'.toNat ≤ sp.toNat) :
    ESliceH env sp' (ptr + BitVec.ofNat 64 v <<< 4) (BitVec.ofNat 64 (xs.length - v)) (xs.drop v) m := by
  have hb := h.bound
  have ep : (ptr + BitVec.ofNat 64 v <<< 4).toNat = ptr.toNat + 16 * v := by
    have : (BitVec.ofNat 64 v).toNat = v := by rw [BitVec.toNat_ofNat]; omega
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, this]; omega
  refine ⟨by rw [List.length_drop], ⟨by simp only [List.length_map, List.length_drop, GenF.Layouts.E.byteSize]; omega,
    fun k hk => ?_⟩, ?_⟩
  · simp only [List.length_map, List.length_drop] at hk
    have hk' : v + k < xs.length := by omega
    have e : ptr + BitVec.ofNat 64 v <<< 4 + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k) =
        ptr + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * (v + k)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, ep, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp only [GenF.Layouts.E.byteSize]; omega
    rw [e]
    have := h.2.1.2 (v + k) (by simpa using hk')
    simpa [List.getElem_drop] using this
  · rcases h.2.2 with h0 | ⟨ha, hw, hs⟩
    · exact .inl (by simp [h0])
    · simp only [GenF.Layouts.E.byteSize] at hw hs ⊢
      refine .inr ⟨by rw [ep]; omega, ?_, ?_⟩
      · rw [inWindow_iff, ep, List.length_drop]
        have := inWindow_iff.1 hw
        omega
      · rw [ep, List.length_drop]; omega

/-- **The selector point in its block** at `P`, in the heap below the stack. -/
theorem eslice_sel {env : EnvH} {sp : Word} {M : MachineState} {P d : Nat} {s : Word} (hb : BufAt M P (sel s d))
    (hal : P % 8 = 0) (hlo : 0x10000000 ≤ P) (hhi : P + 16 * d ≤ 0x78000000) (hst : P + 16 * d ≤ env.stackLimit.toNat) :
    ESliceH env sp (BitVec.ofNat 64 P) (BitVec.ofNat 64 d) (Model.selectorPointRust s d) M := by
  have eP : (BitVec.ofNat 64 P).toNat = P := by rw [BitVec.toNat_ofNat]; omega
  have hl : (Model.selectorPointRust s d).length = d := by simp [Model.selectorPointRust]
  refine ⟨by rw [hl], ⟨by rw [List.length_map, hl, eP]; simp only [GenF.Layouts.E.byteSize]; omega,
    fun k hk => ?_⟩, .inr ⟨by rw [eP]; exact hal, ?_, .inl ?_⟩⟩
  · have := hb k (by rw [sel_len]; simpa [hl] using hk)
    simpa only [sel_eq] using this
  · rw [inWindow_iff, eP, hl]; simp only [GenF.Layouts.E.byteSize]; omega
  · rw [eP, hl]; simp only [GenF.Layouts.E.byteSize]; omega

/-- **The placement kept by a frame** that writes neither of its words. -/
theorem placement_frame {M M' : MachineState} {a : Word} {pl : Model.PlacementRust} {W : Word → Prop}
    (h : PlacementAtH M a pl) (hF : FrameW W M M') (h0 : ¬ W (a + BitVec.ofNat 64 GenF.Layouts.Placement.variables))
    (h8 : ¬ W (a + BitVec.ofNat 64 GenF.Layouts.Placement.index)) : PlacementAtH M' a pl :=
  ⟨h.1, by rw [hF _ h0]; exact h.2.1, by rw [hF _ h8]; exact h.2.2⟩

/-! ## The states -/

/-- **The callee-saved registers the code never writes**, `s8` to `s11`, as at the entry. -/
def Sv (regs R : Reg → Word) : Prop :=
  R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27

/-- **Every state after the prologue**: `sp`, `variables` in `s1`, `index` in `s5`, the allocator's static in `s3`,
`s8` to `s11` as at the entry; the saved words, the frame since the entry, the static data, the code. -/
def St (env : EnvH) (L : Link) (top : Word) (live : List Hole) (pl : Model.PlacementRust) (regs : Reg → Word)
    (m0 : MachineState) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 0xffffffffffffffa0#64 ∧ R .x9 = BitVec.ofNat 64 pl.variableCount ∧ R .x21 = pl.index ∧
    R .x19 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo ∧ Sv regs R ∧
    (∀ a, top + 0xffffffffffffffb8#64 ≤ a → M.getMem a = (pro m0 top regs).getMem a) ∧
    FrameW (HeapW env live [] (fun _ _ _ => False) regs m0) m0 M ∧ env.Static M ∧ M.code = m0.code

/-- **What the loop body writes**: the callees' stacks below `sp`, and the block. -/
def LocW (env : EnvH) (top : Word) (P A : Nat) (a : Word) : Prop :=
  (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 96) ∨ (P ≤ a.toNat ∧ a.toNat < P + A)

/-- **`St` and the block kept by writes in `LocW`.** -/
theorem St.keep {env : EnvH} {L : Link} {top : Word} {live : List Hole} {τ : Nat} {pl : Model.PlacementRust}
    {regs : Reg → Word} {m0 : MachineState} {P A : Nat} {R R' : Reg → Word} {M M' : MachineState}
    {W : Word → Prop} (hS : St env L top live pl regs m0 R M) (hB : Bk env live P A) (hH : Hp env live τ P A M)
    (hroom : env.stackLimit.toNat + 96 ≤ top.toNat) (hr2 : regs .x2 = top) (hF : FrameW W M M')
    (hWL : ∀ a, W a → LocW env top P A a) (hc : M'.code = M.code) (hs : env.Static M')
    (h2 : R' .x2 = top + 0xffffffffffffffa0#64) (h9 : R' .x9 = BitVec.ofNat 64 pl.variableCount)
    (h21 : R' .x21 = pl.index) (h19 : R' .x19 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (hsv : Sv regs R') :
    St env L top live pl regs m0 R' M' ∧ Hp env live τ P A M' := by
  obtain ⟨-, -, -, -, -, hkeep, hF0, -, hc0⟩ := hS
  obtain ⟨g, hA, hhi⟩ := hH
  obtain ⟨hB0, hB1, -, -⟩ := id hB
  have hlay := env.layout
  have hss := env.stat_le_stack
  have hok := env.alloc_ok.2.2.1
  refine ⟨⟨h2, h9, h21, h19, hsv, fun a ha => ?_, ?_, hs, hc.trans hc0⟩, g, ?_, hhi⟩
  · rw [hF a fun hx => ?_]
    · exact hkeep a ha
    · rw [BitVec.le_def, BitVec.toNat_add] at ha
      have : (0xffffffffffffffb8#64 : Word).toNat = 2 ^ 64 - 72 := rfl
      rcases hWL a hx with h | h <;> omega
  · refine FrameW.trans hF0 hF fun a hx => ?_
    rcases hWL a hx with h | h
    · exact HeapW.stack (by omega) (by rw [hr2]; omega)
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, blk_not_prot hB ⟨g, hA, hhi⟩ h.1 h.2⟩))
  · refine allocAt_keep' hA hF fun a hx => ?_
    rcases hWL a hx with h | h
    · exact ⟨by omega, fun h' hh hm => by have := hole_free hA.1 hh hm; omega⟩
    · exact ⟨by omega, blk_not_hole hA h.1 h.2⟩

/-- **A callee's stack writes below `sp = top - 96`** stay in the contract's write set. -/
theorem frame_stack {env : EnvH} {top : Word} {live : List Hole} {regs : Reg → Word} {m0 M M' : MachineState}
    (hF0 : FrameW (HeapW env live [] (fun _ _ _ => False) regs m0) m0 M)
    (hF : FrameW (StackW env (top + 0xffffffffffffffa0#64) fun _ => False) M M') (ht : 96 ≤ top.toNat)
    (hr2 : regs .x2 = top) : FrameW (HeapW env live [] (fun _ _ _ => False) regs m0) m0 M' :=
  FrameW.trans hF0 hF fun a hx => by
    rcases hx with h | h
    · rw [toNat_neg (k := 96) rfl ht] at h
      exact HeapW.stack h.1 (by rw [hr2]; omega)
    · exact h.elim

/-- **A word the caller keeps** is outside the contract's write set. -/
theorem kept_not {env : EnvH} {live : List Hole} {regs : Reg → Word} {m0 : MachineState} {a : Word} {n : Nat}
    (h : KeptH env live [] (regs .x2) a n) :
    ∀ x : Word, a.toNat ≤ x.toNat → x.toNat < a.toNat + n → ¬ HeapW env live [] (fun _ _ _ => False) regs m0 x :=
  h

/-- **The placement's words**, kept by the caller, kept in a memory framed by the contract's write set. -/
theorem placement_keep {env : EnvH} {live : List Hole} {regs : Reg → Word} {m0 M : MachineState}
    {pl : Model.PlacementRust} (h : PlacementAtH m0 (regs .x10) pl) (hrd : ReadOk env (regs .x2) (regs .x10) 16)
    (ha8 : (regs .x10).toNat % 8 = 0) (hkp : KeptH env live [] (regs .x2) (regs .x10) 16)
    (hF : FrameW (HeapW env live [] (fun _ _ _ => False) regs m0) m0 M) : PlacementAtH M (regs .x10) pl := by
  obtain ⟨-, -, hwt⟩ := readOk16 hrd ha8
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := by rw [BitVec.toNat_add]; simp; omega
  refine placement_frame h hF (kept_not hkp _ (by simp) (by simp)) (kept_not hkp _ ?_ ?_)
  · show (regs .x10).toNat ≤ (regs .x10 + 8#64).toNat
    omega
  · show (regs .x10 + 8#64).toNat < _
    omega

/-- **Label 51, the selector loop's head**, `k` coordinates written (`k < d`): `d` in `s0` and `s4`, the block in `s2`,
the point in `a1`, `a2`, `index >> variables` in `a0`, `k` in `a4`, the next coordinate's high limb's address in `a3`;
the block with the selector point's first `k` coordinates. -/
def I51 (env : EnvH) (L : Link) (top : Word) (live : List Hole) (τ : Nat) (pl : Model.PlacementRust) (pt : List E)
    (regs : Reg → Word) (m0 : MachineState) (P k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  k < pt.length - pl.variableCount ∧ pt.length - pl.variableCount < 2 ^ 59 ∧
    Bk env live P (alignSize (16 * (pt.length - pl.variableCount))) ∧
    Hp env live τ P (alignSize (16 * (pt.length - pl.variableCount))) M ∧ St env L top live pl regs m0 R M ∧
    R .x8 = BitVec.ofNat 64 (pt.length - pl.variableCount) ∧ R .x20 = BitVec.ofNat 64 (pt.length - pl.variableCount) ∧
    R .x18 = BitVec.ofNat 64 P ∧ R .x11 = regs .x11 ∧ R .x12 = regs .x12 ∧
    R .x10 = pl.index >>> (pl.variableCount % 64) ∧ R .x14 = BitVec.ofNat 64 k ∧
    R .x13 = BitVec.ofNat 64 (P + 16 * k + 8) ∧ BufAt M P (sel (pl.index >>> (pl.variableCount % 64)) k)

/-- **Label 59 with the block**: `I51`'s registers but the loop's, the whole selector point in the block. -/
def I59b (env : EnvH) (L : Link) (top : Word) (live : List Hole) (τ : Nat) (pl : Model.PlacementRust) (pt : List E)
    (regs : Reg → Word) (m0 : MachineState) (P : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  0 < pt.length - pl.variableCount ∧ pt.length - pl.variableCount < 2 ^ 59 ∧
    Bk env live P (alignSize (16 * (pt.length - pl.variableCount))) ∧
    Hp env live τ P (alignSize (16 * (pt.length - pl.variableCount))) M ∧ St env L top live pl regs m0 R M ∧
    R .x8 = BitVec.ofNat 64 (pt.length - pl.variableCount) ∧ R .x20 = BitVec.ofNat 64 (pt.length - pl.variableCount) ∧
    R .x18 = BitVec.ofNat 64 P ∧ R .x11 = regs .x11 ∧ R .x12 = regs .x12 ∧
    BufAt M P (sel (pl.index >>> (pl.variableCount % 64)) (pt.length - pl.variableCount))

/-- **Label 67, after `eq_eval`**, with the block: `d` in `s0` and `s4`, the block in `s2`, `eq_eval`'s value, which is
`Model.PlacementRust.eqAbove`'s, in `a0`, `a1`. -/
def I67 (env : EnvH) (L : Link) (top : Word) (live : List Hole) (τ : Nat) (pl : Model.PlacementRust) (pt : List E)
    (regs : Reg → Word) (m0 : MachineState) (P : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  0 < pt.length - pl.variableCount ∧ pt.length - pl.variableCount < 2 ^ 59 ∧
    Bk env live P (alignSize (16 * (pt.length - pl.variableCount))) ∧
    Hp env live τ P (alignSize (16 * (pt.length - pl.variableCount))) M ∧ St env L top live pl regs m0 R M ∧
    R .x8 = BitVec.ofNat 64 (pt.length - pl.variableCount) ∧ R .x20 = BitVec.ofNat 64 (pt.length - pl.variableCount) ∧
    R .x18 = BitVec.ofNat 64 P ∧
    ∃ v, pl.eqAbove pt = some v ∧ R .x10 = (Model.limbs v).1 ∧ R .x11 = (Model.limbs v).2

/-- **Label 59 without a block** (`d = 0`): `0` in `s0` and `s4`, the dangling pointer `8` in `s2`, the point in `a1`,
`a2`; the ghost allocator as at the entry. -/
def I59z (env : EnvH) (L : Link) (top : Word) (live : List Hole) (τ : Nat) (pl : Model.PlacementRust) (pt : List E)
    (regs : Reg → Word) (m0 : MachineState) (R : Reg → Word) (M : MachineState) : Prop :=
  pt.length - pl.variableCount = 0 ∧ (∃ g, AllocAt env.alloc M g live ∧ g.list.hi ≤ τ) ∧
    St env L top live pl regs m0 R M ∧ R .x8 = 0#64 ∧ R .x20 = 0#64 ∧ R .x18 = 8#64 ∧ R .x11 = regs .x11 ∧
    R .x12 = regs .x12

end Rv64mc.ProofF.Multilinear.EqAbove
