/-
  Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.Common

  **What `multilinear_eval::<E>`'s parts share**: the entry's facts, the frame's offsets as numbers and a frame
  access's side goals (`fr_side`).

  ## Main results

  * `Entry.x1`, `Entry.x2`, `Entry.pre`, `sp_add_frame`, `fr_toNat`, `top_ge`
  * `stepAt_length`, `curAt_length`, `curAt_succ`, `mle_full`
  * `elist_frame`, `Fr.keep`, `In.keep`, `slot_at`, `slot_not_wr`
-/

import Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.Parts
import Rv64mcFaithful.ProofF.Multilinear.ExtendClaims.Keep
import Rv64mcFaithful.ProofF.Shared.Lemmas.Block
import Rv64mcFaithful.ProofF.Heap.Step
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Multilinear.MultilinearEvalE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (MultilinearEvalEPre EListAtH)

variable {X : Ctx} {need : Nat} {ret : Word}

/-! ## The entry -/

theorem Entry.x1 (hE : Entry X need ret) : X.regs .x1 = ret := hE.1.1.1

theorem Entry.x2 (hE : Entry X need ret) : X.regs .x2 = X.top := hE.1.1.2

theorem Entry.pre (hE : Entry X need ret) : MultilinearEvalEPre X.env X.mle X.pt X.live X.τ X.regs X.m :=
  hE.1.2.2.2.1.1.2

theorem Entry.heap (hE : Entry X need ret) : HeapPre X.env.alloc X.live [] X.τ X.m := hE.1.2.2.2.1.2

/-! ## The frame -/

/-- The frame's top: `sp + 0x260`. -/
theorem sp_add_frame : X.sp + 608#64 = X.top := by
  rw [Ctx.sp, BitVec.add_assoc, show (0xfffffffffffffda0#64 + 608#64 : Word) = 0#64 from rfl, BitVec.add_zero]

theorem sp_toNat (h : 0x260 ≤ X.top.toNat) : X.sp.toNat = X.top.toNat - 0x260 :=
  Rv64mc.ProofF.Heap.toNat_neg rfl h

theorem fr_toNat {o : Nat} (h : 0x260 ≤ X.top.toNat) (ho : o < 0x260) :
    (X.sp + BitVec.ofNat 64 o).toNat = X.top.toNat - 0x260 + o := by
  have := X.top.isLt
  rw [BitVec.toNat_add, sp_toNat h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The frame's room: `0x260 ≤ top`. -/
theorem top_ge {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Multilinear.MultilinearEvalE.Link}
    {nN nM : Nat} (F : Fx env p i L nN nM X.top X.m) : 0x260 ≤ X.top.toNat := by
  have := F.roomD; omega

/-- A frame access's side goals: its window, its alignment, no code at a store. -/
macro "fr_side" htop:term:max hwin:term:max hcode:term:max : tactic => `(tactic| first
  | (rw [inWindow_iff, fr_toNat $htop (by norm_num)]; omega)
  | (rw [fr_toNat $htop (by norm_num)]; omega)
  | (rw [inWindow_iff, sp_toNat $htop]; omega)
  | (rw [sp_toNat $htop]; omega)
  | exact (WindowsH.after $hwin (by
        first | (simp only [MachineState.code_setMem]; exact $hcode) | exact $hcode)).noCodeAt
      (by rw [inWindow_iff, fr_toNat $htop (by norm_num)]; omega) (by decide))

/-! ## Frames -/

/-- **An `EListAtH` kept** by a frame missing its bytes. -/
theorem elist_frame {W : Word → Prop} {M M' : MachineState} {p : Word} {xs : List (Word × Word)}
    (h : EListAtH M p xs) (hf : FrameW W M M')
    (hw : ∀ a : Word, p.toNat ≤ a.toNat → a.toNat < p.toNat + 16 * xs.length → ¬ W a) : EListAtH M' p xs := by
  have h1 := h.1
  simp only [GenF.Layouts.E.byteSize] at h1
  refine ⟨h.1, fun k hk => ?_⟩
  obtain ⟨e0, e1⟩ := h.2 k hk
  simp only [GenF.Layouts.E.byteSize] at e0 e1 ⊢
  refine ⟨(hf _ (hw _ ?_ ?_)).trans e0, (hf _ (hw _ ?_ ?_)).trans e1⟩ <;>
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, GenF.Layouts.E.c0, GenF.Layouts.E.c1] <;> omega

/-- **The frame kept**: the saves read as before, a frame within the entry's write set. -/
theorem Fr.keep {W : Word → Prop} {r r' : Reg → Word} {M M' : MachineState} (hFr : Fr X r M)
    (hf : FrameW W M M') (hW : ∀ a, W a → X.Wr a)
    (hk : ∀ o, 0x1f8 ≤ o → o < 0x260 → M'.getMem (X.at_ o) = M.getMem (X.at_ o)) (h2 : r' .x2 = X.sp)
    (hst : X.env.Static M') (hcd : M'.code = X.m.code) : Fr X r' M' := by
  obtain ⟨-, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, hFW, -, -⟩ := hFr
  exact ⟨h2, (hk 0x258 (by omega) (by omega)).trans s1, (hk 0x250 (by omega) (by omega)).trans s2,
    (hk 0x248 (by omega) (by omega)).trans s3, (hk 0x240 (by omega) (by omega)).trans s4,
    (hk 0x238 (by omega) (by omega)).trans s5, (hk 0x230 (by omega) (by omega)).trans s6,
    (hk 0x228 (by omega) (by omega)).trans s7, (hk 0x220 (by omega) (by omega)).trans s8,
    (hk 0x218 (by omega) (by omega)).trans s9, (hk 0x210 (by omega) (by omega)).trans s10,
    (hk 0x208 (by omega) (by omega)).trans s11, (hk 0x200 (by omega) (by omega)).trans s12,
    (hk 0x1f8 (by omega) (by omega)).trans s13, FrameW.trans hFW hf hW, hst, hcd⟩

/-- **The slices kept** by a frame within the entry's write set: they are `KeptH` and apart from the slot. -/
theorem In.keep {W : Word → Prop} {M M' : MachineState} (hE : Entry X need ret) (hIn : In X M)
    (hf : FrameW W M M') (hW : ∀ a, W a → X.Wr a) : In X M' := by
  obtain ⟨-, -, hK1, -, hK2, hap1, hap2⟩ := hE.pre
  have hx2 := hE.x2
  have hb1 := Contracts.ESliceH.bound hIn.1
  have hb2 := Contracts.ESliceH.bound hIn.2
  simp only [GenF.Layouts.E.byteSize, GenF.Layouts.ResultE.byteSize] at hap1 hap2 hb1 hb2 hK1 hK2
  refine ⟨ExtendClaims.eslice_congr hIn.1 fun y h1 h3 => hf y fun hw => ?_,
    ExtendClaims.eslice_congr hIn.2 fun y h1 h3 => hf y fun hw => ?_⟩
  · have hw' := hW y hw
    unfold Ctx.Wr HeapW MayWriteH SlotOut at hw'
    rcases hw' with h | h | h | h
    · exact hK1 y h1 h3 (.inl h)
    · simp only [GenF.Layouts.ResultE.byteSize] at h
      rcases hap1 with e | e | e
      · simp [e] at h3; omega
      · omega
      · omega
    · exact hK1 y h1 h3 (.inr (.inr (.inl h)))
    · exact hK1 y h1 h3 (.inr (.inr (.inr h)))
  · have hw' := hW y hw
    unfold Ctx.Wr HeapW MayWriteH SlotOut at hw'
    rcases hw' with h | h | h | h
    · exact hK2 y h1 h3 (.inl h)
    · simp only [GenF.Layouts.ResultE.byteSize] at h
      rcases hap2 with e | e | e
      · simp [e] at h3; omega
      · omega
      · omega
    · exact hK2 y h1 h3 (.inr (.inr (.inl h)))
    · exact hK2 y h1 h3 (.inr (.inr (.inr h)))

/-- **The slot's words**: 8-aligned, in a window, each in the caller's stack at or above the entry's `sp` or inside
a block in use at the entry, in the heap. -/
theorem slot_at (hE : Entry X need ret) {M : MachineState} {g : LHeap} {lv : List Hole}
    (hA : AllocAt X.env.alloc M g lv) (hlv : ∀ b ∈ X.live, b ∈ lv) :
    (X.regs .x10).toNat % 8 = 0 ∧ inWindow (X.regs .x10) 24 = true ∧ (X.regs .x10).toNat + 24 ≤ 0xc0000000 ∧
      ∀ y : Word, (X.regs .x10).toNat ≤ y.toNat → y.toNat < (X.regs .x10).toNat + 24 →
        X.top.toNat ≤ y.toNat ∨ (X.env.alloc.bottom ≤ y.toNat ∧ y.toNat < X.env.alloc.top ∧
          ∃ b ∈ X.live, b.Mem y.toNat) := by
  obtain ⟨⟨hs8, hs1, hs2⟩, -⟩ := hE.pre
  rw [hE.x2] at hs2
  have hw := inWindow_iff.1 hs1
  simp only [GenF.Layouts.ResultE.byteSize] at hs1 hs2 hw
  refine ⟨hs8, hs1, by omega, fun y h1 h3 => ?_⟩
  rcases hs2 with ⟨e1, -⟩ | ⟨b, hb, -, e1, e3⟩
  · exact .inl (by omega)
  · obtain ⟨b1, b2, -⟩ := allocAt_block hA (hlv b hb)
    simp only [Hole.stop] at e3
    exact .inr ⟨by omega, by omega, b, hb, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **A slot word is not written** by a callee entered below the frame that owns no block of `live`. -/
theorem slot_not_wr (hW : WindowsH X.env X.top X.m)
    (hsl : X.env.stackLimit.toNat ≤ X.top.toNat) {own : List Hole} (hown : ∀ b ∈ X.live, b ∉ own) {y : Word}
    (hy : X.top.toNat ≤ y.toNat ∨ (X.env.alloc.bottom ≤ y.toNat ∧ y.toNat < X.env.alloc.top ∧
      ∃ b ∈ X.live, b.Mem y.toNat)) :
    ¬ MayWriteH X.env.stackLimit X.env.alloc X.live own X.top (fun _ => False) y := by
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env hW
  rintro (h | h | h | ⟨h1, h2, h3⟩)
  · rcases hy with hy | hy <;> omega
  · exact h
  · rcases hy with hy | hy <;> omega
  · rcases hy with hy | ⟨-, -, b, hb, hm⟩
    · omega
    · exact h3 ⟨b, hb, hown b hb, hm⟩

/-! ## The Model's states -/

theorem foldl_length {α β : Type} (f : List β → α → List β) (hf : ∀ o a, (f o a).length = o.length)
    (l : List α) (o : List β) : (l.foldl f o).length = o.length := by
  induction l generalizing o with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih, hf]

theorem stepAt_length (mle pt : List E) (k i : Nat) : (stepAt mle pt k i).length = (curAt mle pt k).length :=
  foldl_length _ (fun _ _ => by simp [Model.mleStep]) _ _

/-- **Pass `k + 1`'s copy**: pass `k`'s after its `half` steps, truncated to `half`. -/
theorem curAt_succ (mle pt : List E) {k : Nat} (hk : k < pt.length) :
    curAt mle pt (k + 1) = (stepAt mle pt k ((curAt mle pt k).length / 2)).take ((curAt mle pt k).length / 2) := by
  unfold curAt stepAt
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.foldl_append, List.foldl_cons,
    List.foldl_nil, List.getD_eq_getElem _ _ hk]
  rfl

theorem curAt_length {X : Ctx} (hS : Sz X) {k : Nat} (hk : k ≤ X.n) :
    (curAt X.mle X.pt k).length = 2 ^ (X.n - k) := by
  induction k with
  | zero => simp only [curAt, List.take_zero, List.foldl_nil, Nat.sub_zero]; exact hS.2
  | succ k ih =>
    rw [curAt_succ _ _ (show k < X.pt.length by unfold Ctx.n at hk; omega), List.length_take, stepAt_length,
      ih (by omega), show X.n - k = X.n - (k + 1) + 1 by omega, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
    omega

/-- **The Model's result** after every pass. -/
theorem mle_full {X : Ctx} (hS : Sz X) :
    Model.multilinearEvalRust X.mle X.pt = some ((curAt X.mle X.pt X.n).getD 0 0) := by
  unfold Model.multilinearEvalRust curAt Ctx.n
  rw [List.take_of_length_le le_rfl]
  split_ifs with h
  · rfl
  · exact absurd hS h

end Rv64mc.ProofF.Multilinear.MultilinearEvalE
