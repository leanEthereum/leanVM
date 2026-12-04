/-
  Rv64mcFaithful.ProofF.Multilinear.EqKernel.Common

  **What `eq_kernel`'s parts share**: the entry's facts, the frame's offsets as numbers, a frame access's side goals
  (`fr_side`), the Model's buffer lengths, steps and last state (`outAt_length`, `stepAt_succ`, `outAt_full`), a
  list in memory kept (`elistAtH_keep`), and the result's `Vec` from its header and elements (`evec_of`).

  ## Main results

  * `Entry.x1`, `Entry.x2`, `Entry.pre`, `Entry.n_lt`, `sp_add_frame`, `fr_toNat`, `top_ge`
  * `outAt_length`, `outAt_full`, `stepAt_len`, `stepAt_succ`, `stepAt_last`, `elistAtH_keep`, `evec_of`
-/

import Rv64mcFaithful.ProofF.Multilinear.EqKernel.Parts
import Rv64mcFaithful.ProofF.Heap.Step
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Multilinear.EqKernel

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (EqKernelPre EListAtH)

variable {X : Ctx} {need : Nat} {ret : Word}

/-! ## The entry -/

theorem Entry.x1 (hE : Entry X need ret) : X.regs .x1 = ret := hE.1.1.1

theorem Entry.x2 (hE : Entry X need ret) : X.regs .x2 = X.top := hE.1.1.2

theorem Entry.pre (hE : Entry X need ret) : EqKernelPre X.env X.pt X.live [] X.τ X.regs X.m := hE.1.2.2.2.1.1

theorem Entry.n_lt (hE : Entry X need ret) : X.n < 64 := hE.pre.2.2.2.2.2

/-! ## The frame -/

/-- The frame's top: `sp + 0x220`. -/
theorem sp_add_frame : X.sp + 544#64 = X.top := by
  rw [Ctx.sp, BitVec.add_assoc, show (0xfffffffffffffde0#64 + 544#64 : Word) = 0#64 from rfl, BitVec.add_zero]

theorem sp_toNat (h : 0x220 ≤ X.top.toNat) : X.sp.toNat = X.top.toNat - 0x220 :=
  Rv64mc.ProofF.Heap.toNat_neg rfl h

theorem fr_toNat {o : Nat} (h : 0x220 ≤ X.top.toNat) (ho : o < 0x220) :
    (X.sp + BitVec.ofNat 64 o).toNat = X.top.toNat - 0x220 + o := by
  have := X.top.isLt
  rw [BitVec.toNat_add, sp_toNat h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The frame's room: `0x220 ≤ top`. -/
theorem top_ge {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Multilinear.EqKernel.Link}
    {nN nM : Nat} (F : Fx env p i L nN nM X.top X.m) : 0x220 ≤ X.top.toNat := by
  have := F.roomD; omega

/-- A frame access's side goals: its window, its alignment, no code at a store. -/
macro "fr_side" htop:term:max hwin:term:max hcode:term:max : tactic => `(tactic| first
  | (rw [inWindow_iff, fr_toNat $htop (by norm_num)]; omega)
  | (rw [fr_toNat $htop (by norm_num)]; omega)
  | exact (WindowsH.after $hwin (by
        first | (simp only [MachineState.code_setMem]; exact $hcode) | exact $hcode)).noCodeAt
      (by rw [inWindow_iff, fr_toNat $htop (by norm_num)]; omega) (by decide))

/-! ## The Model's buffers -/

theorem foldl_length {α β : Type} (f : List β → α → List β) (hf : ∀ o a, (f o a).length = o.length) (l : List α)
    (o : List β) : (l.foldl f o).length = o.length := by
  induction l generalizing o with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih, hf]

theorem pass_length (r : E) (k : Nat) (out : List E) : (Model.eqKernelPass r k out).length = out.length :=
  foldl_length _ (fun _ _ => by simp [Model.eqKernelStep]) _ _

theorem outAt_length (pt : List E) (k : Nat) : (outAt pt k).length = 2 ^ (pt.length % 64) := by
  unfold outAt init
  rw [foldl_length _ (fun _ _ => pass_length ..), List.length_set, List.length_replicate]

/-- After every pass, the Model's result. -/
theorem outAt_full (pt : List E) : outAt pt pt.length = Model.eqKernelRust pt := by
  unfold outAt init Model.eqKernelRust
  rw [List.take_of_length_le (by simp)]

theorem stepAt_len (pt : List E) (k j : Nat) : (stepAt pt k j).length = 2 ^ (pt.length % 64) := by
  unfold stepAt
  rw [foldl_length _ (fun _ _ => by simp [Model.eqKernelStep]), outAt_length]

theorem stepAt_succ (pt : List E) (k j : Nat) :
    stepAt pt k (j + 1) = Model.eqKernelStep (Model.Scaler.new (pt.getD k 0) (2 ^ k)) (2 ^ k) (stepAt pt k j) j := by
  unfold stepAt
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **The pass's last step** gives the buffer after the pass. -/
theorem stepAt_last (pt : List E) {k : Nat} (hk : k < pt.length) : stepAt pt k (2 ^ k) = outAt pt (k + 1) := by
  unfold stepAt outAt
  rw [List.take_add_one, List.foldl_append, List.getElem?_zipIdx, List.getElem?_eq_getElem hk]
  simp only [Option.map_some, Option.toList_some, List.foldl_cons, List.foldl_nil, Model.eqKernelPass, Nat.zero_add,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

/-- A list of `E` limbs read back where nothing in its bytes changed. -/
theorem elistAtH_keep {M M' : MachineState} {p : Word} {xs : List (Word × Word)} (h : EListAtH M p xs)
    (hk : ∀ a : Word, p.toNat ≤ a.toNat → a.toNat < p.toNat + 16 * xs.length → M'.getMem a = M.getMem a) :
    EListAtH M' p xs := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  refine ⟨h.1, fun k hk' => ?_⟩
  obtain ⟨e0, e1⟩ := h.2 k hk'
  have h1 := h.1
  simp only [EAtH, GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, GenF.Layouts.E.c1, h64] at h1 e0 e1 ⊢
  refine ⟨(hk _ ?_ ?_).trans e0, (hk _ ?_ ?_).trans e1⟩ <;>
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h64] <;> omega

/-- **The result's `Vec`** from its header and its elements: one buffer `bO` of `alignSize (16 N)` bytes. -/
theorem evec_of {M : MachineState} {a : Word} {bO : Hole} {es : List (Word × Word)} {N : Nat}
    (hc : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 N)
    (hp : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = pw bO)
    (hl : M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len) = BitVec.ofNat 64 N)
    (hN : es.length = N) (h0 : 0 < N) (hb : bO.addr < 2 ^ 64)
    (hsz : bO.size = alignSize (GenF.Layouts.E.byteSize * N)) (he : EListAtH M (pw bO) es) :
    EVecAtH M a es [bO] := by
  have hpw : (pw bO).toNat = bO.addr := by unfold pw; rw [BitVec.toNat_ofNat]; omega
  obtain ⟨hlt, hel⟩ := he
  have h16 : GenF.Layouts.E.byteSize = 16 := rfl
  rw [h16, hN] at hlt
  refine ⟨N, pw bO, [bO], List.replicate N [], hc, hp, by rw [hN]; exact hl, hN.le, by omega,
    by rw [h16]; exact hlt, .inr ⟨by rw [h16]; omega, bO, rfl, hpw.symm, hsz⟩,
    by rw [List.length_replicate, hN], fun k h _ => ⟨hel k h, List.getElem_replicate ..⟩, ?_⟩
  rw [List.flatten_replicate_nil, List.append_nil]

end Rv64mc.ProofF.Multilinear.EqKernel
