/-
  Rv64mcFaithful.ProofF.RingSwitch2.N

  **Part N of `ring_switch`** (`Defs.lean`'s map, labels 2339 to 2419): one step of the target's loop over `p` in
  `(0..8).rev()`. The target's limbs are stored at `0x1a0`, `0x1a8`; `z` is raised by `frobenius_8(z, 1)`;
  `poly_eval(images, z)` (the images' block as an `ESliceH`), then `frobenius_8(·, p)`; `f[p]` times it by three
  `clmul` calls with `reduce` inlined (Karatsuba, closed by `eMul_eq_halves'`, `field_norm`, `ac_rfl`), added to the
  target; on to `TgtAt (q + 1)` or, after `p = 0`, `TgtDone`. Two executor runs, stopped before the second
  `frobenius_8` (a callee's contract is instantiated once per run), `f[p]`'s limbs renamed between them.

  ## Main definitions

  * `N.NW`: part N's writes

  ## Main results

  * `N.n_keep`, `N.n_slice`: what the writes keep, the images as `poly_eval`'s slice
  * `N.tgt_step`, `N.limbs_fma`: the step's values as the code computes them
  * `partN`: `TgtAt q` to `TgtAt (q + 1)` or `TgtDone`
-/

import Rv64mcFaithful.ProofF.RingSwitch2.Late
import Rv64mcFaithful.ProofF.Shared.Contracts.Multilinear
import Rv64mcFaithful.ProofF.Shared.Contracts.Field
import Rv64mcFaithful.ProofF.Shared.Contracts.VecRuntime
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldBlocks
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec

namespace Rv64mc.ProofF.RingSwitch2

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.RingSwitch.RingSwitch (Link tmpl)

set_option hygiene false in
/-- Register reads through `Tactic.rf`. -/
local macro "rfs" : tactic => `(tactic| simp only [Tactic.rf_get_x0, Tactic.rf_get_x1, Tactic.rf_get_x2,
  Tactic.rf_get_x3, Tactic.rf_get_x4, Tactic.rf_get_x5, Tactic.rf_get_x6, Tactic.rf_get_x7, Tactic.rf_get_x8,
  Tactic.rf_get_x9, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, Tactic.rf_get_x13, Tactic.rf_get_x14,
  Tactic.rf_get_x15, Tactic.rf_get_x16, Tactic.rf_get_x17, Tactic.rf_get_x18, Tactic.rf_get_x19, Tactic.rf_get_x20,
  Tactic.rf_get_x21, Tactic.rf_get_x22, Tactic.rf_get_x23, Tactic.rf_get_x24, Tactic.rf_get_x25, Tactic.rf_get_x26,
  Tactic.rf_get_x27, Tactic.rf_get_x28, Tactic.rf_get_x29, Tactic.rf_get_x30, Tactic.rf_get_x31])

namespace N

open Late

variable {X : Ctx} {need : Nat}

/-- **Part N's writes**: the callees' stacks below `sp` and the target's two slots at `0x1a0`, `0x1a8`. -/
def NW (X : Ctx) (a : Word) : Prop :=
  StackW X.env X.sp (fun _ => False) a ∨ a = X.sp + 416#64 ∨ a = X.sp + 424#64

/-- The frame's base as a number. -/
theorem sp_toNat (hX : X.Ok need) : X.sp.toNat = X.top.toNat - 656 := by
  have := at_toNat hX (o := 0) (by omega); simpa [Ctx.at_] using this

/-- Part N's writes are below the saved registers. -/
theorem nw_stk (hX : X.Ok need) {a : Word} (h : NW X a) : StkW X a := by
  have hs := sp_toNat hX
  have hr := hX.room
  have hn := hX.need_ge
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  rcases h with (⟨h1, h2⟩ | h) | rfl | rfl
  · refine ⟨h1, ?_⟩
    have := at_toNat hX (o := 0x228) (by omega)
    omega
  · exact h.elim
  · exact stkW hX (o := 416) (by omega)
  · exact stkW hX (o := 424) (by omega)

/-- A frame slot other than the target's two, through part N's writes. -/
theorem nw_rd (hX : X.Ok need) {M M' : MachineState} (hf : FrameW (NW X) M M') {o : Nat} (ho : o < 0x290)
    (h1 : o ≠ 416) (h2 : o ≠ 424) : M'.getMem (X.at_ o) = M.getMem (X.at_ o) := by
  have hs := sp_toNat hX
  have e := eo hX ho
  refine hf _ fun h => ?_
  rcases h with (⟨-, h⟩ | h) | h | h
  · simp only [Ctx.at_] at h; omega
  · exact h
  · have := congrArg BitVec.toNat h
    simp only [Ctx.at_] at this
    rw [e, eo hX (o := 416) (by omega)] at this; omega
  · have := congrArg BitVec.toNat h
    simp only [Ctx.at_] at this
    rw [e, eo hX (o := 424) (by omega)] at this; omega

/-- **The images kept** by stores to the stack below the saved registers. -/
theorem tg_keep {M M' : MachineState} {chs : List LeanVM.Parameters.E} {t' : Model.TState}
    {cb kb : Hole} {ibs : List Hole} (hIm : Im X M chs t' cb kb ibs) (hTg : Tgt X M chs)
    (hf : FrameW (StkW X) M M') : EListAtH M' (ibAddr M X) ((X.images (chs.drop 8)).map Model.limbs) := by
  refine elistAtH_keep hTg.1 hf fun a h1 h2 hw => ?_
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hib, ⟨g, hA, -⟩⟩ := hIm
  rcases hib with ⟨hs, -⟩ | ⟨ib, rfl, hibF, -, -, hf0⟩
  · simp [Ctx.images, hs] at h2; omega
  · have hii := InHeapB.of_canon hA (by simp : ib ∈ [ib] ++ kb :: cb :: X.live)
    unfold InHeapB at hii
    rw [ibAddr, Ctx.at_] at h1 h2
    rw [show M.getMem (X.sp + BitVec.ofNat 64 0xf0) = BitVec.ofNat 64 ib.addr from hf0, BitVec.toNat_ofNat] at h1 h2
    have hst : X.env.alloc.top ≤ X.env.stackLimit.toNat := by
      have := X.env.layout; have := X.env.stat_le_stack; omega
    have := hibF.2.1 ▸ le_alignSize (16 * X.s.length)
    simp only [List.length_map, Ctx.images] at h2
    obtain ⟨hw1, -⟩ := hw
    omega

/-- **The images as `poly_eval`'s slice**, in any memory that keeps them. -/
theorem n_slice (hX : X.Ok need) {M M' : MachineState}
    {chs : List LeanVM.Parameters.E} {t' : Model.TState} {cb kb : Hole} {ibs : List Hole}
    (hIm : Im X M chs t' cb kb ibs) (hTg : Tgt X M chs) (hf : FrameW (StkW X) M M') :
    ESliceH X.env X.sp (M.getMem (X.sp + 240#64)) (BitVec.ofNat 64 (X.images (chs.drop 8)).length)
      (X.images (chs.drop 8)) M' := by
  refine ⟨rfl, tg_keep hIm hTg hf, ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hib, ⟨g, hA, -⟩⟩ := hIm
  rcases hib with ⟨hs, -⟩ | ⟨ib, rfl, hibF, -, -, hf0⟩
  · exact .inl (by simp [Ctx.images, hs])
  · have hii := InHeapB.of_canon hA (by simp : ib ∈ [ib] ++ kb :: cb :: X.live)
    unfold InHeapB at hii
    have e : M.getMem (X.sp + 240#64) = BitVec.ofNat 64 ib.addr := hf0
    have hst : X.env.alloc.top ≤ X.env.stackLimit.toNat := by
      have := X.env.layout; have := X.env.stat_le_stack; omega
    have hat : X.env.alloc.top = 0x78000000 := by rw [hX.alloc]; rfl
    have hab : X.env.alloc.bottom = 0x20000000 := by rw [hX.alloc]; rfl
    have := hibF.2.1 ▸ le_alignSize (16 * X.s.length)
    have hn : ib.addr < 2 ^ 64 := by omega
    refine .inr ⟨?_, ?_, .inl ?_⟩ <;>
      simp only [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Ctx.images, List.length_map,
        GenF.Layouts.E.byteSize, inWindow_iff] <;> omega

/-- **What part N keeps**: the frame, the inputs, the target's phase and the images. -/
theorem n_keep (hX : X.Ok need) {r R : Reg → Word} {M M' : MachineState} (hF : Fr X r M) (hI : Inp X M)
    {chs : List LeanVM.Parameters.E} {t' : Model.TState} {cb kb : Hole} {ibs : List Hole}
    (hIm : Im X M chs t' cb kb ibs) (hTg : Tgt X M chs) (hf : FrameW (NW X) M M') (hc : M'.code = M.code)
    (h2 : R .x2 = X.sp) : Fr X R M' ∧ Inp X M' ∧ Im X M' chs t' cb kb ibs ∧ Tgt X M' chs := by
  have hfS : FrameW (StkW X) M M' := hf.mono fun a h => nw_stk hX h
  have hfL := hfS.mono fun a h => stk_lowW h
  obtain ⟨g, hA, -⟩ := id hIm.2.2.2.2.2.2.2.2.2.2.2
  have hin := live_in hA fun b hb => by simp [hb]
  have hIm' := im_keepS hX hF hIm hfS fun o ho => by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
    exact nw_rd hX hf (by omega) (by omega) (by omega)
  have h0 : ibAddr M' X = ibAddr M X := nw_rd hX hf (by omega) (by omega) (by omega)
  refine ⟨Fr.keepL hX hF h2 hfL hc, Inp.keepL hX hF hI hin hfL, hIm', ?_, fun h => h0.trans (hTg.2 h)⟩
  rw [h0]; exact tg_keep hIm hTg hfS

/-- `ring_target`'s step `q`: the step on `7 - q`. -/
theorem tgtAcc_succ (imgs f : List LeanVM.Parameters.E) {q : Nat} (hq : q < 8) :
    tgtAcc imgs f (q + 1) = tgtStep imgs f (tgtAcc imgs f q) (7 - q) := by
  simp only [tgtAcc]
  interval_cases q <;> rfl

/-- **The step's values as the code computes them**: `z` raised by `frobenius_8(·, 1)`, the target plus `f[p]` times
`frobenius_8(poly_eval(images, z), p)` (the exponents as the code's words). -/
theorem tgt_step (imgs : List LeanVM.Parameters.E) (chs : List LeanVM.Parameters.E) {q : Nat} (hq : q < 8) :
    tgtAcc imgs (chs.take 8) (q + 1) = ((tgtAcc imgs (chs.take 8) q).1 + chs.getD (7 - q) 0 *
      Model.frobenius8Rust (Model.polyEvalRust imgs (Model.frobenius8Rust (tgtAcc imgs (chs.take 8) q).2
        (1#64 : Word).toNat)) (BitVec.ofNat 64 (7 - q)).toNat,
      Model.frobenius8Rust (tgtAcc imgs (chs.take 8) q).2 (1#64 : Word).toNat) := by
  have e1 : (1#64 : Word).toNat = 1 := rfl
  have e2 : (BitVec.ofNat 64 (7 - q)).toNat = 7 - q := by rw [BitVec.toNat_ofNat]; omega
  rw [tgtAcc_succ _ _ hq, e1, e2]
  simp only [tgtStep, List.getD_eq_getElem?_getD, List.getElem?_take, show 7 - q < 8 by omega, ↓reduceIte]

/-- The limbs of `a + b * c`. -/
theorem limbs_fma (a b c : LeanVM.Parameters.E) : Model.limbs (a + b * c) =
    ((Model.limbs a).1 ^^^ (Model.eMul (Model.limbs b) (Model.limbs c)).1,
      (Model.limbs a).2 ^^^ (Model.eMul (Model.limbs b) (Model.limbs c)).2) := by
  rw [Model.eMul_eq, ← Model.eAdd_eq]; rfl

end N

-- Two executor runs: six calls, about eighty instructions, the Karatsuba close.
set_option maxHeartbeats 460000 in
open Late in
set_option rv_sym.heap true in
/-- **Part N** (labels 2339 to 2419): `TgtAt q` to `TgtAt (q + 1)` (the back-edge, `q + 1 < 8`) or `TgtDone` (label
2420, after `p = 0`), given `frobenius_8`'s, `poly_eval`'s and `clmul`'s contracts. -/
theorem partN {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hX : X.Ok need)
    (hF8 : Frobenius8C X.env p L.frobenius8.idx GenF.Needs.Verifier.RingSwitch.Frobenius8)
    (hPE : PolyEvalC X.env p L.polyEval.idx GenF.Needs.Verifier.Multilinear.PolyEval)
    (hC : ClmulC X.env p L.clmul.idx GenF.Needs.Verifier.Field.Clmul) {q : Nat}
    (hkA : ∀ r M, TgtAt X (q + 1) r M → At X p i Q rest 4678 r M)
    (hkD : ∀ r M, TgtDone X r M → At X p i Q rest 4840 r M)
    {r : Reg → Word} {M : MachineState} (hS : TgtAt X q r M) : At X p i Q rest 4678 r M := by
  obtain ⟨hF, hI, hq, chs, t', cb, kb, ibs, hIm, hTg, h21, h23, h18, h19, h24, h25⟩ := hS
  have hR := And.intro hF.2.2.1 (And.intro h21 (And.intro h23 (And.intro h18 (And.intro h19 (And.intro h24
    h25)))))
  have hn := hX.need_ge
  have hroom := hX.room
  have hal := hX.align
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hW := hX.win
  have hspn := N.sp_toNat hX
  have hcM : M.code = X.m.code := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hs : X.env.Static M := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWM : WindowsH X.env X.top M := hW.after hcM
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  obtain ⟨hpre, -, hcF, hEc⟩ := id hIm.1
  obtain ⟨-, -, hc8, hclo, hchi, -⟩ := id hcF
  have hlen := pre_length hpre
  have hat : X.env.alloc.top = 0x78000000 := by rw [hX.alloc]; rfl
  have hp8 : 7 - q < chs.length := by omega
  have hcbv : (BitVec.ofNat 64 cb.addr).toNat = cb.addr := by rw [BitVec.toNat_ofNat]; omega
  have ea : (BitVec.ofNat 64 (cb.addr + 16 * (7 - q) + 8) + BitVec.ofNat 64 18446744073709551608).toNat =
      cb.addr + 16 * (7 - q) :=
    by rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have eb : (BitVec.ofNat 64 (cb.addr + 16 * (7 - q) + 8)).toNat = cb.addr + 16 * (7 - q) + 8 := by
    rw [BitVec.toNat_ofNat]; omega
  have e0 : M.getMem (BitVec.ofNat 64 (cb.addr + 16 * (7 - q) + 8) + BitVec.ofNat 64 18446744073709551608) =
      (Model.limbs (chs.getD (7 - q) 0)).1 := by
    have h := (hEc.2 (7 - q) (by simpa using hp8)).1
    rw [List.getD_eq_getElem _ _ hp8]
    simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, List.getElem_map] at h
    refine Eq.trans (congrArg M.getMem (BitVec.eq_of_toNat_eq ?_)) h
    rw [ea, BitVec.toNat_add, BitVec.toNat_add, hcbv, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have e1 : M.getMem (BitVec.ofNat 64 (cb.addr + 16 * (7 - q) + 8)) = (Model.limbs (chs.getD (7 - q) 0)).2 := by
    have h := (hEc.2 (7 - q) (by simpa using hp8)).2
    rw [List.getD_eq_getElem _ _ hp8]
    simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c1, List.getElem_map] at h
    refine Eq.trans (congrArg M.getMem (BitVec.eq_of_toNat_eq ?_)) h
    rw [eb, BitVec.toNat_add, BitVec.toNat_add, hcbv, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have e72 : M.getMem (X.sp + 72#64) = BitVec.ofNat 64 (X.images (chs.drop 8)).length := by
    have := (show M.getMem (X.at_ 0x48) = X.regs .x13 from hIm.2.1.2.2.2.2.2.1).trans
      hF.1.2.2.2.2.2.2.2.2.2.2.2.1
    simpa [Ctx.images, Ctx.at_] using this
  have hab : X.env.alloc.bottom = 0x20000000 := by rw [hX.alloc]; rfl
  have w0 : inWindow (BitVec.ofNat 64 (cb.addr + 16 * (7 - q) + 8) + BitVec.ofNat 64 18446744073709551608) 8 =
      true := by
    rw [inWindow_iff, ea]; omega
  have w8 : inWindow (BitVec.ofNat 64 (cb.addr + 16 * (7 - q) + 8)) 8 = true := by rw [inWindow_iff, eb]; omega
  have a0 : (BitVec.ofNat 64 (cb.addr + 16 * (7 - q) + 8) + BitVec.ofNat 64 18446744073709551608).toNat % 8 = 0 := by
    rw [ea]; omega
  have a8 : (BitVec.ofNat 64 (cb.addr + 16 * (7 - q) + 8)).toNat % 8 = 0 := by rw [eb]; omega
  have hSl := fun M' (hf : FrameW (StkW X) M M') => N.n_slice hX hIm hTg hf
  have hst : ∀ o, o < 0x290 → (X.sp + BitVec.ofNat 64 o).toNat < X.env.staticLo.toNat ∨
      X.env.staticHi.toNat ≤ (X.sp + BitVec.ofNat 64 o).toNat := fun o ho => by
    rw [eo hX ho]; omega
  have hF8b := keepAbove (hF8 (Model.polyEvalRust (X.images (chs.drop 8))
    (Model.frobenius8Rust (tgtAcc (X.images (chs.drop 8)) (chs.take 8) q).2 (1#64 : Word).toNat)))
  have hC' := keepAbove hC
  have hF8' := keepAbove (hF8 (tgtAcc (X.images (chs.drop 8)) (chs.take 8) q).2)
  have hPE' := keepAbove (hPE (X.images (chs.drop 8))
    (Model.frobenius8Rust (tgtAcc (X.images (chs.drop 8)) (chs.take 8) q).2 (1#64 : Word).toNat))
  have hA' : q + 1 < 8 → ∀ (R : Reg → Word) M', FrameW (N.NW X) M M' → M'.code = M.code → R .x2 = X.sp →
      R .x21 = BitVec.ofNat 64 (7 - (q + 1)) → R .x23 = BitVec.ofNat 64 (cb.addr + 16 * (7 - (q + 1)) + 8) →
      R .x18 = (Model.limbs (tgtAcc (X.images (chs.drop 8)) (chs.take 8) q).1).1 ^^^
        (Model.eMul (Model.limbs (chs.getD (7 - q) 0)) (Model.limbs (Model.frobenius8Rust (Model.polyEvalRust
          (X.images (chs.drop 8)) (Model.frobenius8Rust (tgtAcc (X.images (chs.drop 8)) (chs.take 8) q).2
            (1#64 : Word).toNat)) (BitVec.ofNat 64 (7 - q)).toNat))).1 →
      R .x19 = (Model.limbs (tgtAcc (X.images (chs.drop 8)) (chs.take 8) q).1).2 ^^^
        (Model.eMul (Model.limbs (chs.getD (7 - q) 0)) (Model.limbs (Model.frobenius8Rust (Model.polyEvalRust
          (X.images (chs.drop 8)) (Model.frobenius8Rust (tgtAcc (X.images (chs.drop 8)) (chs.take 8) q).2
            (1#64 : Word).toNat)) (BitVec.ofNat 64 (7 - q)).toNat))).2 →
      R .x24 = (Model.limbs (Model.frobenius8Rust (tgtAcc (X.images (chs.drop 8)) (chs.take 8) q).2
        (1#64 : Word).toNat)).1 →
      R .x25 = (Model.limbs (Model.frobenius8Rust (tgtAcc (X.images (chs.drop 8)) (chs.take 8) q).2
        (1#64 : Word).toNat)).2 → At X p i Q rest 4678 R M' := by
    intro hq1 R M' hf hc r2 r21 r23 r18 r19 r24 r25
    obtain ⟨hF', hI', hIm', hTg'⟩ := N.n_keep hX hF hI hIm hTg hf hc r2
    have hv := N.tgt_step (X.images (chs.drop 8)) chs hq
    refine hkA R M' ⟨hF', hI', hq1, chs, t', cb, kb, ibs, hIm', hTg', r21, r23, ?_, ?_, ?_, ?_⟩
    · rw [hv, N.limbs_fma]; exact r18
    · rw [hv, N.limbs_fma]; exact r19
    · rw [hv]; exact r24
    · rw [hv]; exact r25
  have hD' : q = 7 → ∀ (R : Reg → Word) M', FrameW (N.NW X) M M' → M'.code = M.code → R .x2 = X.sp →
      R .x18 = (Model.limbs (tgtAcc (X.images (chs.drop 8)) (chs.take 8) q).1).1 ^^^
        (Model.eMul (Model.limbs (chs.getD (7 - q) 0)) (Model.limbs (Model.frobenius8Rust (Model.polyEvalRust
          (X.images (chs.drop 8)) (Model.frobenius8Rust (tgtAcc (X.images (chs.drop 8)) (chs.take 8) q).2
            (1#64 : Word).toNat)) (BitVec.ofNat 64 (7 - q)).toNat))).1 →
      R .x19 = (Model.limbs (tgtAcc (X.images (chs.drop 8)) (chs.take 8) q).1).2 ^^^
        (Model.eMul (Model.limbs (chs.getD (7 - q) 0)) (Model.limbs (Model.frobenius8Rust (Model.polyEvalRust
          (X.images (chs.drop 8)) (Model.frobenius8Rust (tgtAcc (X.images (chs.drop 8)) (chs.take 8) q).2
            (1#64 : Word).toNat)) (BitVec.ofNat 64 (7 - q)).toNat))).2 → At X p i Q rest 4840 R M' := by
    intro hq7 R M' hf hc r2 r18 r19
    obtain ⟨hF', hI', hIm', hTg'⟩ := N.n_keep hX hF hI hIm hTg hf hc r2
    have hv := N.tgt_step (X.images (chs.drop 8)) chs hq
    subst hq7
    refine hkD R M' ⟨hF', hI', chs, t', cb, kb, ibs, hIm', hTg', ?_, ?_⟩
    · rw [hv, N.limbs_fma]; exact r18
    · rw [hv, N.limbs_fma]; exact r19
  clear hkA hkD hF hI hIm hTg hEc hpre hcF h21 h23 h18 h19 h24 h25
  unfold At
  rv_introT hR
  rv_symTH hp stop [4712] with [hL, hn] using [hF8', hPE']
  · exact w0
  · exact w8
  all_goals have f1 : FrameW _ _ _ := hret1_14
  all_goals have hf1 : FrameW (StkW X) M m1 := (((FrameW.refl _ M).setMem (stkW hX (o := 416) (by omega))).setMem
    (stkW hX (o := 424) (by omega))).trans f1 fun a h => N.nw_stk hX (.inl h)
  · exact (hSl _ hf1).2.1.1
  · intro k hk
    rw [Tactic.rf_set_x1, Tactic.rf_get_x10]
    exact (hSl _ hf1).2.1.2 k hk
  · exact (hSl _ hf1).2.2
  have hm1 : ∀ a : Word, a.toNat < X.env.stackLimit.toNat → m1.getMem a = M.getMem a := fun a ha => by
    rw [f1 a fun h => by rcases h with ⟨h, -⟩ | h; omega; exact h]
    rw [get_ne (by rw [eo hX (o := 424) (by omega)]; omega), get_ne (by rw [eo hX (o := 416) (by omega)]; omega)]
  refine total_upd .x26 (v := (Model.limbs (chs.getD (7 - q) 0)).1)
    (by rw [Tactic.rf_get_x26, hm1 _ (by rw [ea]; omega), e0]) ?_
  rw [Tactic.rf_set_x26]
  refine total_upd .x27 (v := (Model.limbs (chs.getD (7 - q) 0)).2)
    (by rw [Tactic.rf_get_x27, hm1 _ (by rw [eb]; omega), e1]) ?_
  rw [Tactic.rf_set_x27]
  have f2 : FrameW _ _ _ := hret2_14
  have hf2 : FrameW (N.NW X) M m2 := ((((FrameW.refl _ M).setMem (.inr (.inl rfl))).setMem (.inr (.inr rfl))).trans
    f1 fun a h => .inl h).trans f2 fun a h => .inl h
  have hc2 : m2.code = M.code := by rw [hret2_19, hret1_19]; simp only [MachineState.code_setMem]
  clear hm1 hSl e0 e1 e72 hst hF8' hPE' w0 w8 a0 a8 ea eb hcbv hlen f1 hf1 f2
  rv_symTH hp stop [4678, 4840] with [hL, hn] using [hF8b, hC']
  · rw [BitVec.toNat_ofNat]; omega
  all_goals have g1 : FrameW _ _ _ := hret1_14
  all_goals have g2 : FrameW _ _ _ := hret2_14
  all_goals have g3 : FrameW _ _ _ := hret3_14
  all_goals have g4 : FrameW _ _ _ := hret4_14
  all_goals have hf4 : FrameW (N.NW X) _ m4 := (((hf2.trans g1 fun a h => .inl h).trans g2 fun a h => .inl h).trans
    g3 fun a h => .inl h).trans g4 fun a h => .inl h
  all_goals have hc4 : m4.code = M.code := by rw [hret4_19, hret3_19, hret2_19, hret1_19, hc2]
  · have hq1 : q + 1 < 8 := by
      by_contra h
      obtain rfl : q = 7 := by omega
      exact hc (by decide)
    refine hA' hq1 _ _ hf4 hc4 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfs
    · interval_cases q <;> first | omega | decide
    · apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    all_goals
      generalize Model.limbs (chs.getD (7 - q) 0) = fL
      generalize Model.limbs (Model.frobenius8Rust (Model.polyEvalRust (X.images (List.drop 8 chs))
        (Model.frobenius8Rust (tgtAcc (X.images (List.drop 8 chs)) (List.take 8 chs) q).2 (1#64).toNat))
          (BitVec.ofNat 64 (7 - q)).toNat) = frL
      generalize Model.limbs (tgtAcc (X.images (List.drop 8 chs)) (List.take 8 chs) q).1 = tL
      rw [eMul_eq_halves']
      field_norm
      ac_rfl
  · have hq7 : q = 7 := by
      interval_cases q <;> first | rfl | exact absurd hc (by decide)
    refine hD' hq7 _ _ hf4 hc4 ?_ ?_ ?_ <;> rfs
    all_goals
      generalize Model.limbs (chs.getD (7 - q) 0) = fL
      generalize Model.limbs (Model.frobenius8Rust (Model.polyEvalRust (X.images (List.drop 8 chs))
        (Model.frobenius8Rust (tgtAcc (X.images (List.drop 8 chs)) (List.take 8 chs) q).2 (1#64).toNat))
          (BitVec.ofNat 64 (7 - q)).toNat) = frL
      generalize Model.limbs (tgtAcc (X.images (List.drop 8 chs)) (List.take 8 chs) q).1 = tL
      rw [eMul_eq_halves']
      field_norm
      ac_rfl

/-- info: 'Rv64mc.ProofF.RingSwitch2.partN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms partN

end Rv64mc.ProofF.RingSwitch2
