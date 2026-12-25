/-
  LeanVM.Guest.CoreMode.Fn.pcs_shape.CursorQ

  The stream cursor at every honest instance of the levels of a leanPCS opening that the stream is
  passed down to (`cursorM_of`): the row its parameters are at and its record's cursor in the stream.
-/

module

import LeanVM.Guest.CoreMode.Fam.RefAll
public import LeanVM.Guest.CoreMode.Fn.pcs_shape.CursorChain
public import LeanVM.Guest.CoreMode.Fam.PRef
public import LeanVM.Guest.EndExecCoreFn
import LeanVM.Guest.CoreMode.HeapCRun
import LeanVM.Guest.CoreMode.Fn.pcs_shape.CursorBody
import LeanVM.Guest.CoreMode.Fn.verify_bus_gkr.GlCaller
import LeanVM.Guest.CoreMode.Fam.LoopCtr
import LeanVM.Guest.CoreMode.Fam.LoopTree
import LeanVM.Guest.CoreMode.Fam.ResA
import LeanVM.Guest.CoreMode.Fam.ResF
import LeanVM.Guest.CoreMode.Fam.ResT
import LeanVM.Guest.Memory.LoopPath
import LeanVM.Guest.EndExecW
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.pcs_open
import LeanVM.Guest.Data.Consts
import LeanVM.Core.Value.Bits
import Mathlib.Tactic.Ring
import LeanVM.Guest.Program.LeanPcsOpenings

/-!
# The stream cursor, carried down

`CursorM r J M` says, of an instance of the levels' loop of `pcs_open`, of a level and of the final
level: which row its parameters are at (as `ShapeQ`), and that its record holds the cursor of that
row in the stream `M`.

`cursorM_of`: `CursorM` at every instance and every word passed down to it as its stream (`LkW`), by
induction on how the word is passed (`cursorM_step`). `pcs_open` owns the stream (`lkSrc_open`):
it holds its chain's cursors in it (`open_chain`) and passes the chain to level `0`, to its loop and
to the final level. The loop keeps its chain from one iteration to the next and calls its level on
the record at its counter.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1.Pcs LeanPcs
open LeanVM.Guest.B1 (loadHolds_unique)
open LeanVM.Core.Value (gen_pow_inj gen_pow_eq_ofK)
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Prover.Exec (maxCells)

@[expose] public section

/-- The functions a leanPCS opening's stream is passed down to: the levels' loop, the levels and the final level. -/
def linkedFns : List FnId :=
  [fn_idx% «pcs_open_loop0», fn_idx% «pcs_level__L1_L6», fn_idx% «pcs_level__L0_L5»,
      fn_idx% «pcs_final»]

/-- **The stream cursor at an instance**, on the reference memory, the stream `M`: by function, the
row its parameters are at and its record's cursor in `M`, moved on to its level. -/
def CursorM (r : PRef) (J : Inst) (M : E) : Prop :=
  (∀ σ bufs kids, J.t = .node fn_idx% «pcs_open_loop0» σ bufs kids →
    ∃ n l, 1 ≤ l ∧ LoopAt r.img.read σ n l ∧ ChainAt r.img.read (σ (.n 2)) M n) ∧
  (∀ σ bufs kids, J.t = .node fn_idx% «pcs_level__L1_L6» σ bufs kids →
    ∃ n, LevelAt r.img.read (σ (.n (param% pcs_level "ls"))) n 0 ∧
      LoadHolds r.img.read (σ (.n (param% pcs_level "lv"))) lvCursor
          (M * gen ^ streamCursorAt n 0)) ∧
  (∀ σ bufs kids, J.t = .node fn_idx% «pcs_level__L0_L5» σ bufs kids →
    ∃ n l, 0 < l ∧ l + 1 < levelCount n ∧
        LevelAt r.img.read (σ (.n (param% pcs_level "ls"))) n l ∧
      LoadHolds r.img.read (σ (.n (param% pcs_level "lv"))) lvCursor
          (M * gen ^ streamCursorAt n l)) ∧
  (∀ σ bufs kids, J.t = .node fn_idx% «pcs_final» σ bufs kids →
    ∃ n, LevelAt r.img.read (σ (.n (param% pcs_final "ls"))) n (levelCount n - 1) ∧
      σ (.n (param% pcs_final "yrsel")) = gen ^ (residualVars n - 1) ∧
      LoadHolds r.img.read (σ (.n (param% pcs_final "lv"))) lvCursor
        (M * gen ^ streamCursorAt n (levelCount n - 1)))

end

public section

/-- **The stream's owner in the registry** (`FnReg.lkSrc`): `pcs_open`, its value `stream`. -/
theorem lkSrc_open : ∀ p ∈ CoreMode.FnReg.lkSrc, p.1 = fn_idx% «pcs_open» ∧ V.n p.2 = openStream := by
  decide +kernel

/-- **The functions with a passed stream in the registry** (`FnReg.lkLoops`) are those the opening's stream is
passed down to. -/
theorem lkLoops_linked : ∀ p ∈ CoreMode.FnReg.lkLoops, p.1 ∈ linkedFns := by
  decide +kernel

variable {r : PRef}

/-- A loop of `pcs_open` on a record at `shape · g^PCS_HEAD` is at that record's size. -/
theorem loopAt_size {rd : Reader} {σ : Val} {n n' l : ℕ} {shape : E} (hq : LoopAt rd σ n' l)
    (hsz : SizeAt rd shape n) (h3 : σ (.n 3) = shape * gen ^ pcsHead) : n' = n := by
  obtain ⟨shape', hsz', -, -, -, h3'⟩ := hq
  obtain rfl : shape' = shape :=
      mul_right_cancel₀ (Value.gen_pow_ne_zero pcsHead) (h3'.symm.trans h3)
  obtain ⟨h16, h32, ⟨-, -, hr1⟩, -⟩ := hsz
  obtain ⟨h16', h32', ⟨-, -, hr2⟩, -⟩ := hsz'
  have h16a : 16 ≤ n := h16
  have h16b : 16 ≤ n' := h16'
  have h32a : n ≤ 32 := h32
  have h32b : n' ≤ 32 := h32'
  have e : n' - 6 = n - 6 := gen_pow_inj (by omega) (by omega) (loadHolds_unique hr2 hr1)
  omega

/-! ## The steps -/

/-- **The stream cursor passes down an entered call**, the stream `M` its caller's value `stream` where the
caller is `pcs_open`, or the stream of the caller's own cursor where the caller is one of the functions the stream
is passed down to. -/
theorem cursorM_step (hS : ShapeSound) (hr : r.Ok) {I J : Inst} {fI : FnId} {σI : Val} {fnI : Fn}
    {es : List Ev} {vs : List V} {i : ℕ} {c : Call} (hE : Entered r I J fI σI fnI es vs i c) {M : E}
    (hM : fI = fn_idx% «pcs_open» ∧ M = σI openStream ∨ fI ∈ linkedFns ∧ CursorM r I M) :
    CursorM r J M := by
  obtain ⟨bufsI, kidsI, hIt, -⟩ := hE.hIt
  have hI := hE.hI
  have hfI := hE.hf
  have hw := hE.hw
  have hh := hE.hh
  have hci := hE.hc
  have K : KidCtx r I J fI σI fnI es vs c :=
    ⟨hE.hI, hE.hJ, ⟨bufsI, kidsI, hIt⟩, hE.hf, hE.hw, hE.hh, ⟨i, hE.hc⟩, hE.hname, fun _ ↦ hE.hval,
      fun h ↦ absurd hE.taken (by rw [h]; decide)⟩
  obtain ⟨⟨hl0, he0, hp0, hn0⟩, -⟩ := open_loops
  obtain ⟨⟨hno, hnl1, hnl0, hnf, -⟩, ⟨hpl1, hpl0, -, hpf, hpy⟩, -⟩ := shape_params
  obtain ⟨c0, -, cl1, cl0, -, cf, -⟩ := shape_callers
  obtain ⟨-, -, hsites, -, -⟩ := open_cur
  -- the stream, by the caller
  have hopen : fI = fn_idx% «pcs_open» → M = σI openStream := fun h ↦ by
    rcases hM with ⟨-, h'⟩ | ⟨hl, -⟩
    · exact h'
    · rw [h] at hl
      exact absurd hl (by decide)
  have hloop : fI = fn_idx% «pcs_open_loop0» → CursorM r I M := fun h ↦ by
    rcases hM with ⟨h', -⟩ | ⟨-, hQ⟩
    · rw [h] at h'
      exact absurd h' (by decide)
    · exact hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the levels' loop: entered by `pcs_open` at level `1`, or by itself
    intro σ bufs kids hJt
    have hcf := K.callee hJt
    rcases gl_caller hfI hw K.hc c0 hcf with h | ⟨rfl, -⟩
    · obtain rfl := List.mem_singleton.mp h
      obtain rfl := hopen rfl
      obtain rfl : fnI = fn% «pcs_open» := Option.some.inj (hfI.symm.trans (find% «pcs_open»))
      obtain ⟨n, hsz, -⟩ := open_size hS hr hI hIt
      have hch := open_chain hr hI hIt hsz
      have hb := (open_site K).1.2
      rw [hcf, bne_self_eq_false, Bool.false_or] at hb
      obtain ⟨n', hq⟩ := open_loop hS hr K hb (find% «pcs_open_loop0») hp0 hl0 he0 hJt
      have hs := Res.calls_sites hsites hw c K.hc
      simp only [openChainB, Bool.and_eq_true] at hs
      obtain ⟨⟨-, hs2⟩, -⟩ := hs
      rw [hcf, bne_self_eq_false, Bool.false_or] at hs2
      unfold openLoopB at hb
      split at hs2
      · rename_i a2 ha2
        split at hb
        · rename_i a0 a1 a3 ha0 ha1 ha3
          simp only [Bool.and_eq_true] at hb
          have h3 : σ (.n 3) = σI openShape * gen ^ pcsHead := by
            rw [K.words hJt (find% «pcs_open_loop0») (k := 3) (by rw [hp0]; rfl) ha3,
              prodIs_sound hb.2 (open_atoms K), pow_zero, mul_one]
          have h2 : σ (.n 2) = σI openChain := by
            rw [K.words hJt (find% «pcs_open_loop0») (k := 2) (by rw [hp0]; rfl) ha2,
                Memory.vBeq_iff.mp hs2]
          obtain rfl : n' = n := loopAt_size hq hsz h3
          exact ⟨n', 1, le_rfl, hq, by rw [h2]; exact hch⟩
        · cases hb
      · cases hs2
    · obtain rfl : fnI = fn% «pcs_open_loop0» :=
        Option.some.inj (hfI.symm.trans (find% «pcs_open_loop0»))
      obtain ⟨q0, -, -, -⟩ := hloop rfl
      obtain ⟨n, l, h1, hq, hch⟩ := q0 σI bufsI kidsI hIt
      obtain ⟨i0, p0, prest, hps, hargs, hi0, -⟩ := loop_tail_hdr hr hfI hl0 hn0 hI hIt hw hh hci hcf
      rw [hp0] at hps
      obtain ⟨rfl, rfl⟩ := List.cons.inj hps
      have w2 : σ (.n 2) = σI (.n 2) :=
          K.words hJt hfI (k := 2) (by rw [hp0]; rfl) (by rw [hargs]; rfl)
      exact ⟨n, l + 1, by omega, loop_again hr K hfI hp0 hl0 he0 hn0 hq hJt, by rw [w2]; exact hch⟩
  · -- level `0`, from `pcs_open`
    intro σ bufs kids hJt
    have hcf := K.callee hJt
    obtain rfl := K.caller hcf cl1 (find% «pcs_level__L1_L6») hnl1
    obtain rfl := hopen rfl
    obtain rfl : fnI = fn% «pcs_open» := Option.some.inj (hfI.symm.trans (find% «pcs_open»))
    obtain ⟨n, hsz, -⟩ := open_size hS hr hI hIt
    have hch := open_chain hr hI hIt hsz
    have hlv := (SizeAt.levels hsz).1
    have hb := (open_site K).1.1
    rw [hcf, bne_self_eq_false, Bool.false_or] at hb
    have hs := Res.calls_sites hsites hw c K.hc
    simp only [openChainB, Bool.and_eq_true] at hs
    obtain ⟨⟨hs1, -⟩, -⟩ := hs
    rw [hcf, bne_self_eq_false, Bool.false_or] at hs1
    unfold openLevelB at hb
    split at hs1
    · rename_i a ha
      split at hb
      · rename_i a' ha'
        refine ⟨n, ⟨σI openShape, hsz, by omega, ?_⟩, ?_⟩
        · rw [K.words hJt (find% «pcs_level__L1_L6») hpl1 ha', prodIs_sound hb (open_atoms K),
            levelShapePtr]
          ring
        · rw [K.words hJt (find% «pcs_level__L1_L6») level1_cur.2 ha, Memory.vBeq_iff.mp hs1]
          have := hch 0 (by omega)
          rwa [Nat.mul_zero, pow_zero, mul_one] at this
      · cases hb
    · cases hs1
  · -- a level between, from the levels' loop
    intro σ bufs kids hJt
    have hcf := K.callee hJt
    obtain rfl := K.caller hcf cl0 (find% «pcs_level__L0_L5») hnl0
    obtain rfl : fnI = fn% «pcs_open_loop0» :=
        Option.some.inj (hfI.symm.trans (find% «pcs_open_loop0»))
    obtain ⟨q0, -, -, -⟩ := hloop rfl
    obtain ⟨n, l, h1, hq, hch⟩ := q0 σI bufsI kidsI hIt
    have hb := Res.calls_sites loop0_sites hw c K.hc
    have hb2 := Res.calls_sites loop0_cur.1 hw c K.hc
    rw [hcf, bne_self_eq_false, Bool.false_or] at hb hb2
    have hlt : l + 1 < levelCount n := by
      obtain ⟨-, -, h, -⟩ := hq
      exact h
    have h0 : σI (.n 0) = gen ^ l := by
      obtain ⟨-, -, -, h, -⟩ := hq
      exact h
    unfold loopChainB at hb2
    split at hb2
    · rename_i a ha
      refine ⟨n, l, by omega, hlt, loop_level K hb hq (find% «pcs_level__L0_L5») hpl0 hJt, ?_⟩
      rw [K.words hJt (find% «pcs_level__L0_L5») level0_cur.2 ha, prodIs_sound hb2 K.atoms, h0,
          pow_zero, mul_one,
        ← pow_mul, Nat.mul_comm]
      exact hch l (by omega)
    · cases hb2
  · -- the final level, from `pcs_open`
    intro σ bufs kids hJt
    have hcf := K.callee hJt
    obtain rfl := K.caller hcf cf (find% «pcs_final») hnf
    obtain rfl := hopen rfl
    obtain rfl : fnI = fn% «pcs_open» := Option.some.inj (hfI.symm.trans (find% «pcs_open»))
    obtain ⟨n, hsz, -⟩ := open_size hS hr hI hIt
    have hch := open_chain hr hI hIt hsz
    have hlv := SizeAt.levels hsz
    have hat := open_atoms K
    have hb := (open_site K).2.2
    rw [hcf, bne_self_eq_false, Bool.false_or] at hb
    have hs := Res.calls_sites hsites hw c K.hc
    simp only [openChainB, Bool.and_eq_true] at hs
    obtain ⟨-, hs3⟩ := hs
    rw [hcf, bne_self_eq_false, Bool.false_or] at hs3
    unfold openFinalB at hb
    split at hs3
    · rename_i a0 ha0
      split at hb
      · rename_i a y ha hy
        simp only [Bool.and_eq_true] at hb
        obtain ⟨hb1, hb2⟩ := hb
        obtain ⟨w, hw1, hw2⟩ := prodLoadIs_sound hb1 hat
        have hmid := loadHolds_unique hw1 (SizeAt.head hsz).1
        obtain ⟨w', hw1', hw2'⟩ := prodLoadIs_sound hs3 hat
        have hmid' := loadHolds_unique hw1' (SizeAt.head hsz).1
        obtain ⟨m, hm⟩ : ∃ m, levelCount n = m + 2 := ⟨levelCount n - 2, by omega⟩
        have hlast := hch (levelCount n - 1) (by omega)
        refine ⟨n, ⟨σI openShape, hsz, by omega, ?_⟩, ?_, ?_⟩
        · rw [K.words hJt (find% «pcs_final») hpf ha, hw2, hmid, levelShapePtr, hm]
          simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 from rfl]
          ring
        · rw [K.words hJt (find% «pcs_final») hpy hy]
          exact loadHolds_unique (loadIs_sound hb2 hat) (SizeAt.head hsz).2
        · have e : σI openChain * (gen ^ (levelCount n - 2)) ^ pcsLv * gen ^ pcsLv =
              σI openChain * gen ^ (pcsLv * (levelCount n - 1)) := by
            have hk : (levelCount n - 2) * pcsLv + pcsLv = pcsLv * (levelCount n - 1) := by
              rw [show levelCount n - 1 = levelCount n - 2 + 1 by omega]
              ring
            rw [← pow_mul, mul_assoc, ← pow_add, hk]
          rw [K.words hJt (find% «pcs_final») final_cur.2 ha0, hw2', hmid', e]
          exact hlast
      · cases hb
    · cases hs3

/-- **The stream cursor at every instance and every word passed down to it as its stream**, given `pcs_shape`'s
meaning. -/
theorem cursorM_of (hS : ShapeSound) (hr : r.Ok) : ∀ {J : Inst} {M : E}, LkW r J M → CursorM r J M := by
  intro J M h
  induction h with
  | src hE hv =>
    obtain ⟨h1, h2⟩ := lkSrc_open _ (CoreMode.lookup_memL hv)
    refine cursorM_step hS hr hE (.inl ⟨?_, congrArg _ h2⟩)
    rw [← Program.id_of_find? hE.hf]
    exact h1
  | pass hE hl _ ih =>
    obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hl
    refine cursorM_step hS hr hE (.inr ⟨?_, ih⟩)
    rw [← Program.id_of_find? hE.hf]
    exact lkLoops_linked _ (CoreMode.lookup_memL hL)

end

end LeanVM.Guest.EndExec
