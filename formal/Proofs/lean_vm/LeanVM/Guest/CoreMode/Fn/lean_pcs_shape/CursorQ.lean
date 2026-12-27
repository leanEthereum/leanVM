/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.CursorQ

  The stream cursor at every honest instance of the levels of a leanPCS opening proof that the
  stream is passed down to (`cursorM_of`): the row its parameters are at and its record's cursor in
  the stream.
-/

module

import LeanVM.Guest.CoreMode.Fam.RefAll
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.CursorChain
public import LeanVM.Guest.CoreMode.Fam.PRef
public import LeanVM.Guest.EndExecCoreFn
import LeanVM.Guest.CoreMode.HeapCRun
import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.CursorBody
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
import LeanVM.Guest.Data.ValNames.lean_pcs_open
import LeanVM.Guest.Data.Consts
import LeanVM.Core.Value.Bits
import Mathlib.Tactic.Ring
import LeanVM.Guest.Program.LeanPcsOpeningProofs

/-!
# The stream cursor, carried down

`CursorM r J M` says, of an instance of the levels' loop of `lean_pcs_open`, of a level and of the final
level: which row its parameters are at (as `ShapeQ`), and that its record holds the cursor of that
row in the stream `M`.

`cursorM_of`: `CursorM` at every instance and every word passed down to it as its stream (`LkW`), by
induction on how the word is passed (`cursorM_step`). `lean_pcs_open` owns the stream (`lkSrc_open`):
it holds its chain's cursors in it (`open_chain`) and passes the chain to level `0`, to its loop and
to the final level. The loop keeps its chain from one iteration to the next and calls its level on
the record at its counter.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1.LeanPcs LeanPcs
open LeanVM.Guest.B1 (loadHolds_unique)
open LeanVM.Core.Value (gen_pow_inj gen_pow_eq_ofK)
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Prover.Exec (maxCells)

@[expose] public section

/-- The functions a leanPCS opening proof's stream is passed down to: the levels' loop, the levels
and the final level. -/
def passedFns : List FnId :=
  [fn_idx% «lean_pcs_open_loop0», fn_idx% «lean_pcs_level__L1_L6», fn_idx% «lean_pcs_level__L0_L5»,
      fn_idx% «lean_pcs_final»]

/-- **The stream cursor at an instance**, on the reference memory, the stream `M`: by function, the
row its parameters are at and its record's cursor in `M`, moved on to its level. -/
def CursorM (r : PRef) (J : Inst) (M : E) : Prop :=
  (∀ σ bufs kids, J.t = .node fn_idx% «lean_pcs_open_loop0» σ bufs kids →
    ∃ n l, 1 ≤ l ∧ LoopAt r.img.read σ n l ∧ ChainAt r.img.read (σ (.n 2)) M n) ∧
  (∀ σ bufs kids, J.t = .node fn_idx% «lean_pcs_level__L1_L6» σ bufs kids →
    ∃ n, LevelAt r.img.read (σ (.n (param% lean_pcs_level "ls"))) n 0 ∧
      LoadHolds r.img.read (σ (.n (param% lean_pcs_level "lv"))) lvCursor
          (M * gen ^ streamCursorAt n 0)) ∧
  (∀ σ bufs kids, J.t = .node fn_idx% «lean_pcs_level__L0_L5» σ bufs kids →
    ∃ n l, 0 < l ∧ l + 1 < levelCount n ∧
        LevelAt r.img.read (σ (.n (param% lean_pcs_level "ls"))) n l ∧
      LoadHolds r.img.read (σ (.n (param% lean_pcs_level "lv"))) lvCursor
          (M * gen ^ streamCursorAt n l)) ∧
  (∀ σ bufs kids, J.t = .node fn_idx% «lean_pcs_final» σ bufs kids →
    ∃ n, LevelAt r.img.read (σ (.n (param% lean_pcs_final "ls"))) n (levelCount n - 1) ∧
      σ (.n (param% lean_pcs_final "yrsel")) = gen ^ (residualVars n - 1) ∧
      LoadHolds r.img.read (σ (.n (param% lean_pcs_final "lv"))) lvCursor
        (M * gen ^ streamCursorAt n (levelCount n - 1)))

end

public section

/-- **The stream's owner in the registry** (`FnReg.lkSrc`): `lean_pcs_open`, its value `stream`. -/
theorem lkSrc_open : ∀ p ∈ CoreMode.FnReg.lkSrc, p.1 = fn_idx% «lean_pcs_open» ∧ V.n p.2 = openStream := by
  decide +kernel

/-- **The functions with a passed stream in the registry** (`FnReg.lkLoops`) are those the opening
proof's stream is passed down to. -/
theorem lkLoops_passed : ∀ p ∈ CoreMode.FnReg.lkLoops, p.1 ∈ passedFns := by
  decide +kernel

variable {r : PRef}

/-! ## The steps -/

/-- **The stream cursor passes down an entered call**, the stream `M` its caller's value `stream` where the
caller is `lean_pcs_open`, or the stream of the caller's own cursor where the caller is one of the functions the stream
is passed down to. -/
theorem cursorM_step (hS : ShapeSound) (hr : r.Ok) {I J : Inst} {fI : FnId} {σI : Val} {fnI : Fn}
    {es : List Ev} {vs : List V} {c : Call} (K : KidCtx r I J fI σI fnI es vs c) {M : E}
    (hM : fI = fn_idx% «lean_pcs_open» ∧ M = σI openStream ∨ fI ∈ passedFns ∧ CursorM r I M) :
    CursorM r J M := by
  obtain ⟨bufsI, kidsI, hIt⟩ := K.hIt
  have hI := K.hI
  have hfI := K.hfI
  have hw := K.hw
  have hh := K.hh
  obtain ⟨i, hci⟩ := K.hci
  obtain ⟨⟨hl0, he0, hp0, hn0⟩, -⟩ := open_loops
  obtain ⟨⟨-, hnl1, hnl0, hnf, -⟩, ⟨-, hpl0, -⟩, -⟩ := shape_params
  obtain ⟨c0, -, cl1, cl0, -, cf, -⟩ := shape_callers
  obtain ⟨-, -, hsites, -, -⟩ := open_cur
  -- the stream, by the caller
  have hopen : fI = fn_idx% «lean_pcs_open» → M = σI openStream := fun h ↦ by
    rcases hM with ⟨-, h'⟩ | ⟨hl, -⟩
    · exact h'
    · rw [h] at hl
      exact absurd hl (by decide)
  have hloop : fI = fn_idx% «lean_pcs_open_loop0» → CursorM r I M := fun h ↦ by
    rcases hM with ⟨h', -⟩ | ⟨-, hQ⟩
    · rw [h] at h'
      exact absurd h' (by decide)
    · exact hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the levels' loop: entered by `lean_pcs_open` at level `1`, or by itself
    intro σ bufs kids hJt
    have hcf := K.callee hJt
    rcases gl_caller hfI hw K.hc c0 hcf with h | ⟨rfl, -⟩
    · obtain rfl := List.mem_singleton.mp h
      obtain rfl := hopen rfl
      obtain rfl := K.fn (find% «lean_pcs_open»)
      obtain ⟨n, hsz, -⟩ := open_size hS hr hI hIt
      have hs := Res.calls_sites hsites hw c K.hc
      simp only [openChainB, Bool.and_eq_true] at hs
      obtain ⟨⟨-, hs2⟩, -⟩ := hs
      rw [hcf, bne_self_eq_false, Bool.false_or] at hs2
      split at hs2
      · rename_i a2 ha2
        refine ⟨n, 1, le_rfl,
          open_loop hr K hsz ((open_site K).2.1 hcf) (find% «lean_pcs_open_loop0») hp0 hl0 he0 hJt, ?_⟩
        rw [K.words hJt (find% «lean_pcs_open_loop0») (k := 2) (by rw [hp0]; rfl) ha2,
          Memory.vBeq_iff.mp hs2]
        exact open_chain hr hI hIt hsz
      · cases hs2
    · obtain rfl := K.fn (find% «lean_pcs_open_loop0»)
      obtain ⟨q0, -, -, -⟩ := hloop rfl
      obtain ⟨n, l, h1, hq, hch⟩ := q0 σI bufsI kidsI hIt
      obtain ⟨i0, p0, prest, hps, hargs, hi0, -⟩ := loop_tail_hdr hr hfI hl0 hn0 hI hIt hw hh hci hcf
      rw [hp0] at hps
      obtain ⟨rfl, rfl⟩ := List.cons.inj hps
      have w2 : σ (.n 2) = σI (.n 2) :=
          K.words hJt hfI (k := 2) (by rw [hp0]; rfl) (by rw [hargs]; rfl)
      exact ⟨n, l + 1, by omega, loop_again hr K hfI hp0 hl0 he0 hn0 hq hJt, by rw [w2]; exact hch⟩
  · -- level `0`, from `lean_pcs_open`
    intro σ bufs kids hJt
    have hcf := K.callee hJt
    obtain rfl := K.caller hcf cl1 (find% «lean_pcs_level__L1_L6») hnl1
    obtain rfl := hopen rfl
    obtain rfl := K.fn (find% «lean_pcs_open»)
    obtain ⟨n, hsz, -⟩ := open_size hS hr hI hIt
    have hlv := (SizeAt.levels hsz).1
    have hs := Res.calls_sites hsites hw c K.hc
    simp only [openChainB, Bool.and_eq_true] at hs
    obtain ⟨⟨hs1, -⟩, -⟩ := hs
    rw [hcf, bne_self_eq_false, Bool.false_or] at hs1
    split at hs1
    · rename_i a ha
      refine ⟨n, open_level K hsz hJt, ?_⟩
      rw [K.words hJt (find% «lean_pcs_level__L1_L6») level1_cur.2 ha, Memory.vBeq_iff.mp hs1]
      have := open_chain hr hI hIt hsz 0 (by omega)
      rwa [Nat.mul_zero, pow_zero, mul_one] at this
    · cases hs1
  · -- a level between, from the levels' loop
    intro σ bufs kids hJt
    have hcf := K.callee hJt
    obtain rfl := K.caller hcf cl0 (find% «lean_pcs_level__L0_L5») hnl0
    obtain rfl := K.fn (find% «lean_pcs_open_loop0»)
    obtain ⟨q0, -, -, -⟩ := hloop rfl
    obtain ⟨n, l, h1, hq, hch⟩ := q0 σI bufsI kidsI hIt
    have hb := K.site loop0_sites hcf
    have hb2 := K.site loop0_cur.1 hcf
    have hlt : l + 1 < levelCount n := by
      obtain ⟨-, -, h, -⟩ := hq
      exact h
    have h0 : σI (.n 0) = gen ^ l := by
      obtain ⟨-, -, -, h, -⟩ := hq
      exact h
    unfold loopChainB at hb2
    split at hb2
    · rename_i a ha
      refine ⟨n, l, by omega, hlt, loop_level K hb hq (find% «lean_pcs_level__L0_L5») hpl0 hJt, ?_⟩
      rw [K.words hJt (find% «lean_pcs_level__L0_L5») level0_cur.2 ha, prodIs_sound hb2 K.atoms, h0,
          pow_zero, mul_one,
        ← pow_mul, Nat.mul_comm]
      exact hch l (by omega)
    · cases hb2
  · -- the final level, from `lean_pcs_open`
    intro σ bufs kids hJt
    have hcf := K.callee hJt
    obtain rfl := K.caller hcf cf (find% «lean_pcs_final») hnf
    obtain rfl := hopen rfl
    obtain rfl := K.fn (find% «lean_pcs_open»)
    obtain ⟨n, hsz, -⟩ := open_size hS hr hI hIt
    have hlv := SizeAt.levels hsz
    obtain ⟨hla, hy⟩ := open_final K hsz hJt
    have hs := Res.calls_sites hsites hw c K.hc
    simp only [openChainB, Bool.and_eq_true] at hs
    obtain ⟨-, hs3⟩ := hs
    rw [hcf, bne_self_eq_false, Bool.false_or] at hs3
    split at hs3
    · rename_i a0 ha0
      obtain ⟨w, hw1, hw2⟩ := prodLoadIs_sound hs3 (open_atoms K)
      have e : σI openChain * (gen ^ (levelCount n - 2)) ^ leanPcsLv * gen ^ leanPcsLv =
          σI openChain * gen ^ (leanPcsLv * (levelCount n - 1)) := by
        have hk : (levelCount n - 2) * leanPcsLv + leanPcsLv = leanPcsLv * (levelCount n - 1) := by
          rw [show levelCount n - 1 = levelCount n - 2 + 1 by omega]
          ring
        rw [← pow_mul, mul_assoc, ← pow_add, hk]
      refine ⟨n, hla, hy, ?_⟩
      rw [K.words hJt (find% «lean_pcs_final») final_cur.2 ha0, hw2,
        loadHolds_unique hw1 (SizeAt.head hsz).1, e]
      exact open_chain hr hI hIt hsz (levelCount n - 1) (by omega)
    · cases hs3

/-- **The stream cursor at every instance and every word passed down to it as its stream**, given `lean_pcs_shape`'s
meaning. -/
theorem cursorM_of (hS : ShapeSound) (hr : r.Ok) : ∀ {J : Inst} {M : E}, LkW r J M → CursorM r J M := by
  intro J M h
  induction h with
  | src K hv =>
    obtain ⟨h1, h2⟩ := lkSrc_open _ (CoreMode.lookup_memL hv)
    refine cursorM_step hS hr K (.inl ⟨?_, congrArg _ h2⟩)
    rw [← Program.id_of_find? K.hfI]
    exact h1
  | pass K hl _ ih =>
    obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hl
    refine cursorM_step hS hr K (.inr ⟨?_, ih⟩)
    rw [← Program.id_of_find? K.hfI]
    exact lkLoops_passed _ (CoreMode.lookup_memL hL)

end

end LeanVM.Guest.EndExec
