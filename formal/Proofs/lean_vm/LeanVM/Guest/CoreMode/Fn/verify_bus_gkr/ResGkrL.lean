/-
  LeanVM.Guest.CoreMode.Fn.verify_bus_gkr.ResGkrL

  The cursor of `gkr_layer__L{p}_L{o}`'s loop in the proof stream (`GlLQ`), carried down from the layer.
-/

module

import LeanVM.Guest.CoreMode.Fn.verify_bus_gkr.ResGkrQ
import LeanVM.Core.Value.Bits
import LeanVM.Guest.CoreMode.Fn.verify_bus_gkr.GlCaller
import LeanVM.Guest.CoreMode.Fam.ResF
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.gkr_layer__L
import LeanVM.Guest.Data.ValNames.gkr_layer__L_loop0
public import LeanVM.Guest.CoreMode.Fam.Down
public import LeanVM.Guest.CoreMode.Fam.PRef
public import LeanVM.Prover.ExecuteComplete
public import LeanVM.Guest.CoreMode.Fn.verify_bus_gkr.GlCursS
import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.CoreMode.Fam.LoopCtr
import LeanVM.Guest.CoreMode.Fam.MonoChain
import LeanVM.Guest.CoreMode.Fam.ResA
import LeanVM.Guest.EndExecW
import LeanVM.Guest.CoreMode.Fam.RefAll
import Clean.Circuit.Explicit
import Mathlib.Tactic.IntervalCases

/-!
# A layer's loop's cursor

`GlLQ r J`: at an instance of `gkr_layer__L{p}_L{o}_loop0` at `y = g^k` below `x_m = g^m` (`m < 4`), its
header names a frame `a` whose parameter `stream` (the layer's) holds `st`, and its record `head·g^(3k)`
(`ROUND_SLOTS = 3` words) holds at `1` the cursor `st·g^q` with room for its `32 (m - k)` words.

`glLQ_all`: the loop's callers are its layer and its own tail (`Res.glCallers_all`). The layer calls it
only at its site (`gl_loop_sites`), never last on its path (it is no loop), so the header names the
layer's frame; its head record holds the slot's cursor `8p` words on (`gl_cursS`), which `GlQ` puts `q`
words into the stream with room for the layer's `4L + 12`. An iteration's record holds the next one's
cursor `32` words on (`gll_next`, from its atoms).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Guest.B1.Tables
open LeanVM.Core.Value (gen_pow_eq_ofK gen_pow_inj)
open LeanVM.Guest.Res (topAtoms)
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Prover.Exec
open LeanVM.Compiler (argBase)

@[expose] public section

/-- **A layer's loop's cursor in the layer's stream.** -/
def GlLQ (r : PRef) (J : Inst) : Prop :=
  ∀ p < 4, ∀ o < 2, ∀ σ bufs kids, J.t = .node (glLoopName p o) σ bufs kids →
    ∃ a k m q, J.hdr.2 = ofK (addressOfIndex a) ∧ a + (argBase + valf% «gkr_layer» "stream") < maxCells ∧
      σ (.n (valf% «gkr_layer» «_loop0» "y")) = gen ^ k ∧
      σ (.n (valf% «gkr_layer» «_loop0» "bound")) = gen ^ m ∧ k < m ∧ m < 4 ∧
      LoadHolds r.img.read (σ (.n (valf% «gkr_layer» «_loop0» "head")) * σ (.n (valf% «gkr_layer» «_loop0» "y")) ^ 3) 1
        (refMem r.img (a + (argBase + valf% «gkr_layer» "stream")) * gen ^ q) ∧
      q + 32 * (m - k) ≤ 4096

end

public section

/-- **An iteration moves the cursor `32` words on**, into the next record. -/
theorem gll_next {p o : ℕ} (hp : p < 4) (ho : o < 2) {rd : Reader} {σ : Core.Val} {fn : Fn}
    (hb : fn.body = glLoopBody p o) {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs)
    (hh : ∀ e ∈ es, e.Holds rd σ) {cur : E}
    (h0 : LoadHolds rd (σ (.n (valf% «gkr_layer» «_loop0» "head")) * σ (.n (valf% «gkr_layer» «_loop0» "y")) ^ 3) 1 cur) :
    σ (.n (valf% «gkr_layer» «_loop0» "cur")) = cur ∧
      LoadHolds rd (σ (.n (valf% «gkr_layer» «_loop0» "head")) * (σ (.n (valf% «gkr_layer» «_loop0» "y")) * gen) ^ 3) 1
        (cur * gen ^ 32) := by
  rw [hb] at hw
  have hA : ∀ a ∈ [Atom.mul (.n (valf% «gkr_layer» «_loop0» "rd~0")) (.n (valf% «gkr_layer» «_loop0» "y")) (.n (valf% «gkr_layer» «_loop0» "y")),
      .mul (.n (valf% «gkr_layer» «_loop0» "rd~1")) (.n (valf% «gkr_layer» «_loop0» "rd~0")) (.n (valf% «gkr_layer» «_loop0» "y")),
      .mul (.n (valf% «gkr_layer» «_loop0» "rd")) (.n (valf% «gkr_layer» «_loop0» "head")) (.n (valf% «gkr_layer» «_loop0» "rd~1")),
      .load (.n (valf% «gkr_layer» «_loop0» "cur")) (.n (valf% «gkr_layer» «_loop0» "rd")) 1,
      .const (.n (valf% «gkr_layer» «_loop0» "s12#0")) (word (2 ^ 32) 0),
      .mul (.n (valf% «gkr_layer» «_loop0» "s12#1")) (.n (valf% «gkr_layer» «_loop0» "cur")) (.n (valf% «gkr_layer» «_loop0» "s12#0")),
      .load (.n (valf% «gkr_layer» «_loop0» "s12#1")) (.n (valf% «gkr_layer» «_loop0» "rd")) 4], a.Holds rd σ := fun a ha ↦
    hh _ (topAtoms_on_path hw (List.contains_iff_mem.mp (List.all_eq_true.mp (gll_atoms p hp o ho) a ha)))
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hA
  obtain ⟨m0, m1, m2, l1, c32, m32, l4⟩ := hA
  simp only [Atom.Holds] at m0 m1 m2 l1 c32 m32 l4
  rw [LeanVM.Guest.B1.word_two_pow (by norm_num)] at c32
  have hrd : σ (.n (valf% «gkr_layer» «_loop0» "rd")) =
      σ (.n (valf% «gkr_layer» «_loop0» "head")) * σ (.n (valf% «gkr_layer» «_loop0» "y")) ^ 3 := by
    rw [m2, m1, m0]; ring
  rw [hrd] at l1 l4
  obtain rfl : σ (.n (valf% «gkr_layer» «_loop0» "cur")) = cur := LeanVM.Guest.B1.loadHolds_unique l1 h0
  refine ⟨rfl, ?_⟩
  have h := (LeanVM.Guest.B1.loadHolds_mul_gen_pow rd (σ (.n (valf% «gkr_layer» «_loop0» "head")) *
    σ (.n (valf% «gkr_layer» «_loop0» "y")) ^ 3) 3 1 (σ (.n (valf% «gkr_layer» «_loop0» "cur")) * gen ^ 32)).mpr
    (by rw [← c32, ← m32]; exact l4)
  rwa [mul_assoc, ← mul_pow] at h

variable {r : PRef}

/-- **A layer's loop's cursor passes down from the layer, and from one iteration to the next.** -/
theorem glLQ_step (hr : r.Ok) :
    Res.KidStep coreProgram r.img.read r.H (honestInsts coreProgram r.fs r.H r.hdr r.T) (GlLQ r) := by
  intro I hI fI σI bufsI kidsI hIt fnI hfI es vs hw hh i c J hci hJS hk _ hhdr hname hval hph hQI
    p hp o ho σ bufs kids hJt
  obtain ⟨fn, hfn, hpar⟩ := kid_fn hJt hval hph
  have hcf : c.f = glLoopName p o := by rw [← hname, hJt]; rfl
  have hc : c ∈ calls es := List.mem_of_getElem? hci
  obtain ⟨fn', hf', hp', hb'⟩ := gl_fnIs_loops p hp o ho
  obtain rfl : fn = fn' := Option.some.inj (hfn.symm.trans hf')
  obtain ⟨hlp, hend, hnc⟩ := loop_of (gl_loopsB.2 p hp o ho).2 hfn
  rw [hp', glLoopParams_eq] at hpar
  have hκ : r.κ ≤ 28 := hr.log28
  -- the counter below the bound, at the callee
  suffices H : ∃ a k m q, J.hdr.2 = ofK (addressOfIndex a) ∧ a + (argBase + valf% «gkr_layer» "stream") < maxCells ∧
      σ (.n 0) = gen ^ k ∧
      σ (.n 1) = gen ^ m ∧ k ≤ m ∧ m < 4 ∧
      LoadHolds r.img.read (σ (.n 2) * σ (.n 0) ^ 3) 1
        (refMem r.img (a + (argBase + valf% «gkr_layer» "stream")) * gen ^ q) ∧
      q + 32 * (m - k) ≤ 4096 by
    obtain ⟨a, k, m, q, h1, h2, h3, h4, hkm, h6, h7, h8⟩ := H
    obtain ⟨k', hk', h0'⟩ := loop_ctr_lt hr hJS hJt hfn hlp hend (hp'.trans glLoopParams_eq) h4 (by omega)
    obtain rfl : k = k' := gen_pow_inj (by omega) (by omega) (h3.symm.trans h0')
    exact ⟨a, k, m, q, h1, h2, h3, h4, hk', h6, h7, h8⟩
  rcases gl_caller hfI hw hc ((gl_callers_mem.2 p hp o ho).2) hcf with h | ⟨h, hl⟩
  · -- the layer's call
    simp only [List.mem_singleton] at h
    subst h
    obtain ⟨fnL, hfL, hpL, hbL⟩ := gl_fnIs_layers p hp o ho
    obtain rfl : fnI = fnL := Option.some.inj (hfI.symm.trans hfL)
    -- the site
    obtain ⟨hsb, hat⟩ := gl_loop_sites p hp o ho
    have hs := Res.calls_sites (by rw [hbL]; exact hsb) hw c hc
    simp only [hcf, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hs
    obtain ⟨hargs, -⟩ := hs
    -- not the path's last call: the layer is no loop, so the header names its frame
    have hH := (hr.kidHdr I hI _ σI bufsI kidsI hIt _ hfI es vs hw i c hci).2
      (by rw [not_loop_of (gl_loopsB.2 p hp o ho).1 hfI]; simp)
    -- the stream at the layer's frame, its parameter `6`
    obtain ⟨hstLt, hstW⟩ :=
      param_mem hr hI hIt hfI (k := valf% «gkr_layer» "stream") (by rw [hpL, glParams_eq]; simp)
    simp only [hpL, glParams_eq, List.getElem_cons_succ, List.getElem_cons_zero] at hstW
    -- the layer's slot and its head record
    obtain ⟨m, q, h3, hm, h4, h5, hsl, hroom⟩ := glQ_all hr I hI p hp o ho σI bufsI kidsI hIt
    obtain ⟨args, rets, hv⟩ := inst_valid' hr hI hIt
    obtain ⟨hpI, hbK⟩ := Res.holds_of_valid hr.fs_pos hv hfI
    obtain ⟨-, hrec, -⟩ := gl_cursS hp ho hm hfI hpL hbL hw hh
      (holdsList_mono (fun _ _ _ h ↦ Res.KidRel.rel h) fnI.body id (fun _ h ↦ h) hbK) h3 h4 h5 hsl
    have hc0 : σI (.n (glA0 p)) = 1 := by
      have hw2 := hw
      rw [hbL] at hw2
      have := hh _ (topAtoms_on_path hw2 (List.contains_iff_mem.mp hat))
      simpa [Ev.Holds, Atom.Holds, LeanVM.Guest.B1.word_one] using this
    have hhd : J.hdr.2 = ofK (addressOfIndex I.fp) := by rw [hhdr, hH]
    obtain ⟨rest, hrest⟩ := glLoopArgs_eq p
    rw [hargs, hrest] at hpar
    simp only [List.map_cons, List.cons.injEq] at hpar
    obtain ⟨p0, p1, p2, -⟩ := hpar
    refine ⟨I.fp, 0, m, q + 8 * p, hhd, hstLt, by rw [p0, hc0, pow_zero], by rw [p1, h3], Nat.zero_le _, hm,
      ?_, by omega⟩
    have h0 := hrec 0 (Nat.zero_le _)
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero] at h0
    rw [mul_assoc, ← pow_add] at h0
    rw [p2, p0, hc0, one_pow, mul_one, hstW]
    exact h0
  · -- the loop's tail call
    subst h
    obtain rfl := Option.some.inj (hfI.symm.trans hfn)
    obtain ⟨i0, p0, prest, hps, hargs, hi0, hH⟩ := loop_tail_hdr hr hfI hlp hnc hI hIt hw hh hci hcf
    rw [hp', glLoopParams_eq] at hps
    obtain ⟨rfl, rfl⟩ := List.cons.inj hps
    rw [hargs] at hpar
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at hpar
    obtain ⟨p0, p1, p2, -⟩ := hpar
    -- the iteration's cursor
    obtain ⟨a, kI, m, q, hhdI, haLt, h0I, h1I, hkm, hm, hldI, hroomI⟩ := hQI p hp o ho σI bufsI kidsI hIt
    obtain ⟨-, hnext⟩ := gll_next hp ho hb' hw hh hldI
    refine ⟨a, kI + 1, m, q + 32, by rw [hhdr, hH, hhdI], haLt, ?_, by rw [p1, h1I], by omega, hm, ?_, by omega⟩
    · rw [p0, hi0, h0I, ← gen_pow_eq_ofK, ← pow_add]
    · rw [p2, p0, hi0, ← gen_pow_eq_ofK, pow_one, pow_add,
        ← mul_assoc (refMem r.img (a + (argBase + valf% «gkr_layer» "stream")))]
      exact hnext

/-- **A layer's loop's cursor at every honest instance.** -/
theorem glLQ_all (hr : r.Ok) : ∀ J ∈ honestInsts coreProgram r.fs r.H r.hdr r.T, GlLQ r J := by
  refine insts_all hr (glLQ_step hr) fun J hroot ↦ ?_
  intro p hp o ho σ bufs kids hJt
  have := hroot _ _ _ _ hJt
  interval_cases p <;> interval_cases o <;> exact absurd this (by decide)

end

end LeanVM.Guest.EndExec