/-
  Rv64mcFaithful.ProofF.Alloc.RustAlloc

  **`__rust_alloc` is total** on any program holding its template, on the image's allocator (`RustAllocSpecT`,
  `Hyps.lean`): it calls `allocate_first_fit(sp + 8, &ALLOCATOR.holes, align, size)` (`AffSpecT`), halts with
  `ABORT` where the result is `Err` (`HaltH`; then `galloc` fails, `alloc_site_err`), else adds the aligned size to
  `used` and returns the pointer (`alloc_site`).

  ## Main definitions

  * `args4`, `affR`, `mem0`: the callee's arguments and the memory at the call

  ## Main results

  * `not_affW`: the caller's saved words are outside `allocate_first_fit`'s write set
  * `total`, `total_image`
-/

import Rv64mcFaithful.ProofF.Heap.Step
import Rv64mc.GenF.Tmpl.Rustc.RustAlloc
import Rv64mc.TacticH.SymTH
import Rv64mc.GenF.Link.Misc
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitImage

namespace Rv64mc.ProofF.Alloc.RustAlloc

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffW AffPost)
open Rv64mc.GenF.Rustc.RustAlloc (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat}

/-- A register file naming only a call's four arguments, for the callee lemmas' `regs`. -/
def args4 (a0 a1 a2 a3 : Word) : Reg → Word
  | .x10 => a0
  | .x11 => a1
  | .x12 => a2
  | .x13 => a3
  | _ => 0

/-- `allocate_first_fit`'s arguments at the call: the result at `sp + 8`, `&ALLOCATOR.holes`, the alignment and the
size. -/
def affR (L : Link) (top : Word) (regs : Reg → Word) : Reg → Word :=
  args4 (top + 18446744073709551576#64) (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64) (regs .x11) (regs .x10)

/-- The memory at the call: `ra` and `s0` saved. -/
def mem0 (m : MachineState) (top ret s0 : Word) : MachineState :=
  (m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64) s0

/-- `t - k` as a number, `c` the word `-k`. -/
theorem toNat_neg {t c : Word} {k : Nat} (hc : c.toNat + k = 2 ^ 64) (hk : k ≤ t.toNat) :
    (t + c).toNat = t.toNat - k := by
  rw [BitVec.toNat_add]; omega

/-- **A word above `allocate_first_fit`'s result slot, `self`'s word and the holes is outside its write set.** -/
theorem not_affW {hs : List Hole} {R : Reg → Word} {M : MachineState} {a : Word}
    (h0 : (R .x10).toNat + 24 ≤ a.toNat) (h1 : (R .x11).toNat + 16 ≤ a.toNat) (h2 : ∀ g ∈ hs, g.stop ≤ a.toNat) :
    ¬ AffW hs R M a := by
  have := a.isLt
  have t8 : (8 : Word).toNat = 8 := rfl
  have t16 : (16 : Word).toNat = 16 := rfl
  rintro (h | h | h | h | ⟨g, hg, hm⟩)
  · subst h; omega
  · have e := congrArg BitVec.toNat h; rw [BitVec.toNat_add, t8] at e; omega
  · have e := congrArg BitVec.toNat h; rw [BitVec.toNat_add, t16] at e; omega
  · have e := congrArg BitVec.toNat h; rw [BitVec.toNat_add, t8] at e; omega
  · have := h2 g hg
    simp only [Hole.Mem] at hm
    omega

set_option rv_sym.heap true in
/-- **`__rust_alloc` is total**, with its 48 bytes of frame. -/
theorem total (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    (hn : 48 ≤ need) (hF : AffSpecT env p L.allocateFirstFit.idx) (hH : HaltH env p L.halt.idx) :
    RustAllocSpecT env p i need := by
  intro hae h live
  have hO := offs_of_image hae
  have hF' := hF h.list.holes
  have hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans hD
  obtain ⟨i1, -, i3, i4, -, i6, -⟩ := imgFacts hae
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have eA8 : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = env.alloc.heap + 8 := by
    rw [hA8, i1]; rfl
  rv_autoTH hp stop [] with [hL] using [hF', hH]
  all_goals obtain ⟨w1, w2, -, -, -, -, w7, w8, -⟩ := hpre_18.winFacts
  all_goals have e8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := toNat_neg rfl (by omega)
  all_goals have e16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := toNat_neg rfl (by omega)
  all_goals have e24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := toNat_neg rfl (by omega)
  all_goals have e32 : (top + 18446744073709551584#64).toNat = top.toNat - 32 := toNat_neg rfl (by omega)
  all_goals have e40 : (top + 18446744073709551576#64).toNat = top.toNat - 40 := toNat_neg rfl (by omega)
  all_goals have hM : AllocAt env.alloc (mem0 m top ret (regs .x8)) h live :=
              allocAt_keep (W := fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat)
                ⟨⟨hpre_5, hpre_6, hpre_7, hpre_8⟩, hpre_9, hpre_10, hpre_11, hpre_12, hpre_13, hpre_14⟩
                (((FrameW.refl _ _).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩)
                fun a ha => ⟨by omega, by omega⟩
  -- `allocate_first_fit`'s precondition
  · have := hM.2.2.2.2.2.2
    rw [i3, i4, i6] at this
    rw [eA8]; convert this using 2
    rfl
  · exact fun g hg => by have := (holesOk_of_canon hpre_7).1 g hg; rw [hpre_5, hpre_6] at this; exact this
  · exact (holesOk_of_canon hpre_7).2
  -- after the call
  all_goals have hpost : AffPost h.list.holes (affR L top regs) (mem0 m top ret (regs .x8)) r1 m1 := by
              unfold AffPost affR args4; exact hret1_16
  all_goals have hfr : FrameW (AffW h.list.holes (affR L top regs) (mem0 m top ret (regs .x8)))
                (mem0 m top ret (regs .x8)) m1 := hret1_14
  all_goals have hs8 : (top + 18446744073709551584#64).toNat = (affR L top regs .x10).toNat + 8 := by
              show _ = (top + 18446744073709551576#64).toNat + 8; rw [e32, e40]; omega
  all_goals have hnot : ∀ a : Word, top.toNat - 16 ≤ a.toNat →
                ¬ AffW h.list.holes (affR L top regs) (mem0 m top ret (regs .x8)) a := fun a ha =>
              not_affW (by show (top + 18446744073709551576#64).toNat + 24 ≤ _; omega)
                (by show (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat + 16 ≤ _; omega)
                fun g hg => by have := (hpre_7.hole g hg).2.2.2.2; rw [hpre_6] at this; omega
  -- `Err`: `galloc` fails
  · have := alloc_site_err (s8 := top + 18446744073709551584#64) hpre_15 hpost hs8 hc
    simp only [affR, args4] at this
    exact this
  -- `Ok`: the allocator after `used +=`
  all_goals obtain ⟨q, g', hg, hq, hAt, -, -, -, hst⟩ := alloc_site (r' := r1) (sp := top)
                  (a := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (s := top + 18446744073709551592#64) hO hM (le_refl _)
                  (by show _ = _; exact eA8) (by show _ ≤ (top + 18446744073709551576#64).toNat; omega)
                  (by show (top + 18446744073709551576#64).toNat + 24 ≤ _; omega) hpre_15 hfr hpost hs8 hc eA
                  (by show _ = (top + 18446744073709551576#64).toNat + 16; rw [e24, e40]; omega) rfl
  · rw [Tactic.rf_get_x1]
    have n1 : top + 18446744073709551608#64 ≠ L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo :=
      Tactic.ne_of_toNat (by rw [e8, eA]; omega)
    have n2 : top + 18446744073709551608#64 ≠ top + 18446744073709551600#64 :=
      Tactic.ne_of_toNat (by rw [e8, e16]; omega)
    have k1 := hfr (top + 18446744073709551608#64) (hnot _ (by rw [e8]; omega))
    rw [MachineState.getMem_setMem_ne n1, k1, mem0, MachineState.getMem_setMem_ne n2, MachineState.getMem_setMem_eq]
  · rw [hfr _ (hnot _ (by omega)), mem0, MachineState.getMem_setMem_eq]
  · intro a ha
    have hns : ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) := fun hs =>
      ha (HeapW.stack hs.1 (by rw [hpre_2]; exact hs.2))
    rw [hst a fun hs => ha (StepW.heapW hs (fun b hb _ => hb) (by rw [hpre_2])), mem0,
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  · have hg' : galloc h (regs .x10).toNat (regs .x11).toNat = some (q, g') := hg
    rw [hg']
    exact ⟨hq, hAt.2⟩

open MachineChecked.RiscV.Lift in
/-- **`__rust_alloc` of the faithful image is total**, from `halt`'s contract, with at least its 48 bytes of
stack. -/
theorem total_image (env : EnvH) {need : Nat} (hn : 48 ≤ need)
    (hH : HaltH env (liftProg GenF.fns) GenF.Idx.VerifierRv64.Halt) :
    RustAllocSpecT env (liftProg GenF.fns) GenF.Idx.Rustc.RustAlloc need :=
  total GenF.Rustc.RustAlloc.tmpl_eq GenF.Rustc.RustAlloc.wf rfl hn (AllocateFirstFit.total_image env) hH

end Rv64mc.ProofF.Alloc.RustAlloc

/-- info: 'Rv64mc.ProofF.Alloc.RustAlloc.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Alloc.RustAlloc.total

/-- info: 'Rv64mc.ProofF.Alloc.RustAlloc.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Alloc.RustAlloc.total_image
