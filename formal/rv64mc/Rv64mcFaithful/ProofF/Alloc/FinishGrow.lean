/-
  Rv64mcFaithful.ProofF.Alloc.FinishGrow

  **`RawVecInner::finish_grow` is total** on any program holding its template, on the image's allocator
  (`FinishGrowSpecT`, `Hyps.lean`), with its 96 bytes of frame. The overflow check (`mulhu`, then the size against
  `isize::MAX - (align - 1)`) is `GrowOvf` exactly (`size_ok`, `size_ovf`); on overflow `Err(CapacityOverflow)`.
  Else, with no old buffer, an inlined `__rust_alloc` (`allocate_first_fit`, `AffSpecT`, with `used` raised:
  `Heap.alloc_site`); with one, the default `realloc`: the allocation, `memcpy` of the old bytes (`MemcpyH`, a
  hypothesis), `deallocate` of the old block (`DeallocSpecTC`, with `used` lowered: `Heap.dealloc_site`), each step on
  the model's ghost. An allocation that fails halts (`HaltH`, a hypothesis); `deallocate` never stops on a block in
  use (`deallocStop_false`). The path with no old buffer and a zero size is unreachable (both sizes are positive).

  ## Main definitions

  * `dregs`, `dreg`, `mem9`, `affA`, `affA1`: the callees' arguments and the memory at the calls

  ## Main results

  * `size_ok`, `size_ovf`, `ult_eval_false`: the overflow check
  * `post_ovf`, `post_ok`: `FinishGrowPost` from its parts
  * `not_deallocW`: a word above the heap and the static is outside `deallocate`'s write set
  * `total`, `total_image`
-/

import Rv64mcFaithful.ProofF.Alloc.GrowCommon
import Rv64mcFaithful.ProofF.Alloc.RustAlloc
import Rv64mcFaithful.ProofF.BytecodeNew.Defs
import Rv64mc.Proof.Runtime.FinishGrow
import Rv64mc.GenF.Tmpl.Alloc.RawVec.RawVecInner.FinishGrow
import Rv64mc.GenF.Link.Alloc.RawVec
import Rv64mcFaithful.ProofF.Alloc.DeallocateImage

namespace Rv64mc.ProofF.Alloc.FinishGrow

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.Grow
open Rv64mc.ProofF.Alloc.RustAlloc (args4 not_affW)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffW AffPost)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.BytecodeNew (MemcpyH)
open Rv64mc.GenF.Alloc.RawVec.RawVecInner.FinishGrow (Link tmpl)

open Rv64mc.Proof.Runtime.FinishGrow (ult_or_zero mulhu_toNat bytes_ok)

/-- **The overflow check passes**: the new size is exact, and no overflow. -/
theorem size_ok {a b al : Word}
    (h : (BinOp.ult.eval 0#64 (BinOp.mulhu.eval a b) ||| BinOp.ult.eval (9223372036854775808#64 - al) (a * b)) = 0#64)
    (h0 : 0 < al.toNat) (h1 : al.toNat ≤ 8) :
    (a * b).toNat = a.toNat * b.toNat ∧ (a * b).toNat + al.toNat ≤ 2 ^ 63 ∧ ¬ GrowOvf b.toNat al.toNat a.toNat := by
  obtain ⟨g1, g2⟩ := ult_or_zero h
  obtain ⟨e, -⟩ := bytes_ok h h0 (by omega)
  rw [BitVec.toNat_sub, show (9223372036854775808#64 : Word).toNat = 2 ^ 63 from rfl] at g2
  unfold GrowOvf
  exact ⟨e, by omega, by omega⟩

/-- A false `sltu` is `0`. -/
theorem ult_eval_false {x y : Word} (h : ¬ x.ult y) : BinOp.ult.eval x y = 0#64 := by
  unfold BinOp.eval; simp [h]

/-- **The overflow check fails**: the new size, in `Nat`, overflows. -/
theorem size_ovf {a b al : Word}
    (h : ¬ (BinOp.ult.eval 0#64 (BinOp.mulhu.eval a b) ||| BinOp.ult.eval (9223372036854775808#64 - al) (a * b)) =
      0#64) (h0 : 0 < al.toNat) (h1 : al.toNat ≤ 8) : GrowOvf b.toNat al.toNat a.toNat := by
  unfold GrowOvf
  by_contra hn
  apply h
  have hlt : a.toNat * b.toNat < 2 ^ 64 := by omega
  have e : (a * b).toNat = a.toNat * b.toNat := by rw [BitVec.toNat_mul, Nat.mod_eq_of_lt hlt]
  have hm : (BinOp.mulhu.eval a b).toNat = 0 := by rw [mulhu_toNat]; exact Nat.div_eq_of_lt hlt
  have t63 : (9223372036854775808#64 : Word).toNat = 2 ^ 63 := rfl
  have t0 : (0#64 : Word).toNat = 0 := rfl
  have u1 : ¬ (0#64 : Word).ult (BinOp.mulhu.eval a b) := by
    rw [BitVec.ult, decide_eq_true_eq, hm, t0]; omega
  have u2 : ¬ (9223372036854775808#64 - al).ult (a * b) := by
    rw [BitVec.ult, decide_eq_true_eq, e, BitVec.toNat_sub, t63]
    omega
  rw [ult_eval_false u1, ult_eval_false u2, BitVec.or_self]

/-- `finish_grow`'s postcondition on overflow. -/
theorem post_ovf {env : EnvH} {h : LHeap} {regs r : Reg → Word} {m m' : MachineState}
    (ho : GrowOvf (regs .x13).toNat (regs .x14).toNat (regs .x15).toNat)
    (h1 : memNat m' (regs .x10).toNat = 1) (h2 : memNat m' ((regs .x10).toNat + 8) = 0)
    (h3 : AllocMem env.alloc m' h) : FinishGrowPost env h regs m r m' := by
  unfold FinishGrowPost; simp only [ho, ↓reduceIte]; exact ⟨h1, h2, h3⟩

/-- `finish_grow`'s postcondition on `Ok`. -/
theorem post_ok {env : EnvH} {h h' : LHeap} {regs r : Reg → Word} {m m' : MachineState} {q : Nat}
    (ho : ¬ GrowOvf (regs .x13).toNat (regs .x14).toNat (regs .x15).toNat) (hs : fgStep h regs = some (q, h'))
    (h1 : memNat m' (regs .x10).toNat = 0) (h2 : memNat m' ((regs .x10).toNat + 8) = q)
    (h3 : memNat m' ((regs .x10).toNat + 16) = (regs .x15).toNat * (regs .x13).toNat)
    (h4 : AllocMem env.alloc m' h')
    (h5 : Copied m m' (regs .x12).toNat q ((regs .x15).toNat * (regs .x11).toNat)) :
    FinishGrowPost env h regs m r m' := by
  unfold FinishGrowPost; simp only [ho, ↓reduceIte, hs]; exact ⟨h1, h2, h3, h4, h5⟩

/-- `deallocate`'s arguments at the call, and the stack pointer. -/
def dregs (sp a0 a1 a2 a3 : Word) : Reg → Word
  | .x2 => sp
  | .x10 => a0
  | .x11 => a1
  | .x12 => a2
  | .x13 => a3
  | _ => 0

/-- `deallocate`'s arguments in `finish_grow`'s realloc: `&ALLOCATOR.holes`, the old block, its alignment and
size. -/
def dreg (L : Link) (top : Word) (regs : Reg → Word) : Reg → Word :=
  dregs (top + 18446744073709551520#64) (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64) (regs .x12) (regs .x14)
    (regs .x15 * regs .x11)

/-- The memory at the calls: the nine saved registers. -/
def mem9 (m : MachineState) (top ret : Word) (regs : Reg → Word) : MachineState :=
  ((((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64) (regs .x8)).setMem
    (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64) (regs .x18)).setMem
    (top + 18446744073709551576#64) (regs .x19)).setMem (top + 18446744073709551568#64) (regs .x20)).setMem
    (top + 18446744073709551560#64) (regs .x21)).setMem (top + 18446744073709551552#64) (regs .x22)).setMem
    (top + 18446744073709551544#64) (regs .x23)

/-- `allocate_first_fit`'s arguments in the realloc: the result at `sp`, `&ALLOCATOR.holes`, the alignment, the new
size. -/
def affA (L : Link) (top : Word) (regs : Reg → Word) : Reg → Word :=
  args4 (top + 18446744073709551520#64) (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64) (regs .x14) (regs .x15 * regs .x13)

/-- The same in the fresh allocation (the second `auipc` pair of `ALLOCATOR`). -/
def affA1 (L : Link) (top : Word) (regs : Reg → Word) : Reg → Word :=
  args4 (top + 18446744073709551520#64) (L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo + 8#64) (regs .x14)
    (regs .x15 * regs .x13)

/-- **A word above the heap and the allocator's static, at or above `deallocate`'s stack, is outside its write
set.** -/
theorem not_deallocW {env : EnvH} {M M' : MachineState} {g : LHeap} {lv : List Hole} {regs : Reg → Word}
    {a : Word} (hA : AllocAt env.alloc M g lv) (hb : freed regs ∈ lv) (h2 : (regs .x2).toNat ≤ a.toNat)
    (h10 : (regs .x10).toNat = env.alloc.heap + 8) (ht : env.alloc.top ≤ a.toNat)
    (hs : env.alloc.heap + env.alloc.statSize ≤ a.toNat) (hss : 16 < env.alloc.statSize) :
    ¬ DeallocW env g.list regs M' a := by
  have hc := hA.1.2.2.1
  have htp := hA.1.2.1
  have hst := env.stat_le_stack
  have hsl := env.stackLimit.isLt
  obtain ⟨-, -, hfo, -, -, -, -, -, -⟩ := env.alloc_fields
  have h16 := hfo env.alloc.firstNextOff (by simp)
  rintro (h | h | ⟨g', hg, hm⟩ | hm | ⟨l', hl, g', hg, hm⟩)
  · omega
  · have e := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, h10, show (8 : Word).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)] at e; omega
  · have := hc.hole g' hg; simp only [Hole.Mem, Hole.stop] at hm this; omega
  · have := hc.block _ hb; simp only [Hole.Mem, Hole.stop] at hm this; omega
  · obtain ⟨l'', hd, hc', -, ht'⟩ := deallocate_canon g.list lv _ hc hb
    simp only [freed] at hd
    rw [hd, Option.some.injEq] at hl
    subst hl
    have := hc'.hole g' hg; simp only [Hole.Mem, Hole.stop] at hm this; omega

/-- Reads of the saved registers through `mem9`'s stores. -/
macro "slot_simp" : tactic => `(tactic|
  simp (disch := (apply Tactic.ne_of_toNat; omega)) only [mem9, MachineState.getMem_setMem_ne,
    MachineState.getMem_setMem_eq])

-- measured between 2M and 3M (bisected); the executor over 97 instructions, four calls and 28 continuations
set_option maxHeartbeats 4500000 in
set_option rv_sym.heap true in
/-- **`finish_grow` is total**, with its 96 bytes of frame above `memcpy`'s and `deallocate`'s. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i need needM needD : Nat} {L : Link}
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    (hD1 : L.d_ALLOCATOR_1.addr = 0xa0002008#64) (hnM : 96 + needM ≤ need) (hnD : 96 + needD ≤ need)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hM : MemcpyH env p L.memcpy.idx needM)
    (hDe : DeallocSpecTC env p L.deallocate.idx needD) (hH : HaltH env p L.halt.idx) :
    FinishGrowSpecT env p i need := by
  intro hae h live
  have hF' := hF h.list.holes
  have I := imgFacts hae
  have hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans hD
  have hA18 : L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo = 0xa0002008#64 := hL.d_ALLOCATOR_1.trans hD1
  rv_autoTH hp stop [113] with [hL] using [hF', hM, hH]
  all_goals obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, -⟩ := hpre_24.winFacts
  all_goals obtain ⟨i1, i2, i3, i4, -, i6, -⟩ := I
  all_goals have hA : AllocAt env.alloc m h live :=
              ⟨⟨hpre_5, hpre_6, hpre_7, hpre_8⟩, hpre_9, hpre_10, hpre_11, hpre_12, hpre_13, hpre_14⟩
  all_goals have hal := Nat.le_of_dvd (by decide) hpre_18
  all_goals have hal0 := Nat.pos_of_dvd_of_pos hpre_18 (by decide)
  all_goals have e8 := toNat_neg (t := top) (c := 18446744073709551608#64) (k := 8) rfl (by omega)
  all_goals have e16 := toNat_neg (t := top) (c := 18446744073709551600#64) (k := 16) rfl (by omega)
  all_goals have e24 := toNat_neg (t := top) (c := 18446744073709551592#64) (k := 24) rfl (by omega)
  all_goals have e32 := toNat_neg (t := top) (c := 18446744073709551584#64) (k := 32) rfl (by omega)
  all_goals have e40 := toNat_neg (t := top) (c := 18446744073709551576#64) (k := 40) rfl (by omega)
  all_goals have e48 := toNat_neg (t := top) (c := 18446744073709551568#64) (k := 48) rfl (by omega)
  all_goals have e56 := toNat_neg (t := top) (c := 18446744073709551560#64) (k := 56) rfl (by omega)
  all_goals have e64 := toNat_neg (t := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
  all_goals have e72 := toNat_neg (t := top) (c := 18446744073709551544#64) (k := 72) rfl (by omega)
  all_goals have e80 := toNat_neg (t := top) (c := 18446744073709551536#64) (k := 80) rfl (by omega)
  all_goals have e88 := toNat_neg (t := top) (c := 18446744073709551528#64) (k := 88) rfl (by omega)
  all_goals have e96 := toNat_neg (t := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  all_goals have h0 : FrameW (Below env top) m (mem9 m top ret regs) :=
              (((((((((FrameW.refl _ _).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩).setMem
                ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩).setMem
                ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩).setMem
                ⟨by omega, by omega⟩
  all_goals have hM : AllocAt env.alloc (mem9 m top ret regs) h live :=
              allocAt_keep hA h0 fun a ha => ⟨by unfold Below at ha; omega, by unfold Below at ha; omega⟩
  · exfalso
    have := congrArg BitVec.toNat hc
    rw [(size_ok hc_1 hal0 hal).1, show (0#64 : Word).toNat = 0 from rfl] at this
    have := Nat.mul_pos hpre_19 hpre_20
    omega
  · exfalso
    have := congrArg BitVec.toNat hc
    rw [(size_ok hc_1 hal0 hal).1, show (0#64 : Word).toNat = 0 from rfl] at this
    have := Nat.mul_pos hpre_19 hpre_20
    omega
  · have := hM.2.2.2.2.2.2
    rw [i3, i4, show env.alloc.heap + env.alloc.firstNextOff =
        (L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo + 8#64).toNat + 8 by
      rw [hA18, i6, i1]; rfl] at this
    exact this
  · exact fun g hg => by have := (holesOk_of_canon hpre_7).1 g hg; rw [hpre_5, hpre_6] at this; exact this
  · exact (holesOk_of_canon hpre_7).2
  · exact (size_ok hc_1 hal0 hal).2.1
  · exact (size_ok hc_1 hal0 hal).2.2
  · have hpost : AffPost h.list.holes (affA1 L top regs)
        (mem9 m top ret regs) r1 m1 := by
      unfold AffPost; simp only [affA1, args4]; exact hret1_16
    have hs8 : (top + 18446744073709551528#64).toNat = (top + 18446744073709551520#64).toNat + 8 := by
      rw [e88, e96]; omega
    have hn := alloc_site_err (s8 := top + 18446744073709551528#64) hpre_18 hpost hs8 hc
    simp only [affA1, args4, (size_ok hc_1 hal0 hal).1] at hn
    unfold fgStep growStep
    simp only [show (regs .x11).toNat = 0 by rw [hc_2]; rfl, ↓reduceIte]; exact hn
  · have hpost : AffPost h.list.holes (affA1 L top regs)
        (mem9 m top ret regs) r1 m1 := by
      unfold AffPost; simp only [affA1, args4]; exact hret1_16
    have hfr : FrameW (AffW h.list.holes (affA1 L top regs) (mem9 m top ret regs)) (mem9 m top ret regs) m1 := hret1_14
    have hs8 : (top + 18446744073709551528#64).toNat = (top + 18446744073709551520#64).toNat + 8 := by
      rw [e88, e96]; omega
    have eA1 : (L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo).toNat = env.alloc.heap := by rw [hA18, i1]; rfl
    have eA18 : (L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo + 8#64).toNat = env.alloc.heap + 8 := by
      rw [hA18, i1]; rfl
    have hhs : ∀ g ∈ h.list.holes, g.stop ≤ env.alloc.top := fun g hg => by
      have := (hpre_7.hole g hg).2.2.2.2; rw [hpre_6] at this; exact this
    have hsl : ∀ a : Word, top.toNat - 72 ≤ a.toNat → a.toNat + 8 ≤ top.toNat →
        m1.getMem a = (mem9 m top ret regs).getMem a :=
      fun a h1 h2 => hfr a (not_affW (by show (top + 18446744073709551520#64).toNat + 24 ≤ _; omega)
        (by show (L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo + 8#64).toNat + 16 ≤ _; omega)
        fun g hg => by have := hhs g hg; omega)
    have hnA : ∀ a : Word, top.toNat - 72 ≤ a.toNat → a ≠ L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo :=
      fun a h1 => Tactic.ne_of_toNat (by rw [eA1]; omega)
    obtain ⟨q, g', hg, hq, hAt, -, -, -, hst⟩ := alloc_site (r' := r1) (sp := top)
      (a := L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo) (s := top + 18446744073709551536#64)
      (offs_of_image hae) hM (le_refl _) eA18 (by show _ ≤ (top + 18446744073709551520#64).toNat; omega)
      (by show (top + 18446744073709551520#64).toNat + 24 ≤ _; omega) hpre_18 hfr hpost hs8 hc eA1
      (by show _ = (top + 18446744073709551520#64).toNat + 16; rw [e80, e96]; omega) rfl
    obtain ⟨hsz, hsz2, hov⟩ := size_ok hc_1 hal0 hal
    have hx16 := hpre_16; rw [hpre_2] at hx16
    have ex8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := by
      rw [BitVec.toNat_add, show (8#64 : Word).toNat = 8 from rfl]; omega
    have ex16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := by
      rw [BitVec.toNat_add, show (16#64 : Word).toNat = 16 from rfl]; omega
    rw [Tactic.rf_get_x1, MachineState.getMem_setMem_ne (hnA _ (by omega)), hsl _ (by omega) (by omega)]
    slot_simp
  · have hpost : AffPost h.list.holes (affA1 L top regs)
        (mem9 m top ret regs) r1 m1 := by
      unfold AffPost; simp only [affA1, args4]; exact hret1_16
    have hfr : FrameW (AffW h.list.holes (affA1 L top regs) (mem9 m top ret regs)) (mem9 m top ret regs) m1 := hret1_14
    have hs8 : (top + 18446744073709551528#64).toNat = (top + 18446744073709551520#64).toNat + 8 := by
      rw [e88, e96]; omega
    have eA1 : (L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo).toNat = env.alloc.heap := by rw [hA18, i1]; rfl
    have eA18 : (L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo + 8#64).toNat = env.alloc.heap + 8 := by
      rw [hA18, i1]; rfl
    have hhs : ∀ g ∈ h.list.holes, g.stop ≤ env.alloc.top := fun g hg => by
      have := (hpre_7.hole g hg).2.2.2.2; rw [hpre_6] at this; exact this
    have hsl : ∀ a : Word, top.toNat - 72 ≤ a.toNat → a.toNat + 8 ≤ top.toNat →
        m1.getMem a = (mem9 m top ret regs).getMem a :=
      fun a h1 h2 => hfr a (not_affW (by show (top + 18446744073709551520#64).toNat + 24 ≤ _; omega)
        (by show (L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo + 8#64).toNat + 16 ≤ _; omega)
        fun g hg => by have := hhs g hg; omega)
    have hnA : ∀ a : Word, top.toNat - 72 ≤ a.toNat → a ≠ L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo :=
      fun a h1 => Tactic.ne_of_toNat (by rw [eA1]; omega)
    obtain ⟨q, g', hg, hq, hAt, -, -, -, hst⟩ := alloc_site (r' := r1) (sp := top)
      (a := L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo) (s := top + 18446744073709551536#64)
      (offs_of_image hae) hM (le_refl _) eA18 (by show _ ≤ (top + 18446744073709551520#64).toNat; omega)
      (by show (top + 18446744073709551520#64).toNat + 24 ≤ _; omega) hpre_18 hfr hpost hs8 hc eA1
      (by show _ = (top + 18446744073709551520#64).toNat + 16; rw [e80, e96]; omega) rfl
    obtain ⟨hsz, hsz2, hov⟩ := size_ok hc_1 hal0 hal
    have hx16 := hpre_16; rw [hpre_2] at hx16
    have ex8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := by
      rw [BitVec.toNat_add, show (8#64 : Word).toNat = 8 from rfl]; omega
    have ex16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := by
      rw [BitVec.toNat_add, show (16#64 : Word).toNat = 16 from rfl]; omega
    refine ⟨Tactic.rf_get_x2 .., (Tactic.rf_get_x8 ..).trans ?_, (Tactic.rf_get_x9 ..).trans ?_,
      (Tactic.rf_get_x18 ..).trans ?_, (Tactic.rf_get_x19 ..).trans ?_, (Tactic.rf_get_x20 ..).trans ?_,
      (Tactic.rf_get_x21 ..).trans ?_, (Tactic.rf_get_x22 ..).trans ?_, (Tactic.rf_get_x23 ..).trans ?_,
      Tactic.rf_get_x24 .., Tactic.rf_get_x25 .., Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩
    all_goals
      (try rw [MachineState.getMem_setMem_ne (hnA _ (by omega))])
      rw [hsl _ (by omega) (by omega)]
      slot_simp
  · have hpost : AffPost h.list.holes (affA1 L top regs)
        (mem9 m top ret regs) r1 m1 := by
      unfold AffPost; simp only [affA1, args4]; exact hret1_16
    have hfr : FrameW (AffW h.list.holes (affA1 L top regs) (mem9 m top ret regs)) (mem9 m top ret regs) m1 := hret1_14
    have hs8 : (top + 18446744073709551528#64).toNat = (top + 18446744073709551520#64).toNat + 8 := by
      rw [e88, e96]; omega
    have eA1 : (L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo).toNat = env.alloc.heap := by rw [hA18, i1]; rfl
    have eA18 : (L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo + 8#64).toNat = env.alloc.heap + 8 := by
      rw [hA18, i1]; rfl
    have hhs : ∀ g ∈ h.list.holes, g.stop ≤ env.alloc.top := fun g hg => by
      have := (hpre_7.hole g hg).2.2.2.2; rw [hpre_6] at this; exact this
    have hsl : ∀ a : Word, top.toNat - 72 ≤ a.toNat → a.toNat + 8 ≤ top.toNat →
        m1.getMem a = (mem9 m top ret regs).getMem a :=
      fun a h1 h2 => hfr a (not_affW (by show (top + 18446744073709551520#64).toNat + 24 ≤ _; omega)
        (by show (L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo + 8#64).toNat + 16 ≤ _; omega)
        fun g hg => by have := hhs g hg; omega)
    have hnA : ∀ a : Word, top.toNat - 72 ≤ a.toNat → a ≠ L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo :=
      fun a h1 => Tactic.ne_of_toNat (by rw [eA1]; omega)
    obtain ⟨q, g', hg, hq, hAt, -, -, -, hst⟩ := alloc_site (r' := r1) (sp := top)
      (a := L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo) (s := top + 18446744073709551536#64)
      (offs_of_image hae) hM (le_refl _) eA18 (by show _ ≤ (top + 18446744073709551520#64).toNat; omega)
      (by show (top + 18446744073709551520#64).toNat + 24 ≤ _; omega) hpre_18 hfr hpost hs8 hc eA1
      (by show _ = (top + 18446744073709551520#64).toNat + 16; rw [e80, e96]; omega) rfl
    obtain ⟨hsz, hsz2, hov⟩ := size_ok hc_1 hal0 hal
    have hx16 := hpre_16; rw [hpre_2] at hx16
    have ex8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := by
      rw [BitVec.toNat_add, show (8#64 : Word).toNat = 8 from rfl]; omega
    have ex16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := by
      rw [BitVec.toNat_add, show (16#64 : Word).toNat = 16 from rfl]; omega
    refine ((((h0.mono fun a ha => HeapW.stack ha.1 (by rw [hpre_2]; exact ha.2)).trans hst fun a ha =>
      StepW.heapW ha (fun b hb _ => hb) (by rw [hpre_2])).setMem (.inr (.inl (.inr (.inl rfl))))).setMem
      (.inr (.inl (.inr (.inr rfl))))).setMem (.inr (.inl (.inl rfl)))
  · have hpost : AffPost h.list.holes (affA1 L top regs)
        (mem9 m top ret regs) r1 m1 := by
      unfold AffPost; simp only [affA1, args4]; exact hret1_16
    have hfr : FrameW (AffW h.list.holes (affA1 L top regs) (mem9 m top ret regs)) (mem9 m top ret regs) m1 := hret1_14
    have hs8 : (top + 18446744073709551528#64).toNat = (top + 18446744073709551520#64).toNat + 8 := by
      rw [e88, e96]; omega
    have eA1 : (L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo).toNat = env.alloc.heap := by rw [hA18, i1]; rfl
    have eA18 : (L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo + 8#64).toNat = env.alloc.heap + 8 := by
      rw [hA18, i1]; rfl
    have hhs : ∀ g ∈ h.list.holes, g.stop ≤ env.alloc.top := fun g hg => by
      have := (hpre_7.hole g hg).2.2.2.2; rw [hpre_6] at this; exact this
    have hsl : ∀ a : Word, top.toNat - 72 ≤ a.toNat → a.toNat + 8 ≤ top.toNat →
        m1.getMem a = (mem9 m top ret regs).getMem a :=
      fun a h1 h2 => hfr a (not_affW (by show (top + 18446744073709551520#64).toNat + 24 ≤ _; omega)
        (by show (L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo + 8#64).toNat + 16 ≤ _; omega)
        fun g hg => by have := hhs g hg; omega)
    have hnA : ∀ a : Word, top.toNat - 72 ≤ a.toNat → a ≠ L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo :=
      fun a h1 => Tactic.ne_of_toNat (by rw [eA1]; omega)
    obtain ⟨q, g', hg, hq, hAt, -, -, -, hst⟩ := alloc_site (r' := r1) (sp := top)
      (a := L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo) (s := top + 18446744073709551536#64)
      (offs_of_image hae) hM (le_refl _) eA18 (by show _ ≤ (top + 18446744073709551520#64).toNat; omega)
      (by show (top + 18446744073709551520#64).toNat + 24 ≤ _; omega) hpre_18 hfr hpost hs8 hc eA1
      (by show _ = (top + 18446744073709551520#64).toNat + 16; rw [e80, e96]; omega) rfl
    obtain ⟨hsz, hsz2, hov⟩ := size_ok hc_1 hal0 hal
    have hx16 := hpre_16; rw [hpre_2] at hx16
    have ex8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := by
      rw [BitVec.toNat_add, show (8#64 : Word).toNat = 8 from rfl]; omega
    have ex16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := by
      rw [BitVec.toNat_add, show (16#64 : Word).toNat = 16 from rfl]; omega
    have hcap : (regs .x11).toNat = 0 := by rw [hc_2]; rfl
    have hstep : fgStep h regs = some (q, g') := by
      unfold fgStep growStep; simp only [hcap, ↓reduceIte]; simp only [affA1, args4, hsz] at hg; exact hg
    have hn1 : regs .x10 ≠ regs .x10 + 8#64 := fun he => by have := congrArg BitVec.toNat he; omega
    have hn2 : regs .x10 ≠ regs .x10 + 16#64 := fun he => by have := congrArg BitVec.toNat he; omega
    have hn3 : regs .x10 + 8#64 ≠ regs .x10 + 16#64 := fun he => by have := congrArg BitVec.toNat he; omega
    refine post_ok (r := regs) hov hstep ?_ ?_ ?_ ?_ ?_
    · rw [memNat_word (a := regs .x10) rfl, MachineState.getMem_setMem_eq]; rfl
    · rw [memNat_word (a := regs .x10 + 8#64) ex8, MachineState.getMem_setMem_ne (Ne.symm hn1),
        MachineState.getMem_setMem_ne hn3, MachineState.getMem_setMem_eq]; exact hq
    · rw [memNat_word (a := regs .x10 + 16#64) ex16, MachineState.getMem_setMem_ne (Ne.symm hn2),
        MachineState.getMem_setMem_eq, hsz]
    · refine (allocAt_keep (W := fun a => regs .x10 ≤ a ∧ False ∨ a = regs .x10 ∨ a = regs .x10 + 8#64 ∨
        a = regs .x10 + 16#64) hAt ((((FrameW.refl _ _).setMem (.inr (.inr (.inl rfl)))).setMem
        (.inr (.inr (.inr rfl)))).setMem (.inr (.inl rfl))) fun a ha => ?_).2
      rcases ha with ⟨-, ⟨⟩⟩ | rfl | rfl | rfl
      · omega
      · rw [ex8]; omega
      · rw [ex16]; omega
    · intro k hk; rw [hcap, Nat.mul_zero] at hk; omega
  · have := hM.2.2.2.2.2.2
    rw [i3, i4, show env.alloc.heap + env.alloc.firstNextOff =
        (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat + 8 by
      rw [hA8, i6, i1]; rfl] at this
    exact this
  · exact fun g hg => by have := (holesOk_of_canon hpre_7).1 g hg; rw [hpre_5, hpre_6] at this; exact this
  · exact (holesOk_of_canon hpre_7).2
  · exact (size_ok hc_1 hal0 hal).2.1
  · exact (size_ok hc_1 hal0 hal).2.2
  · have hpost : AffPost h.list.holes (affA L top regs)
        (mem9 m top ret regs) r3 m3 := by
      unfold AffPost; simp only [affA, args4]; exact hret3_16
    have hs8 : (top + 18446744073709551528#64).toNat = (top + 18446744073709551520#64).toNat + 8 := by
      rw [e88, e96]; omega
    have hn := alloc_site_err (s8 := top + 18446744073709551528#64) hpre_18 hpost hs8 hc
    simp only [affA, args4, (size_ok hc_1 hal0 hal).1] at hn
    unfold fgStep growStep
    simp only [show (regs .x11).toNat ≠ 0 from fun h0 => hc_2 (BitVec.eq_of_toNat_eq (by rw [h0]; rfl)),
      ↓reduceIte]
    unfold grealloc; rw [hn]; rfl
  · have hpost : AffPost h.list.holes (affA L top regs)
        (mem9 m top ret regs) r3 m3 := by
      unfold AffPost; simp only [affA, args4]; exact hret3_16
    have hfr : FrameW (AffW h.list.holes (affA L top regs) (mem9 m top ret regs)) (mem9 m top ret regs) m3 := hret3_14
    have hs8 : (top + 18446744073709551528#64).toNat = (top + 18446744073709551520#64).toNat + 8 := by
      rw [e88, e96]; omega
    have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
    have eA8 : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = env.alloc.heap + 8 := by
      rw [hA8, i1]; rfl
    obtain ⟨q, g1, hg, hq, hAt, hfresh, -, hbd, hst⟩ := alloc_site (r' := r3) (sp := top)
      (a := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (s := top + 18446744073709551536#64)
      (offs_of_image hae) hM (le_refl _) eA8 (by show _ ≤ (top + 18446744073709551520#64).toNat; omega)
      (by show (top + 18446744073709551520#64).toNat + 24 ≤ _; omega) hpre_18 hfr hpost hs8 hc eA
      (by show _ = (top + 18446744073709551520#64).toNat + 16; rw [e80, e96]; omega) rfl
    obtain ⟨hsz, hsz2, hov⟩ := size_ok hc_1 hal0 hal
    simp only [affA, args4, hsz] at hg hq hbd hfresh hAt
    have hcap0 : (regs .x11).toNat ≠ 0 := fun h0 => hc_2 (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
    have hmc := Nat.mul_le_mul_left (regs .x15).toNat hpre_21
    have hszc : (regs .x15 * regs .x11).toNat = (regs .x15).toNat * (regs .x11).toNat := by
      rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
    have hob := hpre_22 ⟨(regs .x12).toNat, alignSize ((regs .x15).toNat * (regs .x11).toNat)⟩
      (by simp [oldBlocks, hcap0])
    have hko := hpre_7.block _ hob
    have hla := le_alignSize' ((regs .x15).toNat * (regs .x11).toNat)
    have hlb := le_alignSize' ((regs .x15).toNat * (regs .x13).toNat)
    simp only [Hole.stop] at hko
    rw [hq]; exact hbd.1
  · have hpost : AffPost h.list.holes (affA L top regs)
        (mem9 m top ret regs) r3 m3 := by
      unfold AffPost; simp only [affA, args4]; exact hret3_16
    have hfr : FrameW (AffW h.list.holes (affA L top regs) (mem9 m top ret regs)) (mem9 m top ret regs) m3 := hret3_14
    have hs8 : (top + 18446744073709551528#64).toNat = (top + 18446744073709551520#64).toNat + 8 := by
      rw [e88, e96]; omega
    have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
    have eA8 : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = env.alloc.heap + 8 := by
      rw [hA8, i1]; rfl
    obtain ⟨q, g1, hg, hq, hAt, hfresh, -, hbd, hst⟩ := alloc_site (r' := r3) (sp := top)
      (a := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (s := top + 18446744073709551536#64)
      (offs_of_image hae) hM (le_refl _) eA8 (by show _ ≤ (top + 18446744073709551520#64).toNat; omega)
      (by show (top + 18446744073709551520#64).toNat + 24 ≤ _; omega) hpre_18 hfr hpost hs8 hc eA
      (by show _ = (top + 18446744073709551520#64).toNat + 16; rw [e80, e96]; omega) rfl
    obtain ⟨hsz, hsz2, hov⟩ := size_ok hc_1 hal0 hal
    simp only [affA, args4, hsz] at hg hq hbd hfresh hAt
    have hcap0 : (regs .x11).toNat ≠ 0 := fun h0 => hc_2 (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
    have hmc := Nat.mul_le_mul_left (regs .x15).toNat hpre_21
    have hszc : (regs .x15 * regs .x11).toNat = (regs .x15).toNat * (regs .x11).toNat := by
      rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
    have hob := hpre_22 ⟨(regs .x12).toNat, alignSize ((regs .x15).toNat * (regs .x11).toNat)⟩
      (by simp [oldBlocks, hcap0])
    have hko := hpre_7.block _ hob
    have hla := le_alignSize' ((regs .x15).toNat * (regs .x11).toNat)
    have hlb := le_alignSize' ((regs .x15).toNat * (regs .x13).toNat)
    simp only [Hole.stop] at hko
    rw [hq, hszc]; omega
  · have hpost : AffPost h.list.holes (affA L top regs)
        (mem9 m top ret regs) r3 m3 := by
      unfold AffPost; simp only [affA, args4]; exact hret3_16
    have hfr : FrameW (AffW h.list.holes (affA L top regs) (mem9 m top ret regs)) (mem9 m top ret regs) m3 := hret3_14
    have hs8 : (top + 18446744073709551528#64).toNat = (top + 18446744073709551520#64).toNat + 8 := by
      rw [e88, e96]; omega
    have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
    have eA8 : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = env.alloc.heap + 8 := by
      rw [hA8, i1]; rfl
    obtain ⟨q, g1, hg, hq, hAt, hfresh, -, hbd, hst⟩ := alloc_site (r' := r3) (sp := top)
      (a := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (s := top + 18446744073709551536#64)
      (offs_of_image hae) hM (le_refl _) eA8 (by show _ ≤ (top + 18446744073709551520#64).toNat; omega)
      (by show (top + 18446744073709551520#64).toNat + 24 ≤ _; omega) hpre_18 hfr hpost hs8 hc eA
      (by show _ = (top + 18446744073709551520#64).toNat + 16; rw [e80, e96]; omega) rfl
    obtain ⟨hsz, hsz2, hov⟩ := size_ok hc_1 hal0 hal
    simp only [affA, args4, hsz] at hg hq hbd hfresh hAt
    have hcap0 : (regs .x11).toNat ≠ 0 := fun h0 => hc_2 (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
    have hmc := Nat.mul_le_mul_left (regs .x15).toNat hpre_21
    have hszc : (regs .x15 * regs .x11).toNat = (regs .x15).toNat * (regs .x11).toNat := by
      rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
    have hob := hpre_22 ⟨(regs .x12).toNat, alignSize ((regs .x15).toNat * (regs .x11).toNat)⟩
      (by simp [oldBlocks, hcap0])
    have hko := hpre_7.block _ hob
    have hla := le_alignSize' ((regs .x15).toNat * (regs .x11).toNat)
    have hlb := le_alignSize' ((regs .x15).toNat * (regs .x13).toNat)
    simp only [Hole.stop] at hko
    rw [hq]; exact hbd.2.2
  · have hpost : AffPost h.list.holes (affA L top regs)
        (mem9 m top ret regs) r3 m3 := by
      unfold AffPost; simp only [affA, args4]; exact hret3_16
    have hfr : FrameW (AffW h.list.holes (affA L top regs) (mem9 m top ret regs)) (mem9 m top ret regs) m3 := hret3_14
    have hs8 : (top + 18446744073709551528#64).toNat = (top + 18446744073709551520#64).toNat + 8 := by
      rw [e88, e96]; omega
    have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
    have eA8 : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = env.alloc.heap + 8 := by
      rw [hA8, i1]; rfl
    obtain ⟨q, g1, hg, hq, hAt, hfresh, -, hbd, hst⟩ := alloc_site (r' := r3) (sp := top)
      (a := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (s := top + 18446744073709551536#64)
      (offs_of_image hae) hM (le_refl _) eA8 (by show _ ≤ (top + 18446744073709551520#64).toNat; omega)
      (by show (top + 18446744073709551520#64).toNat + 24 ≤ _; omega) hpre_18 hfr hpost hs8 hc eA
      (by show _ = (top + 18446744073709551520#64).toNat + 16; rw [e80, e96]; omega) rfl
    obtain ⟨hsz, hsz2, hov⟩ := size_ok hc_1 hal0 hal
    simp only [affA, args4, hsz] at hg hq hbd hfresh hAt
    have hcap0 : (regs .x11).toNat ≠ 0 := fun h0 => hc_2 (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
    have hmc := Nat.mul_le_mul_left (regs .x15).toNat hpre_21
    have hszc : (regs .x15 * regs .x11).toNat = (regs .x15).toNat * (regs .x11).toNat := by
      rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
    have hob := hpre_22 ⟨(regs .x12).toNat, alignSize ((regs .x15).toNat * (regs .x11).toNat)⟩
      (by simp [oldBlocks, hcap0])
    have hko := hpre_7.block _ hob
    have hla := le_alignSize' ((regs .x15).toNat * (regs .x11).toNat)
    have hlb := le_alignSize' ((regs .x15).toNat * (regs .x13).toNat)
    simp only [Hole.stop] at hko
    rw [← hpre_5]; exact hko.2.2.2.1
  · have hpost : AffPost h.list.holes (affA L top regs)
        (mem9 m top ret regs) r3 m3 := by
      unfold AffPost; simp only [affA, args4]; exact hret3_16
    have hfr : FrameW (AffW h.list.holes (affA L top regs) (mem9 m top ret regs)) (mem9 m top ret regs) m3 := hret3_14
    have hs8 : (top + 18446744073709551528#64).toNat = (top + 18446744073709551520#64).toNat + 8 := by
      rw [e88, e96]; omega
    have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
    have eA8 : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = env.alloc.heap + 8 := by
      rw [hA8, i1]; rfl
    obtain ⟨q, g1, hg, hq, hAt, hfresh, -, hbd, hst⟩ := alloc_site (r' := r3) (sp := top)
      (a := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (s := top + 18446744073709551536#64)
      (offs_of_image hae) hM (le_refl _) eA8 (by show _ ≤ (top + 18446744073709551520#64).toNat; omega)
      (by show (top + 18446744073709551520#64).toNat + 24 ≤ _; omega) hpre_18 hfr hpost hs8 hc eA
      (by show _ = (top + 18446744073709551520#64).toNat + 16; rw [e80, e96]; omega) rfl
    obtain ⟨hsz, hsz2, hov⟩ := size_ok hc_1 hal0 hal
    simp only [affA, args4, hsz] at hg hq hbd hfresh hAt
    have hcap0 : (regs .x11).toNat ≠ 0 := fun h0 => hc_2 (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
    have hmc := Nat.mul_le_mul_left (regs .x15).toNat hpre_21
    have hszc : (regs .x15 * regs .x11).toNat = (regs .x15).toNat * (regs .x11).toNat := by
      rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
    have hob := hpre_22 ⟨(regs .x12).toNat, alignSize ((regs .x15).toNat * (regs .x11).toNat)⟩
      (by simp [oldBlocks, hcap0])
    have hko := hpre_7.block _ hob
    have hla := le_alignSize' ((regs .x15).toNat * (regs .x11).toNat)
    have hlb := le_alignSize' ((regs .x15).toNat * (regs .x13).toNat)
    simp only [Hole.stop] at hko
    rw [hszc]; omega
  · have hpost : AffPost h.list.holes (affA L top regs)
        (mem9 m top ret regs) r3 m3 := by
      unfold AffPost; simp only [affA, args4]; exact hret3_16
    have hfr : FrameW (AffW h.list.holes (affA L top regs) (mem9 m top ret regs)) (mem9 m top ret regs) m3 := hret3_14
    have hs8 : (top + 18446744073709551528#64).toNat = (top + 18446744073709551520#64).toNat + 8 := by
      rw [e88, e96]; omega
    have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
    have eA8 : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = env.alloc.heap + 8 := by
      rw [hA8, i1]; rfl
    obtain ⟨q, g1, hg, hq, hAt, hfresh, -, hbd, hst⟩ := alloc_site (r' := r3) (sp := top)
      (a := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (s := top + 18446744073709551536#64)
      (offs_of_image hae) hM (le_refl _) eA8 (by show _ ≤ (top + 18446744073709551520#64).toNat; omega)
      (by show (top + 18446744073709551520#64).toNat + 24 ≤ _; omega) hpre_18 hfr hpost hs8 hc eA
      (by show _ = (top + 18446744073709551520#64).toNat + 16; rw [e80, e96]; omega) rfl
    obtain ⟨hsz, hsz2, hov⟩ := size_ok hc_1 hal0 hal
    simp only [affA, args4, hsz] at hg hq hbd hfresh hAt
    have hcap0 : (regs .x11).toNat ≠ 0 := fun h0 => hc_2 (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
    have hmc := Nat.mul_le_mul_left (regs .x15).toNat hpre_21
    have hszc : (regs .x15 * regs .x11).toNat = (regs .x15).toNat * (regs .x11).toNat := by
      rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
    have hob := hpre_22 ⟨(regs .x12).toNat, alignSize ((regs .x15).toNat * (regs .x11).toNat)⟩
      (by simp [oldBlocks, hcap0])
    have hko := hpre_7.block _ hob
    have hla := le_alignSize' ((regs .x15).toNat * (regs .x11).toNat)
    have hlb := le_alignSize' ((regs .x15).toNat * (regs .x13).toNat)
    simp only [Hole.stop] at hko
    exact Nat.mod_eq_zero_of_dvd hko.2.1
  · have hpost : AffPost h.list.holes (affA L top regs)
        (mem9 m top ret regs) r3 m3 := by
      unfold AffPost; simp only [affA, args4]; exact hret3_16
    have hfr : FrameW (AffW h.list.holes (affA L top regs) (mem9 m top ret regs)) (mem9 m top ret regs) m3 := hret3_14
    have hs8 : (top + 18446744073709551528#64).toNat = (top + 18446744073709551520#64).toNat + 8 := by
      rw [e88, e96]; omega
    have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
    have eA8 : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = env.alloc.heap + 8 := by
      rw [hA8, i1]; rfl
    obtain ⟨q, g1, hg, hq, hAt, hfresh, -, hbd, hst⟩ := alloc_site (r' := r3) (sp := top)
      (a := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (s := top + 18446744073709551536#64)
      (offs_of_image hae) hM (le_refl _) eA8 (by show _ ≤ (top + 18446744073709551520#64).toNat; omega)
      (by show (top + 18446744073709551520#64).toNat + 24 ≤ _; omega) hpre_18 hfr hpost hs8 hc eA
      (by show _ = (top + 18446744073709551520#64).toNat + 16; rw [e80, e96]; omega) rfl
    obtain ⟨hsz, hsz2, hov⟩ := size_ok hc_1 hal0 hal
    simp only [affA, args4, hsz] at hg hq hbd hfresh hAt
    have hcap0 : (regs .x11).toNat ≠ 0 := fun h0 => hc_2 (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
    have hmc := Nat.mul_le_mul_left (regs .x15).toNat hpre_21
    have hszc : (regs .x15 * regs .x11).toNat = (regs .x15).toNat * (regs .x11).toNat := by
      rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
    have hob := hpre_22 ⟨(regs .x12).toNat, alignSize ((regs .x15).toNat * (regs .x11).toNat)⟩
      (by simp [oldBlocks, hcap0])
    have hko := hpre_7.block _ hob
    have hla := le_alignSize' ((regs .x15).toNat * (regs .x11).toNat)
    have hlb := le_alignSize' ((regs .x15).toNat * (regs .x13).toNat)
    simp only [Hole.stop] at hko
    rw [hq, hszc]
    have hd := (List.pairwise_cons.1 (List.pairwise_append.1 hAt.1.2.2.1.disj).2.1).1 _ hob
    simp only [Disj, Hole.stop] at hd
    omega
  · have hpost : AffPost h.list.holes (affA L top regs)
        (mem9 m top ret regs) r3 m3 := by
      unfold AffPost; simp only [affA, args4]; exact hret3_16
    have hfr : FrameW (AffW h.list.holes (affA L top regs) (mem9 m top ret regs)) (mem9 m top ret regs) m3 := hret3_14
    have hs8 : (top + 18446744073709551528#64).toNat = (top + 18446744073709551520#64).toNat + 8 := by
      rw [e88, e96]; omega
    have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
    have eA8 : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = env.alloc.heap + 8 := by
      rw [hA8, i1]; rfl
    obtain ⟨q, g1, hg, hq, hAt, hfresh, -, hbd, hst⟩ := alloc_site (r' := r3) (sp := top)
      (a := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (s := top + 18446744073709551536#64)
      (offs_of_image hae) hM (le_refl _) eA8 (by show _ ≤ (top + 18446744073709551520#64).toNat; omega)
      (by show (top + 18446744073709551520#64).toNat + 24 ≤ _; omega) hpre_18 hfr hpost hs8 hc eA
      (by show _ = (top + 18446744073709551520#64).toNat + 16; rw [e80, e96]; omega) rfl
    obtain ⟨hsz, hsz2, hov⟩ := size_ok hc_1 hal0 hal
    simp only [affA, args4, hsz] at hg hq hbd hfresh hAt
    have hcap0 : (regs .x11).toNat ≠ 0 := fun h0 => hc_2 (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
    have hmc := Nat.mul_le_mul_left (regs .x15).toNat hpre_21
    have hszc : (regs .x15 * regs .x11).toNat = (regs .x15).toNat * (regs .x11).toNat := by
      rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
    have hob := hpre_22 ⟨(regs .x12).toNat, alignSize ((regs .x15).toNat * (regs .x11).toNat)⟩
      (by simp [oldBlocks, hcap0])
    have hko := hpre_7.block _ hob
    have hla := le_alignSize' ((regs .x15).toNat * (regs .x11).toNat)
    have hlb := le_alignSize' ((regs .x15).toNat * (regs .x13).toNat)
    simp only [Hole.stop] at hko
    -- after `memcpy`: the allocator kept, the copy
    have hA5 : AllocAt env.alloc m5 g1 (⟨q, alignSize ((regs .x15).toNat * (regs .x13).toNat)⟩ :: live) :=
      allocAt_keep' hAt hret5_14 fun a ha => by
        rcases ha with ha | ha
        · refine ⟨by omega, fun g hg hm => ?_⟩
          have hk := hAt.1.2.2.1.hole g hg; have := hAt.1.2.1; simp only [Hole.Mem, Hole.stop] at hm hk; omega
        · simp only [BytecodeNew.blkW] at ha
          obtain ⟨h1, h2⟩ := ha
          rw [hq] at h1 h2; rw [hszc] at h2
          refine ⟨by omega, fun g hg hm => (hAt.1.2.2.1.hole_live hg (List.mem_cons_self ..)).not_mem hm ?_⟩
          simp only [Hole.Mem, Hole.stop]; omega
    have hob' := List.mem_cons_of_mem ⟨q, alignSize ((regs .x15).toNat * (regs .x13).toNat)⟩ hob
    have hD' := hDe g1.list
    rv_symTH hp stop [] with [hL] using [hD', hH]
    all_goals have hob2 : freed (dreg L top regs) =
                ⟨(regs .x12).toNat, alignSize ((regs .x15).toNat * (regs .x11).toNat)⟩ := by
                simp only [freed, dreg, dregs, hszc]
    all_goals have hpD := Deallocate.deallocPreC_of_allocAt (regs := dreg L top regs)
                hae hA5 hob' eA8 rfl (by simp only [dreg, dregs, hszc]) hpre_18
    all_goals try first
      | exact hpD.2 | exact hpD.1.1 | exact hpD.1.2.1 | exact hpD.1.2.2.1 | exact hpD.1.2.2.2.2.2.1.1
      | exact hpD.1.2.2.2.2.2.1.2 | exact hpD.1.2.2.2.2.2.2.2.2.2.1 | exact hpD.1.2.2.2.2.2.2.2.2.2.2.1
      | exact hpD.1.2.2.2.2.2.2.2.2.2.2.2.1 | exact hpD.1.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact (deallocStop_false (regs := dreg L top regs) hA5 hob' rfl (by simp only [dreg, dregs, hszc])
        (m' := m') hs).elim
    all_goals obtain ⟨l', hd, hs11, -, hAt2, hst2⟩ := dealloc_site (regs := (dreg L top regs))
                (a := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (offs_of_image hae) hA5 hob' eA8 rfl
                (by simp only [dreg, dregs, hszc]) hret1_14
                (by unfold DeallocPost; simp only [dreg, dregs]; exact hret1_16) eA rfl
    all_goals have hfr5 : FrameW (DeallocW env g1.list (dreg L top regs) m5) m5 m1 :=
                hret1_14
    all_goals have hsl : ∀ a : Word, top.toNat - 72 ≤ a.toNat → a.toNat + 8 ≤ top.toNat →
                    m1.getMem a = (mem9 m top ret regs).getMem a := fun a h1 h2 => by
                  rw [hfr5 a (not_deallocW hA5 (hob2 ▸ hob') (by show (top + 18446744073709551520#64).toNat ≤ _; omega)
                    eA8 (by omega) (by omega) (by omega))]
                  rw [hret5_14 a fun hw => by
                    rcases hw with hw | hw
                    · omega
                    · simp only [BytecodeNew.blkW] at hw; rw [hq] at hw; omega]
                  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA]; omega))]
                  exact hfr a (not_affW (by show (top + 18446744073709551520#64).toNat + 24 ≤ _; omega)
                    (by show (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat + 16 ≤ _; omega)
                    fun g hg => by have := (hpre_7.hole g hg).2.2.2.2; rw [hpre_6] at this; omega)
    all_goals have hnA : ∀ a : Word, top.toNat - 72 ≤ a.toNat → a ≠ L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo :=
                fun a h1 => Tactic.ne_of_toNat (by rw [eA]; omega)
    · rw [Tactic.rf_get_x1, hsl _ (by omega) (by omega)]
      slot_simp
    · refine ⟨Tactic.rf_get_x2 .., (Tactic.rf_get_x8 ..).trans ?_, (Tactic.rf_get_x9 ..).trans ?_,
        (Tactic.rf_get_x18 ..).trans ?_, (Tactic.rf_get_x19 ..).trans ?_, (Tactic.rf_get_x20 ..).trans ?_,
        (Tactic.rf_get_x21 ..).trans ?_, (Tactic.rf_get_x22 ..).trans ?_, (Tactic.rf_get_x23 ..).trans ?_,
        Tactic.rf_get_x24 .., Tactic.rf_get_x25 .., Tactic.rf_get_x26 .., Tactic.rf_get_x27 ..⟩
      all_goals
        rw [hsl _ (by omega) (by omega)]
        slot_simp
    · have hnew := (List.pairwise_cons.1 (List.pairwise_append.1 hAt.1.2.2.1.disj).2.1).1
      have f1 := (h0.mono (W' := FinishGrowW env live regs m) fun a ha =>
        HeapW.stack ha.1 (by rw [hpre_2]; exact ha.2)).trans hst fun a ha =>
          StepW.heapW ha (fun b hb _ => hb) (by rw [hpre_2])
      have f2 := f1.trans hret5_14 fun a ha => by
        rcases ha with ha | ha
        · exact HeapW.stack ha.1 (by rw [hpre_2]; omega)
        · simp only [BytecodeNew.blkW] at ha; rw [hq, hszc] at ha
          exact HeapW.free (by omega) (by omega) fun b hb hm => (hnew b hb).not_mem (by
            simp only [Hole.Mem, Hole.stop]; omega) hm
      have f3 := f2.trans hst2 fun a ha => by
        refine StepW.heapW ha (fun b hb hbo => ?_)
          (by show (top + 18446744073709551520#64).toNat ≤ (regs .x2).toNat; rw [hpre_2]; omega)
        refine (List.mem_erase_of_ne fun he => hbo ?_).2 (List.mem_cons_of_mem _ hb)
        rw [he]; simp [oldBlocks, hcap0]
      exact ((f3.setMem (.inr (.inl (.inr (.inl rfl))))).setMem (.inr (.inl (.inr (.inr rfl))))).setMem
        (.inr (.inl (.inl rfl)))
    · have hnew := (List.pairwise_cons.1 (List.pairwise_append.1 hAt.1.2.2.1.disj).2.1).1
      simp only at hd hAt2
      have hstep : fgStep h regs = some (q, ⟨l', g1.used - alignSize ((regs .x15).toNat * (regs .x11).toNat)⟩) := by
        simp [fgStep, growStep, hcap0, grealloc, gdealloc, LHeap.dealloc, hg, hd]
      have hx16 := hpre_16; rw [hpre_2] at hx16
      have ex8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := by
        rw [BitVec.toNat_add, show (8#64 : Word).toNat = 8 from rfl]; omega
      have ex16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := by
        rw [BitVec.toNat_add, show (16#64 : Word).toNat = 16 from rfl]; omega
      have hn1 : regs .x10 ≠ regs .x10 + 8#64 := fun he => by have := congrArg BitVec.toNat he; omega
      have hn2 : regs .x10 ≠ regs .x10 + 16#64 := fun he => by have := congrArg BitVec.toNat he; omega
      have hn3 : regs .x10 + 8#64 ≠ regs .x10 + 16#64 := fun he => by have := congrArg BitVec.toNat he; omega
      refine post_ok (r := regs) hov hstep ?_ ?_ ?_ ?_ ?_
      · rw [memNat_word (a := regs .x10) rfl, MachineState.getMem_setMem_eq]; rfl
      · rw [memNat_word (a := regs .x10 + 8#64) ex8, MachineState.getMem_setMem_ne (Ne.symm hn1),
          MachineState.getMem_setMem_ne hn3, MachineState.getMem_setMem_eq]; exact hq
      · rw [memNat_word (a := regs .x10 + 16#64) ex16, MachineState.getMem_setMem_ne (Ne.symm hn2),
          MachineState.getMem_setMem_eq, hsz]
      · refine (allocAt_keep (W := fun a => a = regs .x10 ∨ a = regs .x10 + 8#64 ∨ a = regs .x10 + 16#64) hAt2
          ((((FrameW.refl _ _).setMem (.inr (.inl rfl))).setMem (.inr (.inr rfl))).setMem (.inl rfl))
          fun a ha => ?_).2
        rcases ha with rfl | rfl | rfl
        · omega
        · rw [ex8]; omega
        · rw [ex16]; omega
      · intro k hk
        have hk' : k < (regs .x15 * regs .x11).toNat := by rw [hszc]; exact hk
        have eq : (BitVec.ofNat 64 (q + k)).toNat = q + k := by rw [BitVec.toNat_ofNat]; omega
        have ep : (BitVec.ofNat 64 ((regs .x12).toNat + k)).toNat = (regs .x12).toNat + k := by
          rw [BitVec.toNat_ofNat]; omega
        have hdq := toNat_alignToDword (BitVec.ofNat 64 (q + k))
        have hdp := toNat_alignToDword (BitVec.ofNat 64 ((regs .x12).toNat + k))
        have hnq : ∀ a : Word, (regs .x10).toNat ≤ a.toNat → a ≠ alignToDword (BitVec.ofNat 64 (q + k)) :=
          fun a ha he => by have := congrArg BitVec.toNat he; rw [hdq, eq] at this; omega
        rw [getByte_setMem_ne (hnq _ le_rfl), getByte_setMem_ne (hnq _ (by omega)),
          getByte_setMem_ne (hnq _ (by omega))]
        rw [getByte_congr (hst2 _ fun hw => by
          rcases hw with hw | hw | hw | ⟨-, -, hp⟩
          · rw [hdq, eq] at hw; omega
          · exact hw
          · rw [hdq, eq] at hw; omega
          · have hne : (⟨q, alignSize ((regs .x15).toNat * (regs .x13).toNat)⟩ : Hole) ≠
                ⟨(regs .x12).toNat, alignSize ((regs .x15).toNat * (regs .x11).toNat)⟩ := fun he =>
              hfresh (he ▸ hob)
            refine hp ⟨_, (List.mem_erase_of_ne hne).2 (List.mem_cons_self ..), by simp, ?_⟩
            simp only [Hole.Mem, Hole.stop]; rw [hdq, eq]; omega)]
        have e1 : MachineState.getMem m3 (top + 18446744073709551520#64) + BitVec.ofNat 64 k =
            BitVec.ofNat 64 (q + k) := BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_add, hq, eq, BitVec.toNat_ofNat]; omega)
        have e2 : regs .x12 + BitVec.ofNat 64 k = BitVec.ofNat 64 ((regs .x12).toNat + k) :=
          BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, ep, BitVec.toNat_ofNat]; omega)
        have hc5 := hret5_16 k hk'
        rw [e1, e2] at hc5
        rw [hc5, getByte_setMem_ne (Tactic.ne_of_toNat (by rw [hdp, ep, eA]; omega))]
        rw [getByte_congr (hfr _ fun hw => by
          rcases hw with hw | hw | hw | hw | ⟨g, hg, hm⟩
          · simp only [affA, args4] at hw
            have := congrArg BitVec.toNat hw; rw [hdp, ep, e96] at this; omega
          · simp only [affA, args4] at hw
            have := congrArg BitVec.toNat hw; rw [hdp, ep] at this
            rw [BitVec.toNat_add, e96, show (8 : Word).toNat = 8 from rfl] at this; omega
          · simp only [affA, args4] at hw
            have := congrArg BitVec.toNat hw; rw [hdp, ep] at this
            rw [BitVec.toNat_add, e96, show (16 : Word).toNat = 16 from rfl] at this; omega
          · simp only [affA, args4] at hw
            have := congrArg BitVec.toNat hw; rw [hdp, ep] at this
            rw [BitVec.toNat_add, eA8, show (8 : Word).toNat = 8 from rfl] at this; omega
          · exact (hpre_7.hole_live hg hob).not_mem hm (by
              simp only [Hole.Mem, Hole.stop]; rw [hdp, ep]; omega))]
        exact getByte_congr (h0 _ fun hb => by unfold Below at hb; rw [hdp, ep] at hb; omega)
  · exact ((h0.mono fun a ha => HeapW.stack ha.1 (by rw [hpre_2]; exact ha.2)).setMem
      (.inr (.inl (.inr (.inl rfl))))).setMem (.inr (.inl (.inl rfl)))
  · have ex8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := by
      rw [BitVec.toNat_add, show (8#64 : Word).toNat = 8 from rfl]; omega
    have hne : regs .x10 ≠ regs .x10 + 8#64 := fun he => by have := congrArg BitVec.toNat he; omega
    refine post_ovf (r := regs) (size_ovf hc hal0 hal) ?_ ?_ ?_
    · rw [memNat_word (a := regs .x10) rfl, MachineState.getMem_setMem_eq]; rfl
    · rw [memNat_word (a := regs .x10 + 8#64) ex8, MachineState.getMem_setMem_ne (Ne.symm hne),
        MachineState.getMem_setMem_eq]; rfl
    · refine (allocAt_keep (W := fun a => a = regs .x10 ∨ a = regs .x10 + 8#64) hM
        (((FrameW.refl _ _).setMem (.inr rfl)).setMem (.inl rfl)) fun a ha => ?_).2
      have := hpre_16; rw [hpre_2] at this
      rcases ha with rfl | rfl
      · omega
      · rw [ex8]; omega

open MachineChecked.RiscV.Lift GenF.Alloc.RawVec.RawVecInner in
/-- **`finish_grow` of the faithful image is total**, from `memcpy`'s and `halt`'s contracts. -/
theorem total_image (env : EnvH) {need needM : Nat} (hnM : 96 + needM ≤ need) (hnD : 176 ≤ need)
    (hM : MemcpyH env (liftProg GenF.fns) GenF.Idx.Memcpy needM)
    (hH : HaltH env (liftProg GenF.fns) GenF.Idx.VerifierRv64.Halt) :
    FinishGrowSpecT env (liftProg GenF.fns) GenF.Idx.Alloc.RawVec.RawVecInner.FinishGrow need :=
  total (needD := 80) FinishGrow.tmpl_eq FinishGrow.wf rfl rfl hnM hnD (AllocateFirstFit.total_image env) hM
    (Deallocate.total_image env le_rfl) hH

end Rv64mc.ProofF.Alloc.FinishGrow

/-- info: 'Rv64mc.ProofF.Alloc.FinishGrow.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Alloc.FinishGrow.total_image
