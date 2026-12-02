/-
  Rv64mcFaithful.ProofF.Bus.Shifted

  **`from_iter` with `verify_bus_balance`'s closure 5 meets `ShiftedC`** (wave B1), over any program holding its
  template, on the image's allocator; and at the faithful image (`total_image`), with no hypothesis but the
  allocator's.

  The run: six saves; the slice's byte length `e - s` checked against `isize::MAX` (`capacity_overflow`, unreachable
  under `Pre`); for an empty slice the header `(0, 8, 0)` at once; else the inlined `GlobalAlloc::alloc`
  (`allocate_first_fit` into `sp + 8`, `halt` on `Err`, `used` raised: `alloc_site`), then the loop (head at label
  40) writing `beta + f` limb-wise into the new block, one element an iteration, and the header. The loop's invariant
  (`Inv`) keeps every word outside the entry's write set and the saves, the allocator with the new block in use, and
  the elements written so far; `beta` and the slice lie outside the write set (`ReadAtH`), so they are read as at
  entry.

  ## Main definitions

  * `mem0`, `affR`, `hdr`: the saves, the callee's arguments at the allocation, the header's stores
  * `Inv`: the loop's head

  ## Main results

  * `run`: the exact contract over a fixed ghost allocator; `total`, `total_image`
-/

import Rv64mcFaithful.ProofF.Bus.Shifted.Defs
import Rv64mcFaithful.ProofF.Bus.Claim
import Rv64mc.GenF.Tmpl.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapHe708b3b5.FromIter
import Rv64mc.GenF.Link.Alloc.Vec
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Bus.Shifted

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffW AffPost)
open Rv64mc.ProofF.Bus.Claim (subK disj_head)
open Rv64mc.GenF.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapHe708b3b5.FromIter (Link tmpl)

/-- The memory after the six saves. -/
def mem0 (m : MachineState) (top ret : Word) (regs : Reg → Word) : MachineState :=
  (((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64)
    (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64)
    (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19)).setMem (top + 18446744073709551568#64)
    (regs .x20)

/-- **The saves write the stack's last 48 bytes below `top`.** -/
theorem mem0_frame {env : EnvH} {m : MachineState} {top ret : Word} {regs : Reg → Word}
    (h : env.stackLimit.toNat + 48 ≤ top.toNat) :
    FrameW (fun a => top.toNat - 48 ≤ a.toNat ∧ a.toNat < top.toNat) m (mem0 m top ret regs) := by
  have e : ∀ k, 8 ≤ k → k ≤ 48 → ∀ c : Word, c.toNat + k = 2 ^ 64 →
      top.toNat - 48 ≤ (top + c).toNat ∧ (top + c).toNat < top.toNat := fun k h1 h2 c hc => by
    rw [subK hc (by omega)]; omega
  unfold mem0
  exact (((((((FrameW.refl _ m).setMem (e 8 (by omega) (by omega) _ rfl)).setMem
    (e 16 (by omega) (by omega) _ rfl)).setMem (e 24 (by omega) (by omega) _ rfl)).setMem
    (e 32 (by omega) (by omega) _ rfl)).setMem (e 40 (by omega) (by omega) _ rfl)).setMem
    (e 48 (by omega) (by omega) _ rfl))

/-- **The saves read back**, each at its slot below `top`. -/
theorem mem0_read {m : MachineState} {top ret : Word} {regs : Reg → Word} (h : 48 ≤ top.toNat) :
    (mem0 m top ret regs).getMem (top + 18446744073709551608#64) = ret ∧
    (mem0 m top ret regs).getMem (top + 18446744073709551600#64) = regs .x8 ∧
    (mem0 m top ret regs).getMem (top + 18446744073709551592#64) = regs .x9 ∧
    (mem0 m top ret regs).getMem (top + 18446744073709551584#64) = regs .x18 ∧
    (mem0 m top ret regs).getMem (top + 18446744073709551576#64) = regs .x19 ∧
    (mem0 m top ret regs).getMem (top + 18446744073709551568#64) = regs .x20 := by
  have e8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := subK rfl (by omega)
  have e16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := subK rfl (by omega)
  have e24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := subK rfl (by omega)
  have e32 : (top + 18446744073709551584#64).toNat = top.toNat - 32 := subK rfl (by omega)
  have e40 : (top + 18446744073709551576#64).toNat = top.toNat - 40 := subK rfl (by omega)
  have e48 : (top + 18446744073709551568#64).toNat = top.toNat - 48 := subK rfl (by omega)
  unfold mem0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  (repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by simp only [e8, e16, e24, e32, e40, e48]; omega))]
   exact MachineState.getMem_setMem_eq)

/-- `allocate_first_fit`'s arguments at the call. -/
def affR (L : Link) (top : Word) (bytes : Word) : Reg → Word
  | .x10 => top + 18446744073709551544#64
  | .x11 => L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64
  | .x12 => 8#64
  | .x13 => bytes
  | _ => 0

/-- **The header's three stores** at `a`: capacity, pointer, length. -/
def hdr (M : MachineState) (a n q : Word) : MachineState :=
  ((M.setMem a n).setMem (a + 8#64) q).setMem (a + 16#64) n

/-- The header's stores write the 24 bytes from `a` only. -/
theorem hdr_keep {M : MachineState} {a n q y : Word} (ha : a.toNat + 24 ≤ 2 ^ 64)
    (hy : ¬ (a.toNat ≤ y.toNat ∧ y.toNat < a.toNat + 24)) : (hdr M a n q).getMem y = M.getMem y := by
  have e : ∀ k : Nat, k < 24 → (a + BitVec.ofNat 64 k).toNat = a.toNat + k := fun k hk => toNat_add_lt (by omega)
  have ne : ∀ k : Nat, k < 24 → y ≠ a + BitVec.ofNat 64 k := fun k hk h => by
    have := congrArg BitVec.toNat h; rw [e k hk] at this; omega
  unfold hdr
  rw [MachineState.getMem_setMem_ne (ne 16 (by omega)), MachineState.getMem_setMem_ne (ne 8 (by omega)),
    MachineState.getMem_setMem_ne (by simpa using ne 0 (by omega))]

/-- **The header's stores make the `Vec<E>`**: `n` elements of `es` from `q` in `M` (outside the header), the buffer
`BufH`. -/
theorem vecAt_hdr {M : MachineState} {a q : Word} {es : List (Word × Word)} {bs : List Hole}
    (ha : a.toNat + 24 ≤ 2 ^ 64) (hlen : es.length < 2 ^ 60) (hq : q.toNat + 16 * es.length < 2 ^ 64)
    (hb : BufH q (16 * es.length) bs)
    (hap : es.length = 0 ∨ q.toNat + 16 * es.length ≤ a.toNat ∨ a.toNat + 24 ≤ q.toNat)
    (he : ∀ k (h : k < es.length), EAtH M (q + BitVec.ofNat 64 (16 * k)) es[k]) :
    EVecAtH (hdr M a (BitVec.ofNat 64 es.length) q) a es bs := by
  have e : ∀ k : Nat, k < 24 → (a + BitVec.ofNat 64 k).toNat = a.toNat + k := fun k hk => toNat_add_lt (by omega)
  have r0 : (hdr M a (BitVec.ofNat 64 es.length) q).getMem (a + BitVec.ofNat 64 Layouts.Vec.cap) =
      BitVec.ofNat 64 es.length := by
    unfold hdr; simp
  have r1 : (hdr M a (BitVec.ofNat 64 es.length) q).getMem (a + BitVec.ofNat 64 Layouts.Vec.ptr) = q := by
    unfold hdr; simp [Layouts.Vec.ptr]
  have r2 : (hdr M a (BitVec.ofNat 64 es.length) q).getMem (a + BitVec.ofNat 64 Layouts.Vec.len) =
      BitVec.ofNat 64 es.length := by
    unfold hdr; simp [Layouts.Vec.len]
  refine ⟨es.length, q, bs, List.replicate es.length [], r0, r1, r2, le_refl _, by omega, by omega, hb,
    by simp, fun k h _ => ⟨?_, by simp⟩, by simp⟩
  obtain ⟨h0, h1⟩ := he k h
  have hq' : (q + BitVec.ofNat 64 (16 * k)).toNat = q.toNat + 16 * k := toNat_add_lt (by omega)
  have hq8 : (q + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 GenF.Layouts.E.c1).toNat = q.toNat + 16 * k + 8 := by
    rw [toNat_add_lt (by simp only [GenF.Layouts.E.c1]; omega), hq']
  refine ⟨?_, ?_⟩
  · rw [hdr_keep ha (by simp only [GenF.Layouts.E.c0, BitVec.add_zero]; rw [hq']; omega)]; exact h0
  · rw [hdr_keep ha (by rw [hq8]; omega)]; exact h1

/-- **What a callee reads at `ReadAtH`**: on the caller's stack or inside the heap, and outside the entry's write
set (the caller's stack is above it; a block in use is protected). -/
theorem readAtH_keep {env : EnvH} {live : List Hole} {g : LHeap} (hg : GhostOk env.alloc g live)
    {regs : Reg → Word} {m : MachineState} {a : Word} {n : Nat} (hsp : env.stackLimit.toNat ≤ (regs .x2).toNat)
    (h : ReadAtH live (regs .x2) a n) :
    a.toNat % 8 = 0 ∧ (((regs .x2).toNat ≤ a.toNat ∧ a.toNat + n ≤ 0xc0000000) ∨
      (env.alloc.bottom ≤ a.toNat ∧ a.toNat + n ≤ env.alloc.top)) ∧
    ∀ y : Word, a.toNat ≤ y.toNat → y.toNat < a.toNat + n →
      ¬ HeapW env live [] (fun _ _ _ => False) regs m y := by
  have hly := env.layout
  have hst := env.stat_le_stack
  have hao := env.alloc_ok.2.2.1
  obtain ⟨h8, h | ⟨b, hb, h1, h2⟩⟩ := h
  · refine ⟨h8, .inl h, fun y hy1 hy2 hw => ?_⟩
    rcases hw with ⟨-, hw⟩ | hw | ⟨-, hw⟩ | ⟨-, hw, -⟩
    · omega
    · exact hw
    · omega
    · omega
  · have hk := hg.2.2.1.block b hb
    rw [hg.1, hg.2.1] at hk
    simp only [Hole.stop] at hk
    refine ⟨h8, .inr ⟨by omega, by omega⟩, fun y hy1 hy2 hw => ?_⟩
    rcases hw with ⟨hw1, -⟩ | hw | ⟨hw1, hw2⟩ | ⟨-, -, hw⟩
    · omega
    · exact hw
    · omega
    · exact hw ⟨b, hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **The loop's head** (label 40), `k + 1` elements left of `n = |fs|`: the registers, the allocator with the new
block `⟨q, sz⟩` in use, the words outside the entry's write set and the saves kept, the first `n - 1 - k` elements
written. -/
def Inv (env : EnvH) (live : List Hole) (g' : LHeap) (q sz : Nat) (top ret : Word) (regs : Reg → Word)
    (m : MachineState) (fs : List E) (beta : E) (Q Bp S E14 : Word) (k : Nat) (R : Reg → Word) (M : MachineState) :
    Prop :=
  (R .x2 = top + 18446744073709551536#64 ∧ R .x8 = BitVec.ofNat 64 fs.length ∧
    R .x9 = S + BitVec.ofNat 64 (8 + 16 * (fs.length - 1 - k)) ∧ R .x10 = regs .x10 ∧ R .x11 = Q ∧ R .x12 = Bp ∧
    R .x13 = Q + BitVec.ofNat 64 (8 + 16 * (fs.length - 1 - k)) ∧ R .x14 = E14 ∧ R .x21 = regs .x21 ∧
    R .x22 = regs .x22 ∧ R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧
    R .x27 = regs .x27) ∧
  k < fs.length ∧ AllocAt env.alloc M g' (⟨q, sz⟩ :: live) ∧
  (∀ y, ¬ HeapW env live [] (fun _ _ _ => False) regs m y → M.getMem y = m.getMem y) ∧
  (∀ y : Word, top.toNat - 48 ≤ y.toNat → y.toNat < top.toNat → M.getMem y = (mem0 m top ret regs).getMem y) ∧
  env.Static M ∧ WindowsH env top M ∧ M.code = m.code ∧
  ∀ t (h : t < fs.length), t < fs.length - 1 - k →
    EAtH M (Q + BitVec.ofNat 64 (16 * t)) (Model.limbs (beta + fs[t]))

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat}

set_option maxHeartbeats 3100000 in -- the prologue, the allocation and the loop body, one declaration
set_option rv_sym.heap true in
/-- **The run over a fixed ghost allocator `g`**: `ShiftedC`'s contract with `AllocAt g live` in place of
`HeapPre`. -/
theorem run (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    (hn : 80 ≤ need) (hae : env.alloc = AllocEnv.image)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hC : AbortsH env p L.capacityOverflow.idx 0)
    (hH : HaltH env p L.halt.idx) (g : LHeap) (live : List Hole) (τ : Nat) (fs : List E) (beta : E) :
    HoldsTH env p i need
      (fun regs m => ShiftedPre fs beta live [] τ regs m ∧ AllocAt env.alloc m g live ∧ g.list.hi ≤ τ)
      (fun regs m r' m' => HeapPost env.alloc live [] τ (shiftedP regs m) (ShiftedPost fs beta live [] τ regs m r' m')
        m')
      (HeapW env live [] ShiftedOut) (fun regs m r' m' => HeapStop env.alloc τ (shiftedP regs m) regs m r' m') := by
  have hO := offs_of_image hae
  have hF' := hF g.list.holes
  have hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans hD
  obtain ⟨i1, i2, i3, i4, -, i6, -, -, -, -, i11, i12⟩ := imgFacts hae
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have eA8 : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = env.alloc.heap + 8 := by rw [hA8, i1]; rfl
  rv_autoTH hp stop [80] with [hL] using [hF', hC, hH]
  all_goals have hBr : ReadAtH live (regs .x2) (m.getMem (regs .x11 + 16#64)) 16 := ⟨hpre_16, hpre_17⟩
  all_goals clear hpre_17
  all_goals obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hpre_32.winFacts
  all_goals
    have hgk : AllocAt env.alloc m g live := ⟨⟨hpre_20, hpre_21, hpre_22, hpre_23⟩, hpre_24, hpre_25,
      hpre_26, hpre_27, hpre_28, hpre_29⟩
  all_goals
    have hM0 : AllocAt env.alloc (mem0 m top ret regs) g live :=
      allocAt_keep hgk (mem0_frame (env := env) (by omega)) fun a ha => ⟨by omega, by omega⟩
  all_goals clear hpre_23 hpre_24 hpre_25 hpre_26 hpre_27 hpre_28 hpre_29
  all_goals have hx2 : top.toNat ≤ (regs .x10).toNat := by rw [← hpre_2]; exact hpre_6
  all_goals have hx2' : top.toNat ≤ (regs .x11).toNat := by rw [← hpre_2]; exact hpre_9
  all_goals
    have hn27 : fs.length < 2 ^ 28 := by
      rcases hpre_14 with h | ⟨-, h | ⟨b, hb, -, h2⟩⟩
      · simp [h]
      · omega
      · have := (hpre_22.block b hb).2.2.2.2
        rw [hpre_21] at this; simp only [Hole.stop] at this; omega
  all_goals
    have hB : (m.getMem (regs .x11 + 8#64) - m.getMem (regs .x11)).toNat = 16 * fs.length := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]; omega
  all_goals have hlim : env.stackLimit.toNat + 80 ≤ top.toNat := by omega
  -- the empty slice: the frame, then the post
  · intro a ha
    change (hdr (mem0 m top ret regs) (regs .x10) 0#64 8#64).getMem a = _
    rw [hdr_keep (by omega) fun h => ha (HeapW.out h)]
    exact mem0_frame (env := env) (by omega) a fun h => ha (HeapW.stack (by omega) (by rw [hpre_2]; exact h.2))
  · have h0 : fs.length = 0 := by
      have : 16 * fs.length = 0 := by rw [← hB, hc]; simp
      omega
    have hfs : fs = [] := List.eq_nil_of_length_eq_zero h0
    subst hfs
    change ∃ h' live', AllocAt env.alloc (hdr (mem0 m top ret regs) (regs .x10) 0#64 8#64) h' live' ∧ _
    refine ⟨g, live, allocAt_keep hM0 (fun a ha => hdr_keep (by omega) ha) fun a ha => ⟨by omega, by omega⟩,
      ⟨fun b hb _ => hb, fun b hb hn => absurd hb hn⟩, [], rfl, by simp, ?_⟩
    exact vecAt_hdr (es := []) (q := 8#64) (by omega) (by simp) (by simp) (BufH.nil _) (.inl rfl)
      (fun k h => absurd h (by simp))
  -- `allocate_first_fit`'s precondition
  · have := hM0.2.2.2.2.2.2
    rw [i3, i4, i6] at this
    rw [eA8, show env.alloc.heap + 8 + 8 = env.alloc.heap + 16 by omega]; exact this
  · intro h hh
    have := (holesOk_of_canon hpre_22).1 h hh
    rw [hpre_20, hpre_21] at this; exact this
  · exact (holesOk_of_canon hpre_22).2
  · exact ⟨1, rfl⟩
  -- `capacity_overflow`: unreachable
  on_goal 3 =>
    exfalso
    rw [BitVec.lt_def, hB] at hc
    simp at hc; omega
  all_goals
    have hpost : AffPost g.list.holes (affR L top (m.getMem (regs .x11 + 8#64) - m.getMem (regs .x11)))
        (mem0 m top ret regs) r1 m1 := by
      unfold AffPost affR; exact hret1_16
  all_goals
    have hfr : FrameW (AffW g.list.holes (affR L top (m.getMem (regs .x11 + 8#64) - m.getMem (regs .x11)))
      (mem0 m top ret regs)) (mem0 m top ret regs) m1 := hret1_14
  all_goals have e48 : (top + 18446744073709551568#64).toNat = top.toNat - 48 := subK rfl (by omega)
  all_goals have e56 : (top + 18446744073709551560#64).toNat = top.toNat - 56 := subK rfl (by omega)
  all_goals have e64 : (top + 18446744073709551552#64).toNat = top.toNat - 64 := subK rfl (by omega)
  all_goals have e72 : (top + 18446744073709551544#64).toNat = top.toNat - 72 := subK rfl (by omega)
  all_goals have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := subK rfl (by omega)
  all_goals
    have hs8 : (top + 18446744073709551552#64).toNat = (top + 18446744073709551544#64).toNat + 8 := by
      rw [e64, e72]; omega
  all_goals have hx0 : fs.length ≠ 0 := fun h => hc_2 (BitVec.eq_of_toNat_eq (by omega))
  all_goals
    have hP : shiftedP regs m = alignSize (16 * fs.length) := by
      unfold shiftedP sliceBytes; rw [← hpre_13]; simp only [Nat.add_sub_cancel_left]; simp [hx0]
  -- `Err`: no room
  · have hn := alloc_site_err (regs := affR L top (m.getMem (regs .x11 + 8#64) - m.getMem (regs .x11)))
      (s8 := top + 18446744073709551552#64) ⟨1, rfl⟩ hpost hs8 hc
    have := galloc_none_not_room hgk.1 hpre_30 ⟨1, rfl⟩ hn
    simp only [affR, hB] at this
    rw [hP]; exact this
  -- `Ok`: the block, the allocator after `used +=`, then the loop
  obtain ⟨q, g', hg, hq, hAt, hfresh, hhi, ⟨hqb, hqt, hq8⟩, hst⟩ := alloc_site (r' := r1)
    (sp := top + 18446744073709551568#64) (a := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
    (s := top + 18446744073709551560#64) (regs := affR L top (m.getMem (regs .x11 + 8#64) - m.getMem (regs .x11)))
    hO hM0 hpre_30 eA8
    (by show _ ≤ (top + 18446744073709551544#64).toNat; rw [e72]; omega)
    (by show (top + 18446744073709551544#64).toNat + 24 ≤ (top + 18446744073709551568#64).toNat; rw [e72, e48]; omega)
    ⟨1, rfl⟩ hfr hpost hs8 hc eA
    (by show (top + 18446744073709551560#64).toNat = (top + 18446744073709551544#64).toNat + 16; rw [e56, e72]; omega)
    rfl
  simp only [affR, hB] at hg hq hAt hfresh hhi hqb hqt
  have hal := le_alignSize (16 * fs.length)
  have hsl := env.alloc_ok.2.2.2.2
  -- the iterator's words, kept by the allocation
  have hit : ∀ o : Nat, o < 24 →
      m1.getMem (regs .x11 + BitVec.ofNat 64 o) = m.getMem (regs .x11 + BitVec.ofNat 64 o) :=
    fun o ho => by
      have hy : (regs .x11 + BitVec.ofNat 64 o).toNat = (regs .x11).toNat + o := toNat_add_lt (by omega)
      rw [hfr _ ?_]
      · exact mem0_frame (env := env) (by omega) _ fun h => by omega
      rintro (h | h | h | h | ⟨g0, hg0, hgm⟩)
      · simp only [affR] at h; have := congrArg BitVec.toNat h; rw [hy, e72] at this; omega
      · simp only [affR] at h; have := congrArg BitVec.toNat h
        rw [hy, BitVec.toNat_add, e72] at this; simp at this; omega
      · simp only [affR] at h; have := congrArg BitVec.toNat h
        rw [hy, BitVec.toNat_add, e72] at this; simp at this; omega
      · simp only [affR] at h; have := congrArg BitVec.toNat h
        rw [hy, BitVec.toNat_add, eA8] at this; simp at this; omega
      · have := hole_free hgk.1 hg0 hgm; omega
  have hBp : m1.getMem (regs .x11 + 16#64) = m.getMem (regs .x11 + 16#64) := hit 16 (by omega)
  have hx8 : (m.getMem (regs .x11 + 8#64) - m.getMem (regs .x11)) >>> 4 = BitVec.ofNat 64 fs.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, hB, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]; omega
  rw [hBp]
  refine Total.loop (I := rvIsa)
    (Inv env live g' q (alignSize (16 * fs.length)) top ret regs m fs beta (m1.getMem (top + 18446744073709551544#64))
      (m.getMem (regs .x11 + 16#64)) (m.getMem (regs .x11)) (m1.getMem (top + 18446744073709551544#64) + 8#64 +
        (m.getMem (regs .x11 + 8#64) - m.getMem (regs .x11)) >>> 4 <<< 4))
    (fun k R M hI ih => ?_) (fs.length - 1) _ _ ?_
  · obtain ⟨hR, hkn, hA, hFr, hSv, hSt, hW, hcd, hel⟩ := hI
    obtain ⟨j, hjk⟩ : ∃ j, j = fs.length - 1 - k := ⟨_, rfl⟩
    rw [← hjk] at hR hel
    have hj : j < fs.length := by omega
    have hsp : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [hpre_2]; omega
    obtain ⟨hB8, hBw, hBk⟩ := readAtH_keep hgk.1 (m := m) hsp hBr
    obtain ⟨hS8, hSw, hSk⟩ := readAtH_keep hgk.1 (m := m) hsp
      (hpre_14.resolve_left fun h => hx0 (by simp [h]))
    have hlay := env.layout
    -- the operands, as at entry
    have hb0 : M.getMem (m.getMem (regs .x11 + 16#64)) = (Model.limbs beta).1 := by
      rw [hFr _ (hBk _ (le_refl _) (by omega))]; simpa using hpre_18
    have hb1 : M.getMem (m.getMem (regs .x11 + 16#64) + 8#64) = (Model.limbs beta).2 := by
      have e : (m.getMem (regs .x11 + 16#64) + 8#64).toNat = (m.getMem (regs .x11 + 16#64)).toNat + 8 :=
        toNat_add_lt (by omega)
      rw [hFr _ (hBk _ (by omega) (by omega))]; exact hpre_19
    obtain ⟨hfs0, hfs1⟩ := hpre_15 j hj
    have c8 : (18446744073709551608#64 : Word).toNat = 2 ^ 64 - 8 := rfl
    have ea : m.getMem (regs .x11) + BitVec.ofNat 64 (8 + 16 * j) + 18446744073709551608#64 =
        m.getMem (regs .x11) + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 GenF.Layouts.E.c0 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, c8, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add]
      simp only [BitVec.toNat_ofNat, GenF.Layouts.E.c0]; omega
    have eb : m.getMem (regs .x11) + BitVec.ofNat 64 (8 + 16 * j) =
        m.getMem (regs .x11) + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 GenF.Layouts.E.c1 := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, GenF.Layouts.E.c1]; omega
    have hf0 : M.getMem (m.getMem (regs .x11) + BitVec.ofNat 64 (8 + 16 * j) + 18446744073709551608#64) =
        (Model.limbs fs[j]).1 := by
      rw [ea, hFr _ (hSk _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, GenF.Layouts.E.c0]; omega)
        (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, GenF.Layouts.E.c0]; omega))]; exact hfs0
    have hf1 : M.getMem (m.getMem (regs .x11) + BitVec.ofNat 64 (8 + 16 * j)) = (Model.limbs fs[j]).2 := by
      rw [eb, hFr _ (hSk _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, GenF.Layouts.E.c1]; omega)
        (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, GenF.Layouts.E.c1]; omega))]; exact hfs1
    clear hpre_14 hpre_18 hpre_19 hpre_15 hBr
    have hSn := hpre_13
    have af0 : (m.getMem (regs .x11) + BitVec.ofNat 64 (8 + 16 * j) + 18446744073709551608#64).toNat =
        (m.getMem (regs .x11)).toNat + 16 * j := by
      rw [BitVec.toNat_add, c8, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have af1 : (m.getMem (regs .x11) + BitVec.ofNat 64 (8 + 16 * j)).toNat =
        (m.getMem (regs .x11)).toNat + 8 + 16 * j := by rw [toNat_add_lt (by omega)]; omega
    have aq0 : (m1.getMem (top + 18446744073709551544#64) + BitVec.ofNat 64 (8 + 16 * j) +
        18446744073709551608#64).toNat = q + 16 * j := by
      rw [BitVec.toNat_add, c8, BitVec.toNat_add, hq]; simp only [BitVec.toNat_ofNat]; omega
    have aq1 : (m1.getMem (top + 18446744073709551544#64) + BitVec.ofNat 64 (8 + 16 * j)).toNat = q + 8 + 16 * j := by
      rw [toNat_add_lt (by omega), hq]; omega
    have hW' : ∀ M' : MachineState, M'.code = M.code → WindowsH env top M' := fun M' h => hW.after h
    have hE14 : (m1.getMem (top + 18446744073709551544#64) + 8#64 +
        (m.getMem (regs .x11 + 8#64) - m.getMem (regs .x11)) >>> 4 <<< 4).toNat = q + 8 + 16 * fs.length := by
      rw [hx8, BitVec.toNat_add, BitVec.toNat_add, Claim.shl4 (by rw [BitVec.toNat_ofNat]; omega), hq]
      simp only [BitVec.toNat_ofNat]; omega
    have hstep : (m1.getMem (top + 18446744073709551544#64) + BitVec.ofNat 64 (8 + 16 * j) + 16#64).toNat =
        q + 8 + 16 * j + 16 := by
      rw [BitVec.toNat_add, aq1]; simp only [BitVec.toNat_ofNat]; omega
    have e8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := subK rfl (by omega)
    have e16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := subK rfl (by omega)
    have e24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := subK rfl (by omega)
    have e32 : (top + 18446744073709551584#64).toNat = top.toNat - 32 := subK rfl (by omega)
    have e40 : (top + 18446744073709551576#64).toNat = top.toNat - 40 := subK rfl (by omega)
    have hao := env.alloc_ok.2.2.1
    have hfreeW : ∀ (W : (Reg → Word) → MachineState → Word → Prop) (y : Word), q + 16 * j ≤ y.toNat →
        y.toNat < q + 16 * j + 16 → HeapW env live [] W regs m y := fun W y h1 h2 =>
      HeapW.free (by omega) (by omega) fun b hb hm => by
        have := disj_head hA.1.2.2.1 hb
        simp only [Disj, Hole.stop, Hole.Mem] at this hm; omega
    have hsub : ∀ y, HeapW env live [] (fun _ _ _ => False) regs m y → HeapW env live [] ShiftedOut regs m y :=
      fun y h => by
        rcases h with h | h | h | h
        · exact Or.inl h
        · exact h.elim
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
    rv_introT hR
    rv_symTH hp stop [80] with [hL]
    -- the stores' windows, outside the code and the static data
    · exact inWindow_iff.2 (by rw [aq0]; omega)
    · exact hW.noCodeAt (inWindow_iff.2 (by rw [aq0]; omega)) (by decide)
    · exact inWindow_iff.2 (by rw [aq1]; omega)
    · exact (hW' _ (by simp only [MachineState.code_setMem])).noCodeAt (inWindow_iff.2 (by rw [aq1]; omega))
        (by decide)
    on_goal 5 => left; rw [aq0]; omega
    on_goal 5 => left; rw [aq1]; omega
    -- the element written
    all_goals
      generalize hV0 : M.getMem (m.getMem (regs .x11 + 16#64)) ^^^
        M.getMem (m.getMem (regs .x11) + BitVec.ofNat 64 (8 + 16 * j) + 18446744073709551608#64) = V0
    all_goals
      generalize hV1 : M.getMem (m.getMem (regs .x11 + 16#64) + 8#64) ^^^
        M.getMem (m.getMem (regs .x11) + BitVec.ofNat 64 (8 + 16 * j)) = V1
    all_goals
      generalize hM' : (M.setMem (m1.getMem (top + 18446744073709551544#64) + BitVec.ofNat 64 (8 + 16 * j) +
        18446744073709551608#64) V0).setMem (m1.getMem (top + 18446744073709551544#64) + BitVec.ofNat 64 (8 + 16 * j))
        V1 = M'
    all_goals
      have hv : (V0, V1) = Model.limbs (beta + fs[j]) := by
        rw [← hV0, ← hV1, hb0, hf0, hb1, hf1, ← Model.eAdd_eq]; rfl
      have hkeep : ∀ y : Word, ¬ (q + 16 * j ≤ y.toNat ∧ y.toNat < q + 16 * j + 16) →
          M'.getMem y = M.getMem y :=
        fun y hy => by
          rw [← hM', MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [aq1]; omega)),
            MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [aq0]; omega))]
      have es0 : m1.getMem (top + 18446744073709551544#64) + BitVec.ofNat 64 (16 * j) +
          BitVec.ofNat 64 GenF.Layouts.E.c0 =
          m1.getMem (top + 18446744073709551544#64) + BitVec.ofNat 64 (8 + 16 * j) + 18446744073709551608#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [aq0, BitVec.toNat_add, BitVec.toNat_add, hq]; simp only [BitVec.toNat_ofNat, GenF.Layouts.E.c0]; omega
      have es1 : m1.getMem (top + 18446744073709551544#64) + BitVec.ofNat 64 (16 * j) +
          BitVec.ofNat 64 GenF.Layouts.E.c1 =
          m1.getMem (top + 18446744073709551544#64) + BitVec.ofNat 64 (8 + 16 * j) := by
        apply BitVec.eq_of_toNat_eq
        rw [aq1, BitVec.toNat_add, BitVec.toNat_add, hq]; simp only [BitVec.toNat_ofNat, GenF.Layouts.E.c1]; omega
      have hnew : EAtH M' (m1.getMem (top + 18446744073709551544#64) + BitVec.ofNat 64 (16 * j))
          (Model.limbs (beta + fs[j])) := by
        rw [← hv, ← hM']
        refine ⟨?_, ?_⟩
        · rw [es0, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [aq0, aq1]; omega)),
            MachineState.getMem_setMem_eq]
        · rw [es1, MachineState.getMem_setMem_eq]
      have hA' : AllocAt env.alloc M' g' (⟨q, alignSize (16 * fs.length)⟩ :: live) :=
        allocAt_keep' (W := fun y => q + 16 * j ≤ y.toNat ∧ y.toNat < q + 16 * j + 16) hA (fun y hy => hkeep y hy)
          fun y (hy : q + 16 * j ≤ y.toNat ∧ y.toNat < q + 16 * j + 16) => ⟨by omega, fun g0 hg0 hm =>
            (hole_free hA.1 hg0 hm).2.2 _ (List.mem_cons_self ..)
            ⟨show q ≤ y.toNat by omega, by simp only [Hole.stop]; omega⟩⟩
      have hFr' : ∀ y, ¬ HeapW env live [] (fun _ _ _ => False) regs m y → M'.getMem y = m.getMem y :=
        fun y hy => by rw [hkeep y fun h => hy (hfreeW _ y h.1 h.2), hFr y hy]
      have hSv' : ∀ y : Word, top.toNat - 48 ≤ y.toNat → y.toNat < top.toNat →
          M'.getMem y = (mem0 m top ret regs).getMem y := fun y h1 h2 => by
        rw [hkeep y (by omega), hSv y h1 h2]
      have hSt' : env.Static M' := by
        rw [← hM']
        exact EnvH.static_setMem (EnvH.static_setMem hSt (.inl (by rw [aq0]; omega))) (.inl (by rw [aq1]; omega))
      have hW'' : WindowsH env top M' := hW' _ (by rw [← hM']; simp only [MachineState.code_setMem])
      have hcd' : M'.code = m.code := by rw [← hM']; simp only [MachineState.code_setMem]; exact hcd
      have hel' : ∀ t (h : t < fs.length), t < j + 1 →
          EAtH M' (m1.getMem (top + 18446744073709551544#64) + BitVec.ofNat 64 (16 * t))
            (Model.limbs (beta + fs[t])) := fun t h ht => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
        · have hx : (m1.getMem (top + 18446744073709551544#64) + BitVec.ofNat 64 (16 * t)).toNat = q + 16 * t := by
            rw [toNat_add_lt (by omega), hq]
          exact EAtH.keep (fun y h1 h2 => hkeep y (by omega)) (hel t h ht) (by omega)
        · exact hnew
    -- the back edge
    · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [hstep, hE14]; omega))
      have hjk' : fs.length - 1 - (k - 1) = j + 1 := by omega
      refine ih (k - 1) _ _ (by omega) ⟨⟨rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        by omega, hA', hFr', hSv', hSt', hW'', hcd', fun t h ht => hel' t h (by omega)⟩
      · show m.getMem (regs .x11) + BitVec.ofNat 64 (8 + 16 * j) + 16#64 = _
        rw [hjk']; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      · show m1.getMem (top + 18446744073709551544#64) + BitVec.ofNat 64 (8 + 16 * j) + 16#64 = _
        rw [hjk']; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    -- the exit
    all_goals
      have hj1 : j + 1 = fs.length := by
        have := congrArg BitVec.toNat hc; rw [hstep, hE14] at this; omega
    all_goals
      generalize hMf : ((M'.setMem (regs .x10) (BitVec.ofNat 64 fs.length)).setMem (regs .x10 + 8#64)
        (m1.getMem (top + 18446744073709551544#64))).setMem (regs .x10 + 16#64) (BitVec.ofNat 64 fs.length) = Mf
    all_goals
      have hMfk : ∀ y : Word, ¬ ((regs .x10).toNat ≤ y.toNat ∧ y.toNat < (regs .x10).toNat + 24) →
          Mf.getMem y = M'.getMem y := fun y hy => by rw [← hMf]; exact hdr_keep (M := M') (by omega) hy
      have hMs : ∀ y : Word, top.toNat - 48 ≤ y.toNat → y.toNat < top.toNat →
          Mf.getMem y = (mem0 m top ret regs).getMem y := fun y h1 h2 => by
        rw [hMfk y (by omega), hSv' y h1 h2]
    -- the saves restored
    · rw [Tactic.rf_get_x1]
      exact (hSv' _ (by rw [e8]; omega) (by rw [e8]; omega)).trans (mem0_read (by omega)).1
    · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [Tactic.rf_get_x8]
        exact (hSv' _ (by rw [e16]; omega) (by rw [e16]; omega)).trans (mem0_read (by omega)).2.1
      · rw [Tactic.rf_get_x9]
        exact (hSv' _ (by rw [e24]; omega) (by rw [e24]; omega)).trans (mem0_read (by omega)).2.2.1
      · rw [Tactic.rf_get_x18]
        exact (hSv' _ (by rw [e32]; omega) (by rw [e32]; omega)).trans (mem0_read (by omega)).2.2.2.1
      · rw [Tactic.rf_get_x19]
        exact (hSv' _ (by rw [e40]; omega) (by rw [e40]; omega)).trans (mem0_read (by omega)).2.2.2.2.1
      · rw [Tactic.rf_get_x20]
        exact (hSv' _ (by rw [e48]) (by rw [e48]; omega)).trans (mem0_read (by omega)).2.2.2.2.2
    -- the frame
    · intro y hy
      rw [hMfk y fun h => hy (HeapW.out h), hkeep y fun h => hy (hfreeW _ y h.1 h.2), hFr y fun h => hy (hsub y h)]
    -- the post
    · refine ⟨g', ⟨q, alignSize (16 * fs.length)⟩ :: live,
        allocAt_keep (W := fun y => (regs .x10).toNat ≤ y.toNat ∧ y.toNat < (regs .x10).toNat + 24) hA'
          (fun y hy => hMfk y hy)
          fun a (ha : (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24) => ⟨by omega, by omega⟩,
        by rw [hP]; exact (ghost_alloc_fresh (own := []) hgk.1 hpre_30 ⟨1, rfl⟩ hg).2.1,
        [⟨q, alignSize (16 * fs.length)⟩], rfl, by simpa using hfresh, ?_⟩
      rw [← hMf]
      have hl : ((fs.map (beta + ·)).map Model.limbs).length = fs.length := by simp
      rw [← hl]
      exact vecAt_hdr (by omega) (by rw [hl]; omega) (by rw [hl, hq]; omega)
        (.inr ⟨by rw [hl]; omega, _, rfl, hq.symm, rfl⟩) (.inr (.inl (by rw [hl, hq]; omega)))
        fun t ht => by
          simp only [List.getElem_map]
          exact hel' t (by simpa using ht) (by simp at ht; omega)
  · -- the entry
    have e0 : fs.length - 1 - (fs.length - 1) = 0 := by omega
    refine ⟨⟨rfl, hx8, by rw [e0]; rfl, rfl, rfl, rfl, by rw [e0]; rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      by omega, hAt, fun y hy => ?_, fun y h1 h2 => ?_, ?_, ?_, by simp [hret1_17],
      fun t _ ht => absurd ht (by omega)⟩
    · rw [hst y fun h => hy (StepW.heapW h (fun b hb _ => hb) (by rw [hpre_2, e48]; omega))]
      exact mem0_frame (env := env) (by omega) y fun h => hy (HeapW.stack (by omega) (by rw [hpre_2]; exact h.2))
    · refine hst y fun h => ?_
      rcases h with ⟨-, h⟩ | h | ⟨-, h⟩ | ⟨-, h, -⟩
      · rw [e48] at h; omega
      · exact h
      · omega
      · omega
    · refine EnvH.static_setMem hret1_15 ?_
      rw [eA]; rcases hsl with h | h
      · left; omega
      · right; omega
    · exact hpre_32.after (by simp [hret1_17])

/-- **`from_iter` with closure 5 meets `ShiftedC`**, with its 80 bytes of frame. -/
theorem total (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    (hn : 80 ≤ need) (hae : env.alloc = AllocEnv.image)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hC : AbortsH env p L.capacityOverflow.idx 0)
    (hH : HaltH env p L.halt.idx) : ShiftedC env p i need := by
  intro fs beta live own τ
  refine HoldsTH.of_forall (fun x => run hp hL hD hn hae hF hC hH x live τ fs beta)
    fun _ _ _ _ ⟨hpre, g, hat, hown, hτ⟩ => ?_
  obtain ⟨rfl, -⟩ := id hpre
  exact ⟨g, ⟨hpre, hat, hτ⟩, fun _ _ h => h, fun _ h => h, fun _ _ h => h⟩

open MachineChecked.RiscV.Lift in
/-- **`from_iter` with closure 5 of the faithful image meets `ShiftedC`**, on the image's allocator, for every
`need` at least its 80 bytes. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : GenF.Needs.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapHe708b3b5.FromIter ≤ need) :
    ShiftedC env (liftProg GenF.fns)
      GenF.Idx.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapHe708b3b5.FromIter need :=
  total GenF.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapHe708b3b5.FromIter.tmpl_eq
    GenF.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapHe708b3b5.FromIter.wf rfl
    (by unfold GenF.Needs.Alloc.Vec.SpecFromIterNested.VecE.AsSpecFromIterNestedEMapHe708b3b5.FromIter at hn; omega)
    hae (Alloc.AllocateFirstFit.total_image env) (Alloc.Halt.capacity_overflow_image env 0)
    (Alloc.Halt.halt_image env)

end Rv64mc.ProofF.Bus.Shifted

/-- info: 'Rv64mc.ProofF.Bus.Shifted.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.Shifted.total

/-- info: 'Rv64mc.ProofF.Bus.Shifted.total_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Bus.Shifted.total_image
