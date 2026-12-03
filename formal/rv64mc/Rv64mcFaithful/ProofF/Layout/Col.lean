/-
  Rv64mcFaithful.ProofF.Layout.Col

  **`verifier::layout::col` is total** (`ColC`, `Layout/Defs.lean`) over any program holding its template
  (`Rv64mc.GenF.Verifier.Layout.Col`, 68 instructions), from `allocate_first_fit`'s contract (`AffSpecT`), `E::pow`'s
  (`EPowC`, track F's frozen statement, transcribed in `Layout/Callees.lean`) and `halt`'s.

  `col(index, exponent)` allocates the monomial `vec![index]` (8 bytes, `alloc_site`), stores `index`, calls
  `E::pow(GEN, exponent)`, allocates the one-term buffer (40 bytes), stores the term and the `Form`'s header at the
  result's slot `a0`. Either allocation failing halts (`alloc_site_err`): then there is no `Room` for the two blocks.

  **The proof**: an exact contract over the ghost allocator at entry (`spec`: the prologue and the first allocation,
  then `Col/Tail.lean`'s `tail` at label 28), then the summary (`total`): `FreshForm` of `colRust` at peak and drift
  `colP`, the abort exactly without `Room` for them.

  ## Main results

  * `spec`, `colP_eq`, `total`
-/

import Rv64mcFaithful.ProofF.Layout.Col.Tail

namespace Rv64mc.ProofF.Layout.Col

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffW AffPost)
open Rv64mc.ProofF.Alloc.RustAlloc (args4 not_affW)
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Layout.Hyp
open Rv64mc.GenF.Verifier.Layout.Col (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need needP : Nat}

-- The prologue and the first allocation.
set_option maxHeartbeats 750000 in -- one executor run: 28 instructions, two calls, then the cut's facts
set_option rv_sym.heap true in
/-- **`col`'s exact contract** over the ghost allocator `h` at entry: `PostX` or `StopX`. -/
theorem spec (hae : env.alloc = AllocEnv.image) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hD : L.d_ALLOCATOR.addr = 0xa0002008#64) (hn : 80 + needP ≤ need)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hP : EPowC env p L.pow.idx needP)
    (hH : HaltH env p L.halt.idx) (h : LHeap) (live : List Hole) :
    HoldsTH env p i need (fun regs m => AllocAt env.alloc m h live ∧ HdrH live [] (regs .x2) (regs .x10).toNat 24)
      (PostX env h live) (Wc env live) (StopX env h live) := by
  have hO := offs_of_image hae
  have hF' := hF h.list.holes
  have hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans hD
  obtain ⟨i1, i2, i3, i4, -, i6, -⟩ := imgFacts hae
  have eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  have eA8 : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = env.alloc.heap + 8 := by
    rw [hA8, i1]; rfl
  rv_autoTH hp stop [56] with [hL] using [hF', hH]
  all_goals obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, -⟩ := hpre_18.winFacts
  all_goals have e8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := toNat_neg rfl (by omega)
  all_goals have e16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := toNat_neg rfl (by omega)
  all_goals have e24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := toNat_neg rfl (by omega)
  all_goals have e32 : (top + 18446744073709551584#64).toNat = top.toNat - 32 := toNat_neg rfl (by omega)
  all_goals have e40 : (top + 18446744073709551576#64).toNat = top.toNat - 40 := toNat_neg rfl (by omega)
  all_goals have e48 : (top + 18446744073709551568#64).toNat = top.toNat - 48 := toNat_neg rfl (by omega)
  all_goals have e56 : (top + 18446744073709551560#64).toNat = top.toNat - 56 := toNat_neg rfl (by omega)
  all_goals have e64 : (top + 18446744073709551552#64).toNat = top.toNat - 64 := toNat_neg rfl (by omega)
  all_goals have e72 : (top + 18446744073709551544#64).toNat = top.toNat - 72 := toNat_neg rfl (by omega)
  all_goals have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 := toNat_neg rfl (by omega)
  all_goals have hM : AllocAt env.alloc (mem0 m top ret regs) h live :=
              allocAt_keep (W := fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat)
                ⟨⟨hpre_5, hpre_6, hpre_7, hpre_8⟩, hpre_9, hpre_10, hpre_11, hpre_12, hpre_13, hpre_14⟩
                ((((((((FrameW.refl _ _).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩).setMem
                  ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩).setMem
                  ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩)
                fun a ha => ⟨by omega, by omega⟩
  -- `allocate_first_fit`'s precondition
  · have := hM.2.2.2.2.2.2
    rw [i3, i4, i6] at this
    rw [eA8]; convert this using 2
    rfl
  · exact fun g hg => by have := (holesOk_of_canon hpre_7).1 g hg; rw [hpre_5, hpre_6] at this; exact this
  · exact (holesOk_of_canon hpre_7).2
  · exact ⟨1, rfl⟩
  all_goals have hpost : AffPost h.list.holes
              (args4 (top + 18446744073709551536#64) (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64) 8#64 8#64)
              (mem0 m top ret regs) r1 m1 := hret1_16
  all_goals have hfr : FrameW (AffW h.list.holes
              (args4 (top + 18446744073709551536#64) (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64) 8#64 8#64)
              (mem0 m top ret regs)) (mem0 m top ret regs) m1 := hret1_14
  all_goals have hs8 : (top + 18446744073709551544#64).toNat = (top + 18446744073709551536#64).toNat + 8 := by
              rw [e72, e80]; omega
  -- `Err`
  · have := alloc_site_err (s8 := top + 18446744073709551544#64) (g := h) (M := mem0 m top ret regs) (m1 := m1)
      (r' := r1) (regs := args4 (top + 18446744073709551536#64) (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64) 8#64 8#64)
      (show (8#64 : Word).toNat ∣ 8 from ⟨1, rfl⟩) hpost hs8 hc
    simp only [args4, show (8#64 : Word).toNat = 8 from rfl] at this
    exact .inl this
  all_goals obtain ⟨q, g', hg, hq, hAt, hfresh, hhi, ⟨hqb, hqt, hq8⟩, -⟩ := alloc_site (r' := r1) (sp := top)
                (regs := args4 (top + 18446744073709551536#64) (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64) 8#64 8#64)
                (a := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (s := top + 18446744073709551552#64) hO hM (le_refl _)
                eA8 (show env.stackLimit.toNat ≤ (top + 18446744073709551536#64).toNat by omega)
                (show (top + 18446744073709551536#64).toNat + 24 ≤ top.toNat by omega)
                (show (8#64 : Word).toNat ∣ 8 from ⟨1, rfl⟩) hfr hpost hs8 hc eA
                (show (top + 18446744073709551552#64).toNat = (top + 18446744073709551536#64).toNat + 16 by
                  rw [e64, e80]; omega) rfl
  all_goals simp only [args4, show (8#64 : Word).toNat = 8 from rfl] at hg hq hAt hfresh hhi hqt
  all_goals rw [show alignSize 8 = 16 by decide] at hqt hAt hfresh hhi
  all_goals generalize hp1 : MachineState.getMem m1 (top + 18446744073709551536#64) = p1w at *
  -- the store of `index`
  · exact hpre_18.heap (by omega) (by omega)
  · omega
  · exact WindowsH.noCodeAt_of_code hpre_18 (by simp only [MachineState.code_setMem, hret1_17])
      (hpre_18.heap (by omega) (by omega)) (by decide)
  -- label 28
  · have hk0 : ∀ a : Word, top.toNat - 56 ≤ a.toNat → a.toNat < top.toNat →
        ((m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) +
          m1.getMem (top + 18446744073709551552#64))).setMem p1w (regs .x11)).getMem a =
          (mem0 m top ret regs).getMem a := fun a h1 h2 => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eA]; omega)),
        hfr a (not_affW (by show (top + 18446744073709551536#64).toNat + 24 ≤ _; rw [e80]; omega)
          (by show (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat + 16 ≤ _; rw [eA8]; omega)
          fun g hg => by have := (hpre_7.hole g hg).2.2.2.2; rw [hpre_6] at this; omega)]
    have hm0 : Saved top ret regs (mem0 m top ret regs) := by
      unfold mem0 Saved
      simp (disch := (apply Tactic.ne_of_toNat; (try simp only [e8, e16, e24, e32, e40, e48, e56]); omega)) only
        [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne, and_self]
    obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hm0
    refine tail hp hL hO i1 i2 i3 i4 i6 eA eA8 hn hF hP hH hg hfresh hhi hstop hk hpre_2 hpre_3 hpre_17 hpre_18
      hpre_15 (by rw [← hpre_2]; exact hpre_16) ?_ ?_ ?_ ?_
      ⟨(hk0 _ (by omega) (by omega)).trans s1, (hk0 _ (by omega) (by omega)).trans s2,
        (hk0 _ (by omega) (by omega)).trans s3, (hk0 _ (by omega) (by omega)).trans s4,
        (hk0 _ (by omega) (by omega)).trans s5, (hk0 _ (by omega) (by omega)).trans s6,
        (hk0 _ (by omega) (by omega)).trans s7⟩ hq MachineState.getMem_setMem_eq
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact allocAt_keep' (W := fun a => a = p1w) hAt ((FrameW.refl _ _).setMem rfl) fun a ha => by
        rw [ha]
        exact ⟨by omega, live_not_hole hAt.1 (List.mem_cons_self ..)
          (show Hole.Mem ⟨q, 16⟩ p1w.toNat by simp only [Hole.Mem, Hole.stop]; omega)⟩
    · exact EnvH.static_setMem (EnvH.static_setMem hret1_15 (by rw [eA]; omega)) (.inl (by omega))
    · simp only [MachineState.code_setMem, hret1_17]
    · have hW0 : FrameW (Wc env live regs m) m (mem0 m top ret regs) :=
        (((((((FrameW.refl _ _).setMem (HeapW.stack (by omega) (by rw [hpre_2]; omega))).setMem
          (HeapW.stack (by omega) (by rw [hpre_2]; omega))).setMem
          (HeapW.stack (by omega) (by rw [hpre_2]; omega))).setMem
          (HeapW.stack (by omega) (by rw [hpre_2]; omega))).setMem
          (HeapW.stack (by omega) (by rw [hpre_2]; omega))).setMem
          (HeapW.stack (by omega) (by rw [hpre_2]; omega))).setMem
          (HeapW.stack (by omega) (by rw [hpre_2]; omega))
      exact ((hW0.trans hfr fun a ha => affW_wc ⟨hpre_5, hpre_6, hpre_7, hpre_8⟩ (fun c hc => hc)
          (by rw [e80]; omega)
          (by rw [hpre_2, e80]; omega) (by rw [eA8]; omega) (by rw [eA8]; omega) ha).setMem
        (HeapW.static (by rw [eA]) (by rw [eA]; omega))).setMem
        (HeapW.free (by omega) (by omega) fun c hc => fresh_not_mem hAt.1 hfresh
          (show Hole.Mem ⟨q, 16⟩ p1w.toNat by simp only [Hole.Mem, Hole.stop]; omega) c hc)

/-- `colP` is the two blocks' sizes. -/
theorem colP_eq : colP = 56 := by decide

/-- **`col` is total** (`ColC`), from `spec` at the entry's ghost allocator: `PostX` gives `FreshForm` of `colRust`
at drift `colP`, `StopX` the abort without room for the two blocks. -/
theorem total (hae : env.alloc = AllocEnv.image) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hD : L.d_ALLOCATOR.addr = 0xa0002008#64) (hn : 80 + needP ≤ need)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hP : EPowC env p L.pow.idx needP)
    (hH : HaltH env p L.halt.idx) : ColC env p i need := by
  intro live own τ
  refine HoldsTH.of_forall (fun h : LHeap => spec hae hp hL hD hn hF hP hH h live)
    fun _ regs m _ ⟨⟨hown, hslot⟩, h, hA, _, hτ⟩ => ?_
  subst hown
  refine ⟨h, ⟨hA, hslot⟩, fun r' m' ⟨q1, q2, g2, hA2, hhi, hf1, hf2, hfm⟩ => ?_, fun _ ha => ha,
    fun r' m' ⟨h2, hs⟩ => ⟨h2, fun hroom => ?_⟩⟩
  · refine ⟨g2, _, hA2, ⟨fun b hb _ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb), fun b hb hbl => ?_⟩,
      [⟨q2, 40⟩, ⟨q1, 16⟩], hfm, List.Perm.refl _, fun b hb => ?_⟩
    · have := hA2.1.2.2.1.stop_le_hi hb
      simp only [colP_eq]; omega
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
      rcases hb with rfl | rfl
      · exact fun h => hf2 (List.mem_cons_of_mem _ h)
      · exact hf1
  · simp only [Room, colP_eq] at hroom
    rcases hs with hn1 | ⟨q, g, -, hgo, hhi, hn2⟩
    · exact galloc_none_not_room hA.1 hτ ⟨1, rfl⟩ hn1
        (by unfold Room; rw [show alignSize 8 = 16 by decide]; omega)
    · exact galloc_none_not_room hgo (show g.list.hi ≤ τ + 16 by omega) ⟨1, rfl⟩ hn2
        (by unfold Room; rw [show alignSize 40 = 40 by decide]; omega)

/--
info: 'Rv64mc.ProofF.Layout.Col.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms total

end Rv64mc.ProofF.Layout.Col
