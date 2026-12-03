/-
  Rv64mcFaithful.ProofF.Layout.Prod

  **`verifier::layout::prod` is total** (`ProdC`, `Layout/Defs.lean`) over any program holding its template
  (`Rv64mc.GenF.Verifier.Layout.Prod`, 78 instructions), from `allocate_first_fit`'s contract (`AffSpecT`), `E::pow`'s
  (`EPowC`, track F's frozen statement, transcribed in `Layout/Callees.lean`) and `halt`'s.

  `prod(a, b, exponent)` allocates the monomial (16 bytes), stores `min a b` and `max a b` (two branches, four paths
  through the executor, one infeasible), calls `E::pow(GEN, exponent)`, allocates the one-term buffer (40 bytes),
  stores the term (monomial length `2`) and the `Form`'s header at the slot `a0`.

  **The proof**: `spec` (the prologue and the first allocation, to label 29), `mid` (the four paths of `min` and `max`
  to label 36, then `Prod/Tail.lean`'s `tail` on each), then `total`, as `col`'s.

  ## Main results

  * `mid`, `spec`, `prodP_eq`, `total`
-/

import Rv64mcFaithful.ProofF.Layout.Prod.Tail

namespace Rv64mc.ProofF.Layout.Prod

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffW AffPost)
open Rv64mc.ProofF.Alloc.RustAlloc (args4 not_affW)
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Layout.Hyp
open Rv64mc.ProofF.Layout.Col (Wc SlotAt affW_wc toNat_add_lit)
open Rv64mc.GenF.Verifier.Layout.Prod (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need needP : Nat}

-- The cut at label 29, before the `min`/`max` branches.
set_option rv_sym.heap true in
/-- **From label 29** (after the first allocation and `used`'s store): the four paths of `min` and `max`, the two
stores of the monomial, then `tail` at label 36. -/
theorem mid (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hO : Offs env.alloc)
    (i1 : env.alloc.heap = 0xa0002008) (i2 : env.alloc.statSize = 48) (i3 : env.alloc.sizeOff = 0)
    (i4 : env.alloc.nextOff = 8) (i6 : env.alloc.firstNextOff = 16)
    (eA : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = env.alloc.heap)
    (eA8 : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat = env.alloc.heap + 8)
    (hn : 96 + needP ≤ need) (hF : AffSpecT env p L.allocateFirstFit.idx) (hP : EPowC env p L.pow.idx needP)
    (hH : HaltH env p L.halt.idx)
    {h g' : LHeap} {live : List Hole} {q : Nat} (hg : galloc h 16 8 = some (q, g'))
    (hfresh : (⟨q, 16⟩ : Hole) ∉ live) (hhi : g'.list.hi ≤ h.list.hi + 16)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m M1 : MachineState}
    {p1w : Word} {R : Reg → Word}
    (hstop : ∀ fr st r' m', StopX env h live regs m r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsTH.post env (PostX env h live) (Wc env live) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (h2 : regs .x2 = top) (h3 : env.stackLimit.toNat + need ≤ top.toNat) (h17 : top.toNat % 16 = 0)
    (hw : WindowsH env top m) (hs8 : (regs .x10).toNat % 8 = 0) (hsl : SlotAt live top (regs .x10).toNat)
    (hA1 : AllocAt env.alloc M1 g' (⟨q, 16⟩ :: live)) (hS1 : env.Static M1) (hcM1 : M1.code = m.code)
    (hF1 : FrameW (Wc env live regs m) m M1) (hsv : Saved top ret regs M1) (hq : p1w.toNat = q)
    (hqb : env.alloc.bottom ≤ q) (hqt : q + 16 ≤ env.alloc.top) (hq8 : q % 8 = 0)
    (hR : R .x2 = top + 18446744073709551520#64 ∧ R .x8 = regs .x10 ∧
      R .x9 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64 ∧ R .x18 = regs .x13 ∧ R .x19 = regs .x11 ∧
      R .x20 = regs .x12 ∧ R .x21 = L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo ∧ R .x22 = p1w ∧ R .x23 = regs .x23 ∧
      R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 58, ret, top⟩ :: rest, R, M1⟩ := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, -⟩ := hw.winFacts
  have hp18 := toNat_add_lit (w := p1w) (k := 8) (by omega)
  have hm1q : Hole.Mem ⟨q, 16⟩ p1w.toNat := by simp only [Hole.Mem, Hole.stop]; omega
  have hm1q' : Hole.Mem ⟨q, 16⟩ (p1w + 8#64).toNat := by simp only [Hole.Mem, Hole.stop]; omega
  have e8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := toNat_neg rfl (by omega)
  have e16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := toNat_neg rfl (by omega)
  have e24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := toNat_neg rfl (by omega)
  have e32 : (top + 18446744073709551584#64).toNat = top.toNat - 32 := toNat_neg rfl (by omega)
  have e40 : (top + 18446744073709551576#64).toNat = top.toNat - 40 := toNat_neg rfl (by omega)
  have e48 : (top + 18446744073709551568#64).toNat = top.toNat - 48 := toNat_neg rfl (by omega)
  have e56 : (top + 18446744073709551560#64).toNat = top.toNat - 56 := toNat_neg rfl (by omega)
  have e64 : (top + 18446744073709551552#64).toNat = top.toNat - 64 := toNat_neg rfl (by omega)
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := hsv
  have hK := fun _ : True => And.intro s1 <| And.intro s2 <| And.intro s3 <| And.intro s4 <| And.intro s5 <|
    And.intro s6 <| And.intro s7 <| And.intro s8 <| And.intro hA1 <| And.intro hF1 <| And.intro hS1 hsl
  clear s1 s2 s3 s4 s5 s6 s7 s8 hA1 hF1 hS1 hsl
  rv_introT hR
  rv_symTH hp stop [72] with [hL]
  -- label 36, on each path (the executor closes the monomial's stores): `tail`
  all_goals obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, hA1, hF1, hS1, hsl⟩ := hK trivial
  all_goals refine tail hp hL hO i1 i2 i3 i4 i6 eA eA8 hn hF hP hH hg hfresh hhi hstop hk h2 h3
              h17 hw hs8 hsl ?_ ?_ ?_ ?_ ?_ hq ?_ ?_
              ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  iterate 4
    · exact allocAt_keep' (W := fun a => a = p1w ∨ a = p1w + 8#64) hA1
        (((FrameW.refl _ _).setMem (Or.inl rfl)).setMem (Or.inr rfl)) fun a ha => by
          rcases ha with ha | ha <;> rw [ha]
          · exact ⟨by omega, live_not_hole hA1.1 (List.mem_cons_self ..) hm1q⟩
          · exact ⟨by omega, live_not_hole hA1.1 (List.mem_cons_self ..) hm1q'⟩
    · exact EnvH.static_setMem (EnvH.static_setMem hS1 (.inl (by omega))) (.inl (by omega))
    · simp only [MachineState.code_setMem, hcM1]
    · exact (hF1.setMem (HeapW.free (by omega) (by omega) fun c hc => fresh_not_mem hA1.1 hfresh hm1q c hc)).setMem
        (HeapW.free (by omega) (by omega) fun c hc => fresh_not_mem hA1.1 hfresh hm1q' c hc)
    · have key : ∀ X Y a : Word, top.toNat - 64 ≤ a.toNat → a.toNat < top.toNat →
          ((M1.setMem p1w X).setMem (p1w + 8#64) Y).getMem a = M1.getMem a := fun X Y a h1 h2 => by
        rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
      exact ⟨(key _ _ _ (by omega) (by omega)).trans s1, (key _ _ _ (by omega) (by omega)).trans s2,
        (key _ _ _ (by omega) (by omega)).trans s3, (key _ _ _ (by omega) (by omega)).trans s4,
        (key _ _ _ (by omega) (by omega)).trans s5, (key _ _ _ (by omega) (by omega)).trans s6,
        (key _ _ _ (by omega) (by omega)).trans s7, (key _ _ _ (by omega) (by omega)).trans s8⟩
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.min_le_left _ _) (regs .x11).isLt)]
      bv_omega
    · rw [MachineState.getMem_setMem_eq]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (regs .x11).isLt; have := (regs .x12).isLt; omega)]
      bv_omega

-- The prologue, the first allocation and the monomial's stores.
set_option maxHeartbeats 800000 in -- one executor run: 29 instructions, one call, then the cut's facts
set_option rv_sym.heap true in
/-- **`prod`'s exact contract** over the ghost allocator `h` at entry: `PostX` or `StopX`. -/
theorem spec (hae : env.alloc = AllocEnv.image) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hD : L.d_ALLOCATOR.addr = 0xa0002008#64) (hn : 96 + needP ≤ need)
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
  rv_autoTH hp stop [58] with [hL] using [hF', hH]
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
  all_goals have e88 : (top + 18446744073709551528#64).toNat = top.toNat - 88 := toNat_neg rfl (by omega)
  all_goals have e96 : (top + 18446744073709551520#64).toNat = top.toNat - 96 := toNat_neg rfl (by omega)
  all_goals have hM : AllocAt env.alloc (mem0 m top ret regs) h live :=
              allocAt_keep (W := fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat)
                ⟨⟨hpre_5, hpre_6, hpre_7, hpre_8⟩, hpre_9, hpre_10, hpre_11, hpre_12, hpre_13, hpre_14⟩
                (((((((((FrameW.refl _ _).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩).setMem
                  ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩).setMem
                  ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩).setMem ⟨by omega, by omega⟩)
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
              (args4 (top + 18446744073709551528#64) (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64) 8#64 16#64)
              (mem0 m top ret regs) r1 m1 := hret1_16
  all_goals have hfr : FrameW (AffW h.list.holes
              (args4 (top + 18446744073709551528#64) (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64) 8#64 16#64)
              (mem0 m top ret regs)) (mem0 m top ret regs) m1 := hret1_14
  all_goals have hs8 : (top + 18446744073709551536#64).toNat = (top + 18446744073709551528#64).toNat + 8 := by
              rw [e80, e88]; omega
  -- `Err`
  · have := alloc_site_err (s8 := top + 18446744073709551536#64) (g := h) (M := mem0 m top ret regs) (m1 := m1)
      (r' := r1) (regs := args4 (top + 18446744073709551528#64) (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64) 8#64 16#64)
      (show (8#64 : Word).toNat ∣ 8 from ⟨1, rfl⟩) hpost hs8 hc
    simp only [args4, show (8#64 : Word).toNat = 8 from rfl, show (16#64 : Word).toNat = 16 from rfl] at this
    exact .inl this
  obtain ⟨q, g', hg, hq, hAt, hfresh, hhi, ⟨hqb, hqt, hq8⟩, -⟩ := alloc_site (r' := r1) (sp := top)
                (regs := args4 (top + 18446744073709551528#64) (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64) 8#64 16#64)
                (a := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (s := top + 18446744073709551544#64) hO hM (le_refl _)
                eA8 (show env.stackLimit.toNat ≤ (top + 18446744073709551528#64).toNat by omega)
                (show (top + 18446744073709551528#64).toNat + 24 ≤ top.toNat by omega)
                (show (8#64 : Word).toNat ∣ 8 from ⟨1, rfl⟩) hfr hpost hs8 (by assumption) eA
                (show (top + 18446744073709551544#64).toNat = (top + 18446744073709551528#64).toNat + 16 by
                  rw [e72, e88]; omega) rfl
  simp only [args4, show (8#64 : Word).toNat = 8 from rfl, show (16#64 : Word).toNat = 16 from rfl,
    show alignSize 16 = 16 by decide] at hg hq hAt hfresh hhi hqt
  generalize hp1 : MachineState.getMem m1 (top + 18446744073709551528#64) = p1w at *
  -- label 29: the cut's facts, then `mid`
  have hk0 : ∀ a : Word, top.toNat - 64 ≤ a.toNat → a.toNat < top.toNat →
      m1.getMem a = (mem0 m top ret regs).getMem a := fun a h1 h2 =>
    hfr a (not_affW (by show (top + 18446744073709551528#64).toNat + 24 ≤ _; rw [e88]; omega)
      (by show (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo + 8#64).toNat + 16 ≤ _; rw [eA8]; omega)
      fun g hg => by have := (hpre_7.hole g hg).2.2.2.2; rw [hpre_6] at this; omega)
  have hm0 : Saved top ret regs (mem0 m top ret regs) := by
    unfold mem0 Saved
    simp (disch := (apply Tactic.ne_of_toNat; (try rw [e8, e16, e24, e32, e40, e48, e56, e64] at *); omega))
      only [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne, and_self]
  have hW0 : FrameW (Wc env live regs m) m (mem0 m top ret regs) :=
    ((((((((FrameW.refl _ _).setMem (HeapW.stack (by omega) (by rw [hpre_2]; omega))).setMem
      (HeapW.stack (by omega) (by rw [hpre_2]; omega))).setMem
      (HeapW.stack (by omega) (by rw [hpre_2]; omega))).setMem
      (HeapW.stack (by omega) (by rw [hpre_2]; omega))).setMem
      (HeapW.stack (by omega) (by rw [hpre_2]; omega))).setMem
      (HeapW.stack (by omega) (by rw [hpre_2]; omega))).setMem
      (HeapW.stack (by omega) (by rw [hpre_2]; omega))).setMem
      (HeapW.stack (by omega) (by rw [hpre_2]; omega))
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := hm0
  refine mid hp hL hO i1 i2 i3 i4 i6 eA eA8 hn hF hP hH hg hfresh hhi hstop hk hpre_2 hpre_3
    hpre_17 hpre_18 hpre_15 (by rw [← hpre_2]; exact hpre_16) hAt ?_ ?_ ?_ ?_ hq hqb hqt hq8
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact EnvH.static_setMem hret1_15 (by rw [eA]; omega)
  · simp only [MachineState.code_setMem, hret1_17]
  · exact (hW0.trans hfr fun a ha => affW_wc ⟨hpre_5, hpre_6, hpre_7, hpre_8⟩ (fun c hc => hc)
      (by rw [e88]; omega) (by rw [hpre_2, e88]; omega) (by rw [eA8]; omega) (by rw [eA8]; omega) ha).setMem
      (HeapW.static (by rw [eA]) (by rw [eA]; omega))
  · have key : ∀ a : Word, top.toNat - 64 ≤ a.toNat → a.toNat < top.toNat →
        (m1.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (m1.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) +
          m1.getMem (top + 18446744073709551544#64))).getMem a = (mem0 m top ret regs).getMem a := fun a h1 h2 => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), hk0 a h1 h2]
    exact ⟨(key _ (by omega) (by omega)).trans s1, (key _ (by omega) (by omega)).trans s2,
      (key _ (by omega) (by omega)).trans s3, (key _ (by omega) (by omega)).trans s4,
      (key _ (by omega) (by omega)).trans s5, (key _ (by omega) (by omega)).trans s6,
      (key _ (by omega) (by omega)).trans s7, (key _ (by omega) (by omega)).trans s8⟩

/-- `prodP` is the two blocks' sizes. -/
theorem prodP_eq : prodP = 56 := by decide

/-- **`prod` is total** (`ProdC`), from `spec` at the entry's ghost allocator: `PostX` gives `FreshForm` of `prodRust`
at drift `prodP`, `StopX` the abort without room for the two blocks. -/
theorem total (hae : env.alloc = AllocEnv.image) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hD : L.d_ALLOCATOR.addr = 0xa0002008#64) (hn : 96 + needP ≤ need)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hP : EPowC env p L.pow.idx needP)
    (hH : HaltH env p L.halt.idx) : ProdC env p i need := by
  intro live own τ
  refine HoldsTH.of_forall (fun h : LHeap => spec hae hp hL hD hn hF hP hH h live)
    fun _ regs m _ ⟨⟨hown, hslot⟩, h, hA, _, hτ⟩ => ?_
  subst hown
  refine ⟨h, ⟨hA, hslot⟩, fun r' m' ⟨q1, q2, g2, hA2, hhi, hf1, hf2, hfm⟩ => ?_, fun _ ha => ha,
    fun r' m' ⟨h2, hs⟩ => ⟨h2, fun hroom => ?_⟩⟩
  · refine ⟨g2, _, hA2, ⟨fun b hb _ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb), fun b hb hbl => ?_⟩,
      [⟨q2, 40⟩, ⟨q1, 16⟩], hfm, List.Perm.refl _, fun b hb => ?_⟩
    · have := hA2.1.2.2.1.stop_le_hi hb
      simp only [prodP_eq]; omega
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
      rcases hb with rfl | rfl
      · exact fun h => hf2 (List.mem_cons_of_mem _ h)
      · exact hf1
  · simp only [Room, prodP_eq] at hroom
    rcases hs with hn1 | ⟨q, g, -, hgo, hhi, hn2⟩
    · exact galloc_none_not_room hA.1 hτ ⟨1, rfl⟩ hn1
        (by unfold Room; rw [show alignSize 16 = 16 by decide]; omega)
    · exact galloc_none_not_room hgo (show g.list.hi ≤ τ + 16 by omega) ⟨1, rfl⟩ hn2
        (by unfold Room; rw [show alignSize 40 = 40 by decide]; omega)

/--
info: 'Rv64mc.ProofF.Layout.Prod.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms total

end Rv64mc.ProofF.Layout.Prod
