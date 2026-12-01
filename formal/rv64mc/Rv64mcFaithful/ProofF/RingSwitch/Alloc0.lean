/-
  Rv64mcFaithful.ProofF.RingSwitch.Alloc0

  `ring_switch`'s second part: the challenges' buffer (`samples(16)`'s `Vec::with_capacity(16)`, 256 bytes), from label
  37 (index 74): `allocate_first_fit`, the halt on `Err`, `used` raised (the inlined `alloc`), the first challenge
  taken from the pending one where the transcript has one, to label 62 (index 124, the first `duplex`) or label 77
  (index 154, the second), each entered with `RegsS`, `Kept` and the heap `HeapS`.

  ## Main definitions

  * `RegsS`, `HeapS`

  ## Main results

  * `fresh_disj`, `alloc0`
-/

import Rv64mcFaithful.ProofF.RingSwitch.Entry

namespace Rv64mc.ProofF.RingSwitch

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.GenF.Verifier.RingSwitch.RingSwitch (Link tmpl)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffPre AffPost AffW)

/-- The registers in the challenges' loop: the frame's `sp`, the allocator, the slot, its `HoleList`, the point's
header, `s`, the transcript, the buffer `P`, `s0 = 1`. -/
def RegsS (L : Link) (top : Word) (regs R : Reg → Word) (P : Word) : Prop :=
  R .x2 = top + 18446744073709550960#64 ∧ R .x9 = L.d_ALLOCATOR.addr ∧ R .x18 = regs .x10 ∧
    R .x19 = L.d_ALLOCATOR.addr + 8#64 ∧ R .x20 = regs .x11 ∧ R .x21 = regs .x13 ∧ R .x22 = regs .x14 ∧
    R .x23 = regs .x12 ∧ R .x26 = P ∧ R .x8 = 1#64

/-- **The heap after the challenges' allocation**: the allocator in memory with the block `P` (256 bytes) in use
besides the entry's, fresh, apart from them, its top at most `τ + 256`, the entry's owned blocks in use. -/
def HeapS (env : EnvH) (live own : List Hole) (τ : Nat) (P : Word) (M : MachineState) : Prop :=
  ∃ h1, AllocAt env.alloc M h1 (⟨P.toNat, 256⟩ :: live) ∧ (∀ b ∈ own, b ∈ live) ∧ h1.list.hi ≤ τ + 256 ∧
    PostRel live own τ 256 (⟨P.toNat, 256⟩ :: live) ∧ (⟨P.toNat, 256⟩ : Hole) ∉ live ∧
    env.alloc.bottom ≤ P.toNat ∧ P.toNat + 256 ≤ env.alloc.top ∧ P.toNat % 8 = 0

/-- A block allocated last is apart from the others in use. -/
theorem fresh_disj {l : HoleList} {S : Hole} {live : List Hole} (hc : Canon l (S :: live)) :
    ∀ b ∈ live, Disj S b :=
  (List.pairwise_cons.1 (List.pairwise_append.1 hc.disj).2.1).1

-- measured 261k (`#count_heartbeats`, `Elab.async false`): one executor run, the allocation and both continuations
set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- **The challenges' buffer**, from label 37 to the first two `duplex` calls' labels. -/
theorem alloc0 (env : EnvH) (Tr : Word → MachineState → Prop) (hTL : TrLocal env Tr) (hO : Offs env.alloc)
    (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hD : (L.d_ALLOCATOR.addr).toNat = env.alloc.heap) {need : Nat} (hn : 656 ≤ need)
    (haff : AffSpecT env p L.allocateFirstFit.idx) (hhalt : HaltH env p L.halt.idx) {live own : List Hole}
    {τ : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hpre : HoldsTH.pre env need (fun regs m => RsPre env Tr own regs m ∧ HeapPre env.alloc live own τ m) ret top
      regs m)
    (hstop : ∀ fr st r' m', r' .x10 = 2 → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (h62 : ∀ R M, RegsS L top regs R (R .x26) ∧ Kept env Tr live own ret top regs m M ∧
      HeapS env live own τ (R .x26) M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 124, ret, top⟩ :: rest, R, M⟩)
    (h77 : ∀ R M, RegsS L top regs R (R .x26) ∧ Kept env Tr live own ret top regs m M ∧
      HeapS env live own τ (R .x26) M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 154, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Regs37 L top regs R ∧ Kept env Tr live own ret top regs m M ∧ HeapPre env.alloc live own τ M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 74, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hK, hH⟩
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨hP, -⟩, hal⟩, hW⟩ := hpre
  subst hra hsp
  have hsl := hW.stackLimit_ge
  have htl := hW.top_le
  have hlim : env.stackLimit.toNat + 656 ≤ (regs .x2).toNat := by omega
  obtain ⟨h5, h6, h7, h8, h9, h10, aST, aHT, aSH, ⟨h14, h15, h16⟩, -, -⟩ := id hP
  simp only [trSize] at h15
  have hly := env.layout
  obtain ⟨hS, hF, hst', hc, hT⟩ := hK
  obtain ⟨hl, hA, ho, hτ⟩ := hH
  have hag := hW.alloc_ge
  have hss := env.stat_le_stack
  have ha8 := env.alloc_fields.1
  have hsf := env.alloc_fields.2.2.1 env.alloc.firstNextOff (by simp)
  obtain ⟨hOs, hOn, hOfs, hOfn, hOb, hOt, hOp, hOu⟩ := hO
  have hu8 : 8 ≤ env.alloc.statSize := by
    have := env.alloc_fields.2.2.1 env.alloc.usedOff (by simp); omega
  have ha := haff hl.list.holes
  rv_introT hR
  have e8 : (L.d_ALLOCATOR.addr + 8#64).toNat = env.alloc.heap + 8 := by
    rw [BitVec.toNat_add, hD, BitVec.toNat_ofNat]; omega
  have hHO := holesOk_of_canon hA.1.2.2.1
  rw [hA.1.1, hA.1.2.1] at hHO
  have hHA := hA.2.2.2.2.2.2
  rw [hOs, hOn, hOfn] at hHA
  rv_symT hp stop [88] with [hL, hlim] using [ha]
  all_goals try first
    | exact hst'
    | (rw [e8, show env.alloc.heap + 8 + 8 = env.alloc.heap + 16 by omega]; exact hHA)
    | exact hHO.1
    | exact hHO.2
    | omega
    | exact ⟨1, rfl⟩
    | (refine (hW.callee ?_).after hc
       show (regs .x2 + 18446744073709550960#64).toNat ≤ (regs .x2).toNat
       rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  -- after `allocate_first_fit`: its frame
  have er : (regs .x2 + 18446744073709551488#64).toNat = (regs .x2).toNat - 128 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hAW : FrameW (fun a => ((regs .x2).toNat - 128 ≤ a.toNat ∧ a.toNat < (regs .x2).toNat - 104) ∨
      a.toNat = env.alloc.heap + 16 ∨ ∃ g ∈ hl.list.holes, g.Mem a.toNat) M m1 := fun a ha =>
    hret1_14 a fun hw => ha (by
      simp only [AffW, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hw
      rcases hw with h | h | h | h | h
      · rw [h, er]; exact .inl ⟨le_refl _, by omega⟩
      · rw [h, BitVec.toNat_add, er]; exact .inl ⟨by norm_num; omega, by norm_num; omega⟩
      · rw [h, BitVec.toNat_add, er]; exact .inl ⟨by norm_num; omega, by norm_num; omega⟩
      · rw [h, BitVec.toNat_add, e8]; exact .inr (.inl (by norm_num; omega))
      · exact .inr (.inr h))
  have hc1 : m1.code = m.code := hret1_17.trans hc
  have h256 : alignSize 256 = 256 := alignSize_eq ⟨32, rfl⟩ (by decide)
  simp only [show (256#64).toNat = 256 from rfl, show (8#64).toNat = 8 from rfl, h256, er] at hret1_16
  have w8 : (regs .x2 + 18446744073709551496#64).toNat = (regs .x2).toNat - 128 + 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have w16 : (regs .x2 + 18446744073709551504#64).toNat = (regs .x2).toNat - 128 + 16 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rcases hff : firstFit hl.list.holes 256 8 with _ | ⟨P, hs'⟩ <;> simp only [hff] at hret1_16
  · -- `Err`: the halt
    obtain ⟨hz, -⟩ := hret1_16
    rw [memNat_word w8] at hz
    have hz' : m1.getMem (regs .x2 + 18446744073709551496#64) = 0#64 := BitVec.eq_of_toNat_eq hz
    rv_symT hp stop [94] with [hL, hlim, hz'] using [hhalt]
    · exact absurd hz' hc
    · refine (hW.callee ?_).after hc1
      show (regs .x2 + 18446744073709550960#64).toNat ≤ (regs .x2).toNat
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · -- `Ok`: `used` raised, the first challenge
    obtain ⟨hp0, hp8, hp16, hH'⟩ := hret1_16
    rw [memNat_word er] at hp0
    subst hp0
    rw [memNat_word w8] at hp8
    rw [memNat_word w16] at hp16
    have h8' : m1.getMem (regs .x2 + 18446744073709551496#64) = 8#64 := BitVec.eq_of_toNat_eq hp8
    rv_symT hp stop [94] with [hL, hlim, h8']
    rotate_left
    · rw [h8'] at hc; exact absurd hc (by decide)
    -- the allocator after `used` is raised
    have hok := env.alloc_ok.2.2.1
    have hfo := env.alloc_fields.2.2.1
    have hnW : ∀ o, o ∈ [env.alloc.firstSizeOff, env.alloc.bottomOff, env.alloc.topOff, env.alloc.pendingOff,
        env.alloc.usedOff] → memNat m1 (env.alloc.heap + o) = memNat M (env.alloc.heap + o) := fun o ho' =>
      memNat_keep hAW fun hw => by
        have h8 := hfo o (by simp at ho' ⊢; omega)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho'
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hw
        rcases hw with h | h | ⟨g, hg, hgm⟩
        · omega
        · omega
        · have := hA.1.2.2.1.hole g hg
          rw [hA.1.1, hA.1.2.1] at this
          simp only [Hole.Mem, Hole.stop] at hgm this
          omega
    have hu1 : (m1.getMem L.d_ALLOCATOR.addr).toNat = hl.used := by
      have h1 := hnW env.alloc.usedOff (by simp)
      have hu := hA.2.2.2.2.2.1
      rw [hOu, Nat.add_zero] at h1 hu
      have hu' : (M.getMem L.d_ALLOCATOR.addr).toNat = hl.used := by rw [← memNat_word hD]; exact hu
      have h1' : (m1.getMem L.d_ALLOCATOR.addr).toNat = (M.getMem L.d_ALLOCATOR.addr).toNat := by
        rw [← memNat_word hD, ← memNat_word hD]; exact h1
      exact h1'.trans hu'
    have hul := GhostOk.used_le hA.1
    have hv : (m1.getMem L.d_ALLOCATOR.addr + m1.getMem (regs .x2 + 18446744073709551504#64)).toNat =
        hl.used + alignSize 256 := by
      rw [BitVec.toNat_add, hu1, hp16, h256]
      have := env.layout; have := env.staticLo.isLt; omega
    have hH2 : HolesAt (memNat m1) env.alloc.sizeOff env.alloc.nextOff (env.alloc.heap + env.alloc.firstNextOff)
        hs' := by
      rw [hOs, hOn, hOfn]; rw [e8, show env.alloc.heap + 8 + 8 = env.alloc.heap + 16 by omega] at hH'; exact hH'
    obtain ⟨hAS, hPR, hfr, hhi⟩ := alloc_step (own := own) hA hτ ⟨1, rfl⟩ (by rw [h256]; exact hff) hH2
      (fun o ho' => hnW o (by simp at ho' ⊢; omega)) hOu hD hv
    have hSb := hAS.1.2.2.1.block _ (List.mem_cons_self ..)
    rw [hAS.1.1, hAS.1.2.1] at hSb
    simp only [Hole.stop, minSize] at hSb
    have hhg := hW.heap_ge
    have hhe := hW.heapEnd_le
    have hP8 : ∀ k : Nat, k < 256 → (m1.getMem (regs .x2 + 18446744073709551488#64) + BitVec.ofNat 64 k).toNat =
        (m1.getMem (regs .x2 + 18446744073709551488#64)).toNat + k := fun k hk => by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    -- what the two continuations share
    rw [h256] at hAS hPR hfr hhi hSb
    have hdS := fresh_disj hAS.1.2.2.1
    have hTa : env.stackLimit.toNat ≤ (regs .x14).toNat := by omega
    have hpost : ∀ X : MachineState, FrameW (fun a => ((regs .x14).toNat ≤ a.toNat ∧ a.toNat < (regs .x14).toNat + 24) ∨
        ((m1.getMem (regs .x2 + 18446744073709551488#64)).toNat ≤ a.toNat ∧
          a.toNat < (m1.getMem (regs .x2 + 18446744073709551488#64)).toNat + 256)) (m1.setMem L.d_ALLOCATOR.addr
          (m1.getMem L.d_ALLOCATOR.addr + m1.getMem (regs .x2 + 18446744073709551504#64))) X →
        X.code = m.code → env.Static X →
        Kept env Tr live own (regs .x1) (regs .x2) regs m X ∧
          HeapS env live own τ (m1.getMem (regs .x2 + 18446744073709551488#64)) X := by
      intro X hX hcX hsX
      have hall : FrameW (fun a => (((regs .x2).toNat - 128 ≤ a.toNat ∧ a.toNat < (regs .x2).toNat - 104) ∨
          a.toNat = env.alloc.heap + 16 ∨ ∃ g ∈ hl.list.holes, g.Mem a.toNat) ∨ a = L.d_ALLOCATOR.addr ∨
          (((regs .x14).toNat ≤ a.toNat ∧ a.toNat < (regs .x14).toNat + 24) ∨
            ((m1.getMem (regs .x2 + 18446744073709551488#64)).toNat ≤ a.toNat ∧
              a.toNat < (m1.getMem (regs .x2 + 18446744073709551488#64)).toNat + 256))) M X :=
        FrameW.trans (FrameW.setMem (hAW.mono fun a h => .inl h) (.inr (.inl rfl))) hX fun a h => .inr (.inr h)
      have hgh : ∀ a : Word, (∃ g ∈ hl.list.holes, g.Mem a.toNat) →
          env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top ∧ ∀ b ∈ live, ¬ b.Mem a.toNat := by
        rintro a ⟨g, hg, hgm⟩
        have hk := hA.1.2.2.1.hole g hg
        rw [hA.1.1, hA.1.2.1] at hk
        simp only [Hole.Mem, Hole.stop] at hgm hk
        exact ⟨by omega, by omega, fun b hb => (Canon.hole_live hA.1.2.2.1 hg hb).not_mem (by
          simp only [Hole.Mem, Hole.stop]; omega)⟩
      have hst2 := env.stat_le_stack
      have hok2 := env.alloc_ok.2.2.1
      refine ⟨⟨saved_frame hS hall fun c hc hw => ?_, hF.trans hall fun a ha => ?_, hsX, hcX,
        tr_keep hTL hT hall fun a ha => ?_⟩, ⟨⟨{ hl.list with holes := hs' }, hl.used + 256⟩, ?_, ho, hhi, hPR, hfr,
          hSb.2.2.2.1, hSb.2.2.2.2, ?_⟩⟩
      · have := slot_toNat (top := regs .x2) (by omega) hc
        rcases hw with (h | h | h) | h | h | h
        · omega
        · omega
        · have := hgh _ h; omega
        · rw [h, hD] at this; omega
        · omega
        · omega
      · rcases ha with (h | h | h) | h | h | h
        · exact HeapW.stack (by omega) (by omega)
        · exact HeapW.static (by omega) (by omega)
        · have := hgh _ h; exact HeapW.free this.1 this.2.1 this.2.2
        · subst h; exact HeapW.static (by omega) (by omega)
        · exact HeapW.out (.inr ⟨h.1, by simp only [trSize]; omega⟩)
        · exact HeapW.free (by omega) (by omega) fun b hb hm => (hdS b hb).not_mem
            (by simp only [Hole.Mem, Hole.stop]; omega) hm
      · have hab := above_input (env := env) (a := a)
        rcases ha with (h | h | h) | h | h | h
        · exact ⟨.inl (by omega), hab (.inl (by omega))⟩
        · exact ⟨.inl (by omega), hab (.inr (.inr (by omega)))⟩
        · have := hgh _ h; exact ⟨.inl (by omega), hab (.inr (.inl ⟨this.1, this.2.1⟩))⟩
        · subst h; exact ⟨.inl (by omega), hab (.inr (.inr (by omega)))⟩
        · exact ⟨.inl (by omega), hab (.inl (by omega))⟩
        · exact ⟨.inl (by omega), hab (.inr (.inl (by omega)))⟩
      · refine allocAt_keep' hAS hX fun a ha => ⟨by rcases ha with h | h <;> omega, fun g hg hgm => ?_⟩
        rcases ha with h | h
        · have hk := hAS.1.2.2.1.hole g hg
          rw [hAS.1.1, hAS.1.2.1] at hk
          simp only [Hole.Mem, Hole.stop] at hgm hk
          omega
        · exact (Canon.hole_live hAS.1.2.2.1 hg (List.mem_cons_self ..)).not_mem hgm
            (by simp only [Hole.Mem, Hole.stop]; omega)
      · omega
    rv_symT hp stop [124, 154] with [hL, hlim]
    all_goals try first
      | exact hW.alloc (by omega) (by omega) (by omega)
      | omega
      | exact hW.heap (by omega) (by omega)
      | exact hW.heap (by rw [hP8 8 (by omega)]; omega) (by rw [hP8 8 (by omega)]; omega)
      | (rw [hP8 8 (by omega)]; omega)
      | exact noCodeAt_of_windowsH hW hc1 (hW.alloc (by omega) (by omega) (by omega)) (by decide)
      | (refine noCodeAt_of_windowsH hW (by simp only [MachineState.code_setMem]; exact hc1) ?_ (by decide)
         first
           | exact hW.heap (by omega) (by omega)
           | exact hW.heap (by rw [hP8 8 (by omega)]; omega) (by rw [hP8 8 (by omega)]; omega)
           | rv_closeT)
    · refine h62 _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hpost _ ?_ ?_ ?_⟩
      · rv_frameW
        exact .inl ⟨le_refl _, by omega⟩
      · simp only [MachineState.code_setMem]; exact hc1
      · have := env.layout
        have := env.alloc_ok.2.2.2.2
        rv_staticH
        all_goals first
          | exact .inr (by omega)
          | (rw [hD]; omega)
    · refine h77 _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hpost _ ?_ ?_ ?_⟩
      · rv_frameW
        all_goals first
          | exact .inl ⟨le_refl _, by omega⟩
          | exact .inr ⟨le_refl _, by omega⟩
          | exact .inr ⟨by rw [hP8 8 (by omega)]; omega, by rw [hP8 8 (by omega)]; omega⟩
      · simp only [MachineState.code_setMem]; exact hc1
      · have := env.layout
        have := env.alloc_ok.2.2.2.2
        rv_staticH
        all_goals first
          | exact .inr (by omega)
          | exact .inl (by have := env.layout; omega)
          | exact .inl (by rw [hP8 8 (by omega)]; have := env.layout; omega)
          | (rw [hD]; omega)

end Rv64mc.ProofF.RingSwitch

/-- info: 'Rv64mc.ProofF.RingSwitch.alloc0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.RingSwitch.alloc0
