/-
  Rv64mcFaithful.ProofF.BytecodeNew.Copy

  **A pass's copy** in `Bytecode::new`'s sort loop (labels 440 to 459): `counting_sort`'s `sorted = items.to_vec()`,
  the new copy `N` of `16 m` bytes allocated by the inlined `GlobalAlloc::alloc` (`allocate_first_fit`, `halt` on
  `Err`, `used` raised) and filled by `memcpy` from the old copy `P`, to the placement loop's head (label 460). The
  heap's post is exact (`CpOut`): the model's `allocate (16 m) 8` on the allocator after `starts` (the second step of
  `Heap.countingSortT`), `N :: starts :: x :: E` in use. The run stops only where that allocation is `none`.

  The part starts from the prefix sums' exit (`PreOut`), whose frame covers only `starts`, and the heap at the count
  loop's entry (`CpHeap`); the allocator and the pairs at the part's entry follow by `allocAt_keep'` and
  `arrayAt_keep`.

  ## Main definitions

  * `RegsP`, `CpHeap`, `CpOut`

  ## Main results

  * `alloc_facts_gen`, `arrayAt_copy`, `copy_ok`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Head

namespace Rv64mc.ProofF.BytecodeNew

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.Proof.Bytecode.StartsB Rv64mc.Proof.Bytecode.CountingSortW
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Proof.Bytecode.CountingSortPairsW (PairAt)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffPre AffPost AffW HolesOk)
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- The registers at the count loop's head that the pass's later parts read: `RegsP`. -/
def RegsP (env : EnvH) (sp : Word) (ps : List (Word × BitVec 16)) (j c : Nat) (R0 : Reg → Word) : Prop :=
  R0 .x2 = sp ∧ R0 .x9 = BitVec.ofNat 64 env.alloc.heap ∧ R0 .x8 = BitVec.ofNat 64 env.alloc.heap + 8#64 ∧
    R0 .x18 = BitVec.ofNat 64 ps.length <<< 4 ∧ R0 .x19 = 2056#64 ∧ R0 .x21 = BitVec.ofNat 64 ps.length ∧
    R0 .x26 = BitVec.ofNat 64 j ∧ R0 .x27 = BitVec.ofNat 64 c

/-- The heap at the count loop's entry `Me`, after `starts`. -/
def CpHeap (env : EnvH) (sp : Word) (M0 : MachineState) (E : List Hole) (ps : List (Word × BitVec 16)) (c : Nat)
    (P S : Word) (h1 : LHeap) (Me : MachineState) : Prop :=
  AllocAt env.alloc Me h1 (⟨S.toNat, 2056⟩ :: ⟨P.toNat, alignSize (16 * c)⟩ :: E) ∧ ArrayAt 16 PairAt Me P ps ∧
    0 < ps.length ∧ ps.length ≤ c ∧ 16 * c < 2 ^ 32 ∧ h1.used < 2 ^ 63 ∧ FrameW (Wr env sp E) M0 Me ∧
    env.Static Me ∧ Me.code = M0.code

/-- After the copy (label 460): the model's allocation of the new copy `N` (`16 m` bytes), `used` raised, `N` in use. -/
def CpOut (env : EnvH) (sp : Word) (M0 : MachineState) (E : List Hole) (ps : List (Word × BitVec 16)) (c : Nat)
    (P S N : Word) (h1 : LHeap) (M : MachineState) : Prop :=
  ∃ l₂, h1.list.allocate (16 * ps.length) 8 = some (N.toNat, 16 * ps.length, l₂) ∧
    AllocAt env.alloc M ⟨l₂, h1.used + 16 * ps.length⟩
      (⟨N.toNat, 16 * ps.length⟩ :: ⟨S.toNat, 2056⟩ :: ⟨P.toNat, alignSize (16 * c)⟩ :: E) ∧
    ArrayAt 16 PairAt M P ps ∧ FrameW (Wr env sp E) M0 M ∧ env.Static M ∧ M.code = M0.code

/-- **An allocation of `s` bytes on the model**, `s` already aligned. -/
theorem alloc_facts_gen {l : HoleList} {live : List Hole} {q s : Nat} {hs' : List Hole} (hc : Canon l live)
    (hs : alignSize s = s) (hff : firstFit l.holes s 8 = some (q, hs')) :
    l.allocate s 8 = some (q, s, { l with holes := hs' }) ∧
      Canon { l with holes := hs' } (⟨q, s⟩ :: live) ∧ l.bottom ≤ q ∧ q + s ≤ l.top ∧ q % 8 = 0 := by
  have ha : l.allocate s 8 = some (q, s, { l with holes := hs' }) := by
    unfold HoleList.allocate; rw [hs, hff]; rfl
  have hc' := allocate_canon _ _ _ _ _ _ _ hc ⟨3, rfl⟩ ha
  obtain ⟨-, h8, -, hb, ht⟩ := hc'.block ⟨q, s⟩ (by simp)
  exact ⟨ha, hc', hb, ht, Nat.mod_eq_zero_of_dvd h8⟩

/-- **The pairs copied byte by byte** are the pairs at the destination. -/
theorem arrayAt_copy {m m' : MachineState} {P N : Word} {ps : List (Word × BitVec 16)} (hP8 : P.toNat % 8 = 0)
    (hN8 : N.toNat % 8 = 0) (hPn : P.toNat + 16 * ps.length < 2 ^ 64) (hNn : N.toNat + 16 * ps.length < 2 ^ 64)
    (hA : ArrayAt 16 PairAt m P ps)
    (hcp : ∀ k, k < 16 * ps.length → m'.getByte (N + BitVec.ofNat 64 k) = m.getByte (P + BitVec.ofNat 64 k)) :
    ArrayAt 16 PairAt m' N ps := by
  have dw : ∀ o, o + 8 ≤ 16 * ps.length → o % 8 = 0 →
      m'.getMem (N + BitVec.ofNat 64 o) = m.getMem (P + BitVec.ofNat 64 o) := fun o ho h8 =>
    Rv64mc.Proof.Bytecode.CountingSortPairsB.dword_of_bytes (by rw [toNat_add_ofNat (by omega)]; omega)
      (by rw [toNat_add_ofNat (by omega)]; omega) fun b hb => by
        rw [BitVec.add_assoc, BitVec.add_assoc, add_ofNat]; exact hcp _ (by omega)
  intro k hk
  obtain ⟨h1, h2⟩ := hA k hk
  refine ⟨by rw [dw _ (by omega) (by omega)]; exact h1, ?_⟩
  rw [← h2, BitVec.add_assoc, BitVec.add_assoc, add_ofNat]
  exact Rv64mc.Proof.Bytecode.CountingSortPairsB.half_of_dword (by rw [toNat_add_ofNat (by omega)]; omega)
    (by rw [toNat_add_ofNat (by omega)]; omega) (dw _ (by omega) (by omega))

-- measured 235k (`#count_heartbeats`, `Elab.async false`): one executor run, the copy loop and two allocator calls
set_option maxHeartbeats 360000 in
set_option rv_sym.heap true in
/-- **A pass's copy** (labels 440 to 459), from the prefix sums' exit to the placement loop's head. -/
theorem copy_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD : Nat} {sp : Word}
    (F : Fx env p i L needS needC needD sp) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {M0 Me : MachineState} (hw : WindowsH env sp M0)
    {E : List Hole} {ps : List (Word × BitVec 16)} {j c : Nat} {h1 : LHeap} {P S : Word} {R0 : Reg → Word}
    (hR0 : RegsP env sp ps j c R0) (hH : CpHeap env sp M0 E ps c P S h1 Me)
    (hstop : ∀ fr st r' m', r' .x10 = 2 → h1.list.allocate (16 * ps.length) 8 = none →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hx : ∀ N R M, CpOut env sp M0 E ps c P S N h1 M → PlcInv env P S N ps j R0 M (ps.length - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 920, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PreOut env P S ps j R0 Me R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 880, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hp := F.hp
  have hL := F.hL
  obtain ⟨r2, r9, r8, r18, r19, r21, r26, r27⟩ := hR0
  unfold PreOut Keep at hI
  rw [r2, r9, r8, r18, r19, r21, r26, r27] at hI
  obtain ⟨⟨h2, h8, h9, h18, h19, h21, h23, h26, h27⟩, h22, h24, h25, h20, hst, hFS, hSt, hcode⟩ := id hI
  have hlay := env.layout
  have hge := hw.heap_ge
  have hle := hw.heapEnd_le
  have hstk := F.stk
  have hal := F.al
  have htop := F.top
  have I := img_of F.hae
  have hsl := hw.stackLimit_ge
  have hss := env.stat_le_stack
  have hok := env.alloc_ok
  have hheap := I.heap
  have hstat := I.stat
  have hok' : env.alloc.heap + env.alloc.statSize ≤ env.staticLo.toNat ∨ env.staticHi.toNat ≤ env.alloc.heap :=
    hok.2.2.2.2
  obtain ⟨hAe, hArre, hm, hmc, hc32, hu63, hF0, hSte, hcodee⟩ := hH
  have hcan0 := hAe.1.2.2.1
  have hbS := hcan0.block _ (List.mem_cons_self ..)
  have hbx := hcan0.block _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [Hole.stop] at hbS hbx
  have hxa : 16 * c ≤ alignSize (16 * c) := by
    unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))
  have hS2 := hAe.1.1
  have hT2 := hAe.1.2.1
  -- the allocator and the pairs at `M`: the loops wrote `starts` only
  have hSap := fun z (hz : (⟨S.toNat, 2056⟩ : Hole).Mem z) => canon_apart hcan0 hz
  have hA : AllocAt env.alloc M h1 (⟨S.toNat, 2056⟩ :: ⟨P.toNat, alignSize (16 * c)⟩ :: E) :=
    allocAt_keep' hAe hFS fun a ha => ⟨fun h1' => by unfold blkW at ha; omega,
      fun g hg hgm => (hSap a.toNat ⟨ha.1, by simp only [Hole.stop]; exact ha.2⟩).1 g hg hgm⟩
  have hkS : ∀ z : Word, P.toNat ≤ z.toNat → z.toNat < P.toNat + 16 * ps.length → M.getMem z = Me.getMem z :=
    fun z h1' h2' => hFS z fun hz => (hSap z.toNat ⟨hz.1, by simp only [Hole.stop]; exact hz.2⟩).2 _
      (List.mem_cons_self ..) ⟨h1', by simp only [Hole.stop]; omega⟩
  have hArr : ArrayAt 16 PairAt M P ps := arrayAt_keep (by omega) (by omega) hArre hkS
  have hA' := hA
  obtain ⟨⟨hbot, htp, hcan, hused⟩, hfs, hpo, hbo, hto, huo, hHA0⟩ := hA'
  have e8 : (BitVec.ofNat 64 env.alloc.heap + 8#64).toNat = env.alloc.heap + 8 := by rw [I.heap]; rfl
  have eH : (BitVec.ofNat 64 env.alloc.heap).toNat = env.alloc.heap := by rw [I.heap]; rfl
  have hHA : HolesAt (memNat M) 0 8 ((BitVec.ofNat 64 env.alloc.heap + 8#64).toNat + 8) h1.list.holes := by
    rw [e8, show env.alloc.heap + 8 + 8 = env.alloc.heap + env.alloc.firstNextOff by rw [I.fn]]
    rw [I.so, I.no] at hHA0; exact hHA0
  have hHO := holesOk_of_canon hcan
  rw [hbot, htp] at hHO
  have e176 : (sp + 176#64).toNat = sp.toNat + 176 := toNat_add_ofNat (by omega)
  have e184 : (sp + 184#64).toNat = sp.toNat + 184 := toNat_add_ofNat (by omega)
  have e192 : (sp + 192#64).toNat = sp.toNat + 192 := toNat_add_ofNat (by omega)
  have hm0 : BitVec.ofNat 64 ps.length ≠ 0#64 := fun e => by
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show ps.length < 2 ^ 64 by omega)] at this
    have : ps.length = 0 := this
    omega
  have hsz : (BitVec.ofNat 64 ps.length <<< 4).toNat = 16 * ps.length := shl4_toNat (by omega)
  have halS : alignSize (16 * ps.length) = 16 * ps.length :=
    alignSize_eq ⟨2 * ps.length, by omega⟩ (by simp only [minSize]; omega)
  have hal2 : alignSize (BitVec.ofNat 64 ps.length <<< 4).toNat = 16 * ps.length := by rw [hsz, halS]
  have h8n : (8#64).toNat = 8 := rfl
  have ha := F.haff h1.list.holes
  have hs := F.hcpy
  have hhalt := F.hhalt
  rv_introT hI
  rv_symT hp stop [920, 954] with [hL] using [ha, hs, hhalt]
  all_goals try first
    | exact hHO.1
    | exact hHO.2
    | exact ⟨1, rfl⟩
    | exact hw.after (by simp only [MachineState.code_setMem, *])
    | exact hw.alloc (by omega) (by omega) (by omega)
    | exact (hw.after (by simp only [*])).noCodeAt
        (hw.alloc (by omega) (by omega) (by omega)) (by omega)
    | exact EnvH.static_setMem (by assumption) (by omega)
    | (exfalso; exact hm0 (by assumption))
    | omega
  all_goals
    rcases hff : firstFit h1.list.holes (16 * ps.length) 8 with _ | ⟨q, hs'⟩ <;>
      simp only [hal2, h8n, hff] at hret1_16
  · intro fr st r' m' h2' hacc
    exact hstop fr st r' m' h2' (by unfold HoleList.allocate; rw [halS, hff]; rfl) hacc
  · exfalso
    have h1' := hret1_16.2.1
    rw [memNat_word (a := sp + 184#64) (by omega), (by assumption : m1.getMem (sp + 184#64) = 0#64)] at h1'
    exact absurd h1' (by decide)
  all_goals try (
    exfalso
    refine (by assumption : ¬ m1.getMem (sp + 184#64) = 0#64) (BitVec.eq_of_toNat_eq ?_)
    have h1' := hret1_16.1
    rw [memNat_word (m := m1) (show (sp + 184#64).toNat = (sp + 176#64).toNat + 8 by omega)] at h1'
    exact h1')
  all_goals (
    have hq := hret1_16.1
    rw [memNat_word (a := sp + 176#64) rfl] at hq
    obtain ⟨-, hcq, hqb, hqt, hq8⟩ := alloc_facts_gen hcan halS hff
    have hapN := fun z (hz : (⟨q, 16 * ps.length⟩ : Hole).Mem z) => canon_apart hcq hz
    try first
      | (rw [hq]; omega)
      | (rw [hq, hsz]; omega)
      | (rw [hsz]; omega))
  · have hq := hret1_16.1
    rw [memNat_word (a := sp + 176#64) rfl] at hq
    obtain ⟨-, hcq, hqb, hqt, hq8⟩ := alloc_facts_gen hcan halS hff
    rw [hq, hsz]
    by_contra hn
    have hz1 : (⟨q, 16 * ps.length⟩ : Hole).Mem (max q P.toNat) := by simp only [Hole.Mem, Hole.stop]; omega
    have hz2 : (⟨P.toNat, alignSize (16 * c)⟩ : Hole).Mem (max q P.toNat) := by
      simp only [Hole.Mem, Hole.stop]; omega
    exact (canon_apart hcq hz1).2 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hz2
  -- the continuation: the copy allocated, `used` raised, the pairs copied
  have hkA : ∀ a : Word, ¬ ((sp.toNat + 176 ≤ a.toNat ∧ a.toNat < sp.toNat + 200) ∨
      a.toNat = env.alloc.heap + 16 ∨ ∃ g ∈ h1.list.holes, g.Mem a.toNat) → m1.getMem a = M.getMem a :=
    fun a ha => hret1_14 a (fun hw => ha (affW_sub rfl rfl e176 (by omega) (by omega) hw))
  have hkeep : ∀ o ∈ [env.alloc.firstSizeOff, env.alloc.bottomOff, env.alloc.topOff, env.alloc.pendingOff],
      memNat m1 (env.alloc.heap + o) = memNat M (env.alloc.heap + o) := by
    intro o ho
    rw [I.fs, I.bo, I.tpo, I.po] at ho
    have ho' : o = 8 ∨ o = 24 ∨ o = 32 ∨ o = 40 := by simpa using ho
    unfold memNat
    rw [hkA _ ?_]
    rintro (⟨h1', -⟩ | h1' | ⟨g, hg, hgm⟩)
    · rw [BitVec.toNat_ofNat] at h1'; omega
    · rw [BitVec.toNat_ofNat] at h1'; omega
    · have := hcan.hole g hg
      simp only [Hole.Mem, Hole.stop] at hgm this
      rw [BitVec.toNat_ofNat] at hgm; omega
  have hH1' : HolesAt (memNat m1) env.alloc.sizeOff env.alloc.nextOff (env.alloc.heap + env.alloc.firstNextOff)
      hs' := by
    have := hret1_16.2.2.2
    rw [I.so, I.no, I.fn]; rw [e8] at this; exact this
  have hq16 := hret1_16.2.2.1
  rw [memNat_word (a := sp + 192#64) (by omega)] at hq16
  have hu0 : (m1.getMem (BitVec.ofNat 64 env.alloc.heap)).toNat = h1.used := by
    rw [hkA _ ?_, ← memNat_word eH, ← huo, I.uo]
    · rfl
    rintro (⟨h1', -⟩ | h1' | ⟨g, hg, hgm⟩)
    · rw [eH] at h1'; omega
    · rw [eH] at h1'; omega
    · have := hcan.hole g hg
      simp only [Hole.Mem, Hole.stop] at hgm this
      rw [eH] at hgm; omega
  have hv : (m1.getMem (BitVec.ofNat 64 env.alloc.heap) + m1.getMem (sp + 192#64)).toNat =
      h1.used + alignSize (16 * ps.length) := by
    rw [BitVec.toNat_add, hu0, hq16, halS]; omega
  obtain ⟨hA2, -, -, -⟩ := alloc_step (own := []) (τ := h1.list.hi) hA le_rfl ⟨1, rfl⟩
    (by rw [halS]; exact hff) hH1' hkeep I.uo eH hv
  rw [halS] at hA2
  obtain ⟨hal1, -, -, -, -⟩ := alloc_facts_gen hcan halS hff
  -- the blocks in use at `M` other than the new copy are kept
  have hkB : ∀ b ∈ (⟨S.toNat, 2056⟩ :: ⟨P.toNat, alignSize (16 * c)⟩ :: E : List Hole), ∀ z : Word,
      b.Mem z.toNat → m3.getMem z = M.getMem z := by
    intro b hb z hz
    have hbb := hcan.block b hb
    simp only [Hole.Mem, Hole.stop] at hz hbb
    rw [hret3_14 z ?_, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eH]; omega)), hkA z ?_]
    · rintro (⟨h1', -⟩ | h1' | ⟨g, hg, hgm⟩)
      · omega
      · omega
      · exact (hcan.hole_live hg hb).symm.not_mem (by simp only [Hole.Mem, Hole.stop]; omega) hgm
    · rintro (⟨h1', -⟩ | ⟨h1', h2'⟩)
      · omega
      · rw [hq] at h1'; rw [hq, hsz] at h2'
        exact (hapN z.toNat ⟨h1', by simp only [Hole.stop]; exact h2'⟩).2 b hb
          (by simp only [Hole.Mem, Hole.stop]; omega)
  have hArr2 : ArrayAt 16 PairAt (m1.setMem (BitVec.ofNat 64 env.alloc.heap)
      (m1.getMem (BitVec.ofNat 64 env.alloc.heap) + m1.getMem (sp + 192#64))) P ps :=
    arrayAt_keep (by omega) (by omega) hArr fun z h1' h2' => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [eH]; omega)), hkA z ?_]
      rintro (⟨h3, -⟩ | h3 | ⟨g, hg, hgm⟩)
      · omega
      · omega
      · exact (hcan.hole_live hg (List.mem_cons_of_mem _ (List.mem_cons_self ..))).symm.not_mem
          (by simp only [Hole.Mem, Hole.stop]; omega) hgm
  refine hx (m1.getMem (sp + 176#64)) _ _ ⟨{ h1.list with holes := hs' }, by rw [hq]; exact hal1, ?_, ?_, ?_,
      hret3_15, ?_⟩
    ⟨r2.symm, r8.symm, r9.symm, r18.symm, r19.symm, r21.symm, by rw [r26]; rfl, r27.symm, rfl, rfl, rfl, rfl, h20, 0,
      by omega, by simp only [Tactic.rf]; omega, ?_, ?_, FrameW.refl _ _, hret3_15, rfl⟩
  · rw [hq]
    refine allocAt_keep' hA2 hret3_14 fun a ha => ⟨fun h1' => ?_, fun g hg hgm => ?_⟩
    · rcases ha with ⟨h3, -⟩ | ⟨h3, h4⟩
      · omega
      · rw [hq] at h3; rw [hq, hsz] at h4; omega
    · rcases ha with ⟨h3, -⟩ | ⟨h3, h4⟩
      · have := hcq.hole g hg
        simp only [Hole.Mem, Hole.stop] at hgm this; omega
      · rw [hq] at h3; rw [hq, hsz] at h4
        exact (hapN a.toNat ⟨h3, by simp only [Hole.stop]; exact h4⟩).1 g hg hgm
  · obtain ⟨-, hbP, -, -, -⟩ := hbx
    refine arrayAt_keep (Nat.mod_eq_zero_of_dvd hbP) (by omega) hArr fun z h3 h4 => ?_
    exact hkB _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) z ⟨h3, by simp only [Hole.stop]; omega⟩
  · refine FrameW.trans (FrameW.setMem (FrameW.trans (FrameW.trans hF0 hFS fun a hw => ?_) hret1_14
      fun a hw => ?_) (Or.inr (Or.inr (Or.inl ⟨by rw [eH], by rw [eH]; omega⟩)))) hret3_14 fun a hw => ?_
    · refine Or.inr (Or.inr (Or.inr ⟨by unfold blkW at hw; omega, by unfold blkW at hw; omega,
        fun b hb hbm => ?_⟩))
      exact (hSap a.toNat ⟨hw.1, by simp only [Hole.stop]; exact hw.2⟩).2 b (List.mem_cons_of_mem _ hb) hbm
    · rcases affW_sub rfl rfl e176 (by omega) (by omega) hw with ⟨h3, h4⟩ | h3 | ⟨g, hg, hgm⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · have := hcan.hole g hg
        simp only [Hole.Mem, Hole.stop] at hgm this
        refine Or.inr (Or.inr (Or.inr ⟨by omega, by omega, fun b hb hbm => ?_⟩))
        exact (hcan.hole_live hg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))).not_mem
          ⟨hgm.1, by simp only [Hole.stop]; omega⟩ hbm
    · rcases hw with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inl ⟨h3, h4⟩
      · rw [hq] at h3; rw [hq, hsz] at h4
        refine Or.inr (Or.inr (Or.inr ⟨by omega, by omega, fun b hb hbm => ?_⟩))
        exact (hapN a.toNat ⟨h3, by simp only [Hole.stop]; exact h4⟩).2 b
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)) hbm
  · simp only [hret3_17, MachineState.code_setMem, hret1_17, hcode, hcodee]
  · exact hst.keep fun b hb => hkB _ (List.mem_cons_self ..) _ (by
      simp only [Hole.Mem, Hole.stop]; rw [toNat_add_ofNat (by omega)]; omega)
  · have hPt : P.toNat + 16 * ps.length ≤ env.alloc.top := by
      obtain ⟨-, -, -, -, h5⟩ := hbx; omega
    have hP8 : P.toNat % 8 = 0 := by obtain ⟨-, h5, -⟩ := hbx; omega
    obtain ⟨-, -, -, hqt', hq8'⟩ := alloc_facts_gen hcan halS hff
    have hNt : q + 16 * ps.length ≤ env.alloc.top := by rw [← hT2]; exact hqt'
    refine arrayAt_copy (ps := ps) hP8 (by rw [hq]; exact hq8') (by omega) (by rw [hq]; omega) hArr2 fun k hk => ?_
    exact hret3_16 k (by rw [hsz]; exact hk)

end Rv64mc.ProofF.BytecodeNew

/-- info: 'Rv64mc.ProofF.BytecodeNew.copy_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.copy_ok
