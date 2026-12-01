/-
  Rv64mcFaithful.ProofF.BytecodeNew.Group.Idle

  **`group_by_word`'s sort loop on no pair** in `Bytecode::new` (labels 394 to 502, a block with no nonzero word):
  each of the eight `counting_sort` passes allocates `starts` (the inlined `GlobalAlloc::alloc`, `halt` on `Err`),
  zeroes it (`memset`), skips the count and placement loops, runs the prefix sums over the zeros, and frees `starts`;
  then the empty `members` header is written and the run reaches label 594 (`ZeroOut`).

  * `ihead_ok` (labels 398 to 434): `starts` allocated and zeroed, to the prefix sums' head (`pre_loop` on no pair).
  * `itail_ok` (labels 440 to 497, 394 to 397): `starts` freed, to the next pass (`HdZ`) or the loop's exit (`ExZ`).
  * `idle_ok`: the eight passes, by induction, from `HdZ 0` to `ExZ`; the heap is the model's `idleLoop`, and the run
    stops (`a0 = 2`) only where `idleLoop 2056 8 8` is `none`.
  * `zout_ok` (labels 498 to 502): from `ExZ` to `ZeroOut`, the model's trace `opsC 0 ++ opsS 0 ++ opsF`.

  ## Main definitions

  * `IMid`

  ## Main results

  * `idleLoop_succ`, `idleLoop_none`, `ihead_ok`, `itail_ok`, `idle_ok`, `zout_ok`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Group.Defs

namespace Rv64mc.ProofF.BytecodeNew.Grp

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.Heap.BlockMembers
open Rv64mc.Proof.Bytecode.StartsB Rv64mc.Proof.Bytecode.CountingSortW
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffPre AffPost AffW HolesOk)
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-! ## The model -/

/-- **One idle pass more**: `starts` allocated and freed after `j` passes. -/
theorem idleLoop_succ {j : Nat} {l₀ l l₁ l₂ : HoleList} {pk q t : Nat} (h : idleLoop 2056 8 j l₀ = some (l, pk))
    (ha : l.allocate 2056 8 = some (q, t, l₁)) (hd : l₁.deallocate q t = some l₂) :
    ∃ pk', idleLoop 2056 8 (j + 1) l₀ = some (l₂, pk') := by
  have e := idleLoop_add 2056 8 j 1 l₀
  have h1 : idleLoop 2056 8 1 l = some (l₂, max l₁.hi l₂.hi) := by
    simp [idleLoop, ha, hd]
  rw [h, Option.bind_some, h1, Option.map_some] at e
  rcases h' : idleLoop 2056 8 (j + 1) l₀ with _ | ⟨l', m⟩
  · rw [h'] at e; cases e
  · rw [h'] at e; simp only [Option.map_some, Option.some.injEq] at e; exact ⟨m, by rw [e]⟩

/-- **A failed allocation fails the idle loop** from that pass on. -/
theorem idleLoop_none {j : Nat} {l₀ l : HoleList} {pk : Nat} (hj : j < 8) (h : idleLoop 2056 8 j l₀ = some (l, pk))
    (ha : l.allocate 2056 8 = none) : idleLoop 2056 8 8 l₀ = none := by
  have e1 := idleLoop_add 2056 8 j 1 l₀
  have h1 : idleLoop 2056 8 1 l = none := by simp [idleLoop, ha]
  rw [h, Option.bind_some, h1, Option.map_none] at e1
  have e2 := idleLoop_add 2056 8 (j + 1) (8 - (j + 1)) l₀
  rw [show j + 1 + (8 - (j + 1)) = 8 by omega] at e2
  rcases h1 : idleLoop 2056 8 (j + 1) l₀ with _ | r
  · rw [h1, Option.bind_none] at e2
    rcases h8 : idleLoop 2056 8 8 l₀ with _ | r8
    · rfl
    · rw [h8] at e2; cases e2
  · rw [h1] at e1; cases e1

/-! ## A pass's head -/

/-- **The idle pass's state at the prefix sums' head** (label 435) besides `pre_loop`'s: the pass's entry registers
`R0`, the idle loop's `j` passes, `starts` at `S` allocated from their list (`l₁` after), in use besides `E`, the slots
and the words at `Me`, the frame since the block's entry. -/
def IMid (env : EnvH) (sp res base bp : Word) (ws : List Word) (ib : Nat) (E : List Hole) (h₀ : LHeap)
    (M0 : MachineState) (j : Nat) (S : Word) (l₁ : HoleList) (R0 : Reg → Word) (Me : MachineState) : Prop :=
  (blk ws ib).countP (· != 0) = 0 ∧ j < 8 ∧ R0 .x2 = sp ∧ R0 .x9 = BitVec.ofNat 64 env.alloc.heap ∧
    R0 .x8 = BitVec.ofNat 64 env.alloc.heap + 8#64 ∧ R0 .x18 = 0#64 ∧ R0 .x19 = 2056#64 ∧ R0 .x21 = 0#64 ∧
    R0 .x26 = BitVec.ofNat 64 j ∧ R0 .x27 = 0#64 ∧
    ∃ l pk u, idleLoop 2056 8 j h₀.list = some (l, pk) ∧ l.allocate 2056 8 = some (S.toNat, 2056, l₁) ∧
      AllocAt env.alloc Me ⟨l₁, u⟩ (⟨S.toNat, 2056⟩ :: E) ∧ Slots sp res base bp ws ib Me ∧
      InputAt env sp E Me base ws ∧ FrameW (WrN env sp E) M0 Me ∧ env.Static Me ∧ Me.code = M0.code

set_option rv_sym.heap true in
/-- **An idle pass's head** (labels 398 to 434): `starts` allocated (`halt` only where the model's allocation fails)
and zeroed, the count loop skipped, to the prefix sums' head. -/
theorem ihead_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD : Nat} {sp : Word}
    (F : Fx env p i L needS needC needD sp) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {M0 : MachineState} (hw : WindowsH env sp M0)
    {res base bp : Word} {ws : List Word} {ib : Nat} {E : List Hole} {h₀ : LHeap} {j : Nat}
    (hstop : ∀ fr st r' m', r' .x10 = 2 → idleLoop 2056 8 8 h₀.list = none →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hx : ∀ S l₁ R0 R M, IMid env sp res base bp ws ib E h₀ M0 j S l₁ R0 M →
      PreInv env 8#64 S [] j R0 M 255 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 870, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, HdZ env sp res base bp ws ib E h₀ M0 j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 796, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hp := F.hp
  have hL := F.hL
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
  obtain ⟨hz0, hj, h2, h9, h8, h18, h19, h21, h22, h26, h27, hSl, hFr, hIn, l, pk, u, hid, hA, hF, hSt, hcode⟩ :=
    id hI
  have hSl' : Slots sp res base bp ws ib M := ⟨hFr, hSl⟩
  have hu63 := GhostOk.used_lt hA.1 hle
  have hA' := hA
  obtain ⟨⟨hbot, htp, hcan, hused⟩, hfs, hpo, hbo, hto, huo, hHA0⟩ := hA'
  dsimp only at hbot htp hcan hused huo hu63 hHA0
  have e8 : (BitVec.ofNat 64 env.alloc.heap + 8#64).toNat = env.alloc.heap + 8 := by rw [I.heap]; rfl
  have eH : (BitVec.ofNat 64 env.alloc.heap).toNat = env.alloc.heap := by rw [I.heap]; rfl
  have hHO := holesOk_of_canon hcan
  rw [hbot, htp] at hHO
  have hbot' : l.bottom = env.alloc.bottom := hbot
  have hHA : HolesAt (memNat M) 0 8 ((BitVec.ofNat 64 env.alloc.heap + 8#64).toNat + 8) l.holes := by
    rw [e8, show env.alloc.heap + 8 + 8 = env.alloc.heap + env.alloc.firstNextOff by rw [I.fn]]
    rw [I.so, I.no] at hHA0; exact hHA0
  have e176 : (sp + 176#64).toNat = sp.toNat + 176 := toNat_add_ofNat (by omega)
  have e184 : (sp + 184#64).toNat = sp.toNat + 184 := toNat_add_ofNat (by omega)
  have e192 : (sp + 192#64).toNat = sp.toNat + 192 := toNat_add_ofNat (by omega)
  have ha := F.haff l.holes
  have hs := F.hset
  have hhalt := F.hhalt
  have hheap := I.heap
  have hstat := I.stat
  have hok' : env.alloc.heap + env.alloc.statSize ≤ env.staticLo.toNat ∨ env.staticHi.toNat ≤ env.alloc.heap :=
    hok.2.2.2.2
  have hal2 : alignSize (2056#64).toNat = 2056 := by decide
  have t2056 : (2056#64).toNat = 2056 := rfl
  have h8n : (8#64).toNat = 8 := rfl
  rv_introT hI
  rv_symT hp stop [870] with [hL] using [ha, hs, hhalt]
  all_goals try first
    | exact hHO.1
    | exact hHO.2
    | exact ⟨1, rfl⟩
    | exact hw.after (by simp only [MachineState.code_setMem, *])
    | exact hw.alloc (by omega) (by omega) (by omega)
    | exact (hw.after (by simp only [*])).noCodeAt
        (hw.alloc (by omega) (by omega) (by omega)) (by omega)
    | exact EnvH.static_setMem (by assumption) (by omega)
    | omega
  all_goals
    rcases hff : firstFit l.holes 2056 8 with _ | ⟨q, hs'⟩ <;> simp only [hal2, h8n, hff] at hret1_16
  -- the halt, where the model's allocation fails
  · intro fr st r' m' h2' hacc
    exact hstop fr st r' m' h2' (idleLoop_none hj hid
      (by unfold HoleList.allocate; rw [show alignSize 2056 = 2056 by decide, hff]; rfl)) hacc
  · exfalso
    have h1 := hret1_16.2.1
    rw [memNat_word (a := sp + 184#64) (by omega), (by assumption : m1.getMem (sp + 184#64) = 0#64)] at h1
    exact absurd h1 (by decide)
  all_goals try (
    exfalso
    refine (by assumption : ¬ m1.getMem (sp + 184#64) = 0#64) (BitVec.eq_of_toNat_eq ?_)
    have h1 := hret1_16.1
    rw [memNat_word (m := m1) (show (sp + 184#64).toNat = (sp + 176#64).toNat + 8 by omega)] at h1
    exact h1)
  all_goals try (
    have hq := hret1_16.1
    rw [memNat_word (a := sp + 176#64) rfl] at hq
    obtain ⟨-, -, hqb, hqt, hq8⟩ := alloc_facts hcan hff
    rw [hbot'] at hqb
    have : (2056#64).toNat = 2056 := rfl
    first
      | (rw [hq]; omega)
      | exact hw.heap (by omega) (by omega))
  -- the continuation: `starts` allocated, `used` raised, zeroed
  obtain ⟨hq, -, hq16, hH1⟩ := hret1_16
  rw [memNat_word (a := sp + 176#64) rfl] at hq
  rw [memNat_word (a := sp + 192#64) (by omega)] at hq16
  obtain ⟨hal1, hc1, hqb, hqt, hq8⟩ := alloc_facts hcan hff
  rw [hbot'] at hqb
  have hqt' : q + 2056 ≤ env.alloc.top := hqt.trans_eq htp
  have hkA : ∀ a : Word, ¬ ((sp.toNat + 176 ≤ a.toNat ∧ a.toNat < sp.toNat + 200) ∨
      a.toNat = env.alloc.heap + 16 ∨ ∃ g ∈ l.holes, g.Mem a.toNat) → m1.getMem a = M.getMem a :=
    fun a ha => hret1_14 a (fun hw => ha (affW_sub rfl rfl e176 (by omega) (by omega) hw))
  have hkeep : ∀ o ∈ [env.alloc.firstSizeOff, env.alloc.bottomOff, env.alloc.topOff, env.alloc.pendingOff],
      memNat m1 (env.alloc.heap + o) = memNat M (env.alloc.heap + o) := by
    intro o ho
    rw [I.fs, I.bo, I.tpo, I.po] at ho
    have ho' : o = 8 ∨ o = 24 ∨ o = 32 ∨ o = 40 := by simpa using ho
    unfold memNat
    rw [hkA _ ?_]
    rintro (⟨h1, -⟩ | h1 | ⟨g, hg, hgm⟩)
    · rw [BitVec.toNat_ofNat] at h1; omega
    · rw [BitVec.toNat_ofNat] at h1; omega
    · have := hcan.hole g hg
      simp only [Hole.Mem, Hole.stop] at hgm this
      rw [BitVec.toNat_ofNat] at hgm; omega
  have hH1' : HolesAt (memNat m1) env.alloc.sizeOff env.alloc.nextOff (env.alloc.heap + env.alloc.firstNextOff)
      hs' := by
    rw [I.so, I.no, I.fn]; rw [e8] at hH1; exact hH1
  have hu0 : (m1.getMem (BitVec.ofNat 64 env.alloc.heap)).toNat = u := by
    rw [hkA _ ?_, ← memNat_word eH, ← huo, I.uo]
    · rfl
    rintro (⟨h1, -⟩ | h1 | ⟨g, hg, hgm⟩)
    · rw [eH] at h1; omega
    · rw [eH] at h1; omega
    · have := hcan.hole g hg
      simp only [Hole.Mem, Hole.stop] at hgm this
      rw [eH] at hgm; omega
  have hv : (m1.getMem (BitVec.ofNat 64 env.alloc.heap) + m1.getMem (sp + 192#64)).toNat =
      u + alignSize 2056 := by
    rw [BitVec.toNat_add, hu0, hq16, show alignSize 2056 = 2056 by decide]
    omega
  obtain ⟨hA2, -, -, -⟩ := alloc_step (own := []) (τ := l.hi) hA le_rfl ⟨1, rfl⟩
    (by rw [show alignSize 2056 = 2056 by decide]; exact hff) hH1' hkeep I.uo eH hv
  rw [show alignSize 2056 = 2056 by decide] at hA2
  have hapq := fun z (hz : (⟨q, 2056⟩ : Hole).Mem z) => canon_apart hc1 hz
  have hW3 : ∀ a : Word, StackW env sp (blkW (m1.getMem (sp + 176#64)).toNat (2056#64).toNat) a →
      a.toNat < env.alloc.heap ∨ env.alloc.heap + env.alloc.statSize ≤ a.toNat := by
    rintro a (⟨h1, -⟩ | ⟨h1, h2⟩)
    · omega
    · rw [hq] at h1 h2; omega
  -- the frame of the head: the pilot's `Wr`
  have hFM : FrameW (Wr env sp E) M m3 := by
    refine FrameW.trans (FrameW.setMem (FrameW.trans (FrameW.refl _ _) hret1_14 fun a hw => ?_)
      (Or.inr (Or.inr (Or.inl ⟨by rw [eH], by rw [eH]; omega⟩)))) hret3_14 fun a hw => ?_
    · rcases affW_sub rfl rfl e176 (by omega) (by omega) hw with ⟨h1, h2⟩ | h1 | ⟨g, hg, hgm⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · have := hcan.hole g hg
        simp only [Hole.Mem, Hole.stop] at hgm this
        refine Or.inr (Or.inr (Or.inr ⟨by omega, by omega, fun b hb hbm => ?_⟩))
        exact (hcan.hole_live hg hb).not_mem ⟨hgm.1, by simp only [Hole.stop]; omega⟩ hbm
    · rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · rw [hq] at h1 h2
        refine Or.inr (Or.inr (Or.inr ⟨by omega, by omega, fun b hb hbm => ?_⟩))
        exact (hapq a.toNat ⟨h1, by simp only [Hole.stop]; exact h2⟩).2 b hb hbm
  have hFN : FrameW (WrN env sp E) M m3 := hFM.mono fun a h => wr_wrN (by omega) h
  have hz8 : BitVec.truncate 8 (0#64) = 0#8 := rfl
  have hstz : StartsAt 256 m3 (m1.getMem (sp + 176#64)) (fun _ => 0) :=
    starts_zero (by rw [hq]; omega) (by rw [hq]; omega) fun k hk => by
      rw [hret3_16 k (by show k < 2056; omega), hz8]
  have hS0 : m3.getMem (m1.getMem (sp + 176#64)) = 0#64 := by
    have := hstz 0 (by omega)
    simpa using this
  refine hx (m1.getMem (sp + 176#64)) { l with holes := hs' } R _ m3 ?_ ?_
  rotate_left
  · refine ⟨⟨by simp only [Tactic.rf, h2], by simp only [Tactic.rf, h8], by simp only [Tactic.rf, h9],
      by simp only [Tactic.rf, h18], by simp only [Tactic.rf, h19], by simp only [Tactic.rf, h21], rfl,
      by simp only [Tactic.rf, h26], by simp only [Tactic.rf, h27]⟩, rfl, rfl, rfl, rfl, ?_, 0, rfl, ?_, ?_,
      hstz.congr fun b _ => by rw [← preG_zero, List.length_nil, cntG_zero], FrameW.refl _ _, hret3_15, rfl⟩
    · simp only [Tactic.rf]; rw [toNat_add_ofNat (by rw [hq]; omega)]
    · simp only [Tactic.rf]; rw [toNat_add_ofNat (by rw [hq]; omega)]
    · simp only [Tactic.rf, hS0]; rfl
  refine ⟨hz0, hj, h2, h9, h8, h18, h19, h21, h26, h27, l, pk, u + 2056, hid, by rw [hq]; exact hal1, ?_, ?_, ?_,
    hF.trans hFN fun a h => h, hret3_15, by simp only [hret3_17, MachineState.code_setMem, hret1_17, hcode]⟩
  · rw [hq]
    refine allocAt_keep' hA2 hret3_14 fun a ha => ⟨fun h1 => ?_, fun g hg hgm => ?_⟩
    · have := hW3 a ha; omega
    · rcases ha with ⟨h1, -⟩ | ⟨h1, h2⟩
      · have := hc1.hole g hg
        simp only [Hole.Mem, Hole.stop] at hgm this; omega
      · rw [hq] at h1 h2
        exact (hapq a.toNat ⟨h1, by simp only [Hole.stop]; exact h2⟩).1 g hg hgm
  · exact slots_keep hSl' (by omega) (by omega) (keep_low hFM (by omega) fun a ha hs => by
      rcases ha with h | h | h | h <;> omega)
  · exact hIn.keep (fun b hb => hb) hFN


/-! ## A pass's tail -/

-- measured 241k (`#count_heartbeats`, `Elab.async false`): one executor run with `deallocate` and both exits
set_option maxHeartbeats 360000 in
set_option rv_sym.heap true in
/-- **An idle pass's tail** (labels 440 to 497, 394 to 397): the placement skipped, `starts` freed (`deallocate`,
`used` lowered), to the next pass's head or, after the eighth, the loop's exit. -/
theorem itail_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD : Nat} {sp : Word}
    (F : Fx env p i L needS needC needD sp) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {M0 : MachineState} (hw : WindowsH env sp M0)
    {res base bp : Word} {ws : List Word} {ib : Nat} {E : List Hole} {h₀ : LHeap} {j : Nat}
    {S : Word} {l₁ : HoleList} {R0 : Reg → Word} {Me : MachineState}
    (hnext : j + 1 < 8 → ∀ R M, HdZ env sp res base bp ws ib E h₀ M0 (j + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 796, ret, top⟩ :: rest, R, M⟩)
    (hexit : j + 1 = 8 → ∀ R M, ExZ env sp res base bp ws ib E h₀ M0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 996, ret, top⟩ :: rest, R, M⟩)
    (hm : IMid env sp res base bp ws ib E h₀ M0 j S l₁ R0 Me) :
    ∀ R M, PreOut env 8#64 S [] j R0 Me R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 880, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hp := F.hp
  have hL := F.hL
  have hlay := env.layout
  have hge := hw.heap_ge
  have hle := hw.heapEnd_le
  have hstk := F.stk
  have hal16 := F.al
  have htop := F.top
  have I := img_of F.hae
  have hsl := hw.stackLimit_ge
  have hss := env.stat_le_stack
  have hok := env.alloc_ok
  have hheap := I.heap
  have hstat := I.stat
  have hok' : env.alloc.heap + env.alloc.statSize ≤ env.staticLo.toNat ∨ env.staticHi.toNat ≤ env.alloc.heap :=
    hok.2.2.2.2
  obtain ⟨hz0, hj, r2, r9, r8, r18, r19, r21, r26, r27, l, pk, u, hid, hal1, hAe, hSle, hIne, hF0e, hSte, hcodee⟩ :=
    hm
  obtain ⟨⟨h2, h8, h9, h18, h19, h21, h23, h26, h27⟩, h22, h24, h25, h20, -, hFW, hSt, hcode⟩ := id hI
  rw [r2] at h2; rw [r8] at h8; rw [r9] at h9; rw [r18] at h18; rw [r19] at h19; rw [r21] at h21
  rw [r26] at h26; rw [r27] at h27
  have hcan0 := hAe.1.2.2.1
  have hbS := hcan0.block _ (List.mem_cons_self ..)
  simp only [Hole.stop] at hbS
  have hbot0 : l₁.bottom = env.alloc.bottom := hAe.1.1
  have htp0 : l₁.top = env.alloc.top := hAe.1.2.1
  -- the allocator at `M`: the prefix sums wrote `starts` only
  have hA : AllocAt env.alloc M ⟨l₁, u⟩ (⟨S.toNat, 2056⟩ :: E) := by
    refine allocAt_keep' hAe hFW fun a ha => ⟨fun h1' => ?_, fun g hg hgm => ?_⟩
    · unfold blkW at ha; omega
    · unfold blkW at ha
      exact (hcan0.hole_live hg (List.mem_cons_self ..)).not_mem hgm (by simp only [Hole.Mem, Hole.stop]; omega)
  have e8 : (BitVec.ofNat 64 env.alloc.heap + 8#64).toNat = env.alloc.heap + 8 := by rw [I.heap]; rfl
  have eH : (BitVec.ofNat 64 env.alloc.heap).toNat = env.alloc.heap := by rw [I.heap]; rfl
  have hSmem : (⟨S.toNat, 2056⟩ : Hole) ∈ (⟨S.toNat, 2056⟩ :: E : List Hole) := List.mem_cons_self ..
  have hd := F.hdea l₁
  have hR : R .x2 = sp ∧ R .x8 = BitVec.ofNat 64 env.alloc.heap + 8#64 ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧
      R .x18 = 0#64 ∧ R .x19 = 2056#64 ∧ R .x21 = 0#64 ∧ R .x22 = 8#64 ∧ R .x24 = S ∧
      R .x26 = BitVec.ofNat 64 j + 1#64 ∧ R .x27 = 0#64 :=
    ⟨h2, h8, h9, h18, h19, h21, h22, h24, h26, h27⟩
  have hA' := hA
  obtain ⟨⟨hbot, htp, hcan, hused⟩, hfs, hpo, hbo, hto, huo, hHA0⟩ := hA'
  dsimp only at hbot htp hcan hused huo hHA0
  have hHA : HolesAt (memNat M) 0 8 ((BitVec.ofNat 64 env.alloc.heap + 8#64).toNat + 8) l₁.holes := by
    rw [e8, show env.alloc.heap + 8 + 8 = env.alloc.heap + env.alloc.firstNextOff by rw [I.fn]]
    rw [I.so, I.no] at hHA0; exact hHA0
  have hHO := holesOk_of_canon hcan
  have hal2 : alignSize (2056#64).toNat = 2056 := by decide
  have hSne := hcan.addr_ne (List.mem_append_right _ hSmem)
  have hSc : S.toNat = l₁.bottom ∨ l₁.bottom + 16 ≤ S.toNat := by
    have := hcan.align.1; have := hbS.2.1; simp only at hSne; omega
  rv_introT hR
  rv_symT hp stop [796, 996] through [788] with [hL] using [hd]
  all_goals try first
    | (show S.toNat + alignSize (2056#64).toNat ≤ l₁.top; rw [hal2]; omega)
    | (show ∀ g ∈ l₁.holes, Disj g ⟨S.toNat, alignSize (2056#64).toNat⟩
       rw [hal2]; exact fun g hg => hcan.hole_live hg hSmem)
    | exact hHO.1
    | exact hHO.2
    | exact ⟨1, rfl⟩
    | (rw [e8, show env.alloc.heap + 8 + 16 = env.alloc.heap + env.alloc.bottomOff by rw [I.bo]]; rw [hbo, hbot])
    | (rw [e8, show env.alloc.heap + 8 + 24 = env.alloc.heap + env.alloc.topOff by rw [I.tpo]]; rw [hto, htp])
    | (intro fr st r' m' hs' _
       exact (deallocStop_false hA hSmem rfl hal2 hs').elim)
    | exact hw.after (by simp only [*])
    | exact hw.alloc (by omega) (by omega) (by omega)
    | exact (hw.after (by simp only [*])).noCodeAt
        (hw.alloc (by omega) (by omega) (by omega)) (by omega)
    | omega
  all_goals
    obtain ⟨l₂, hd2, -, -, hA2, hst2⟩ := dealloc_site (r' := r1) (offs_of_image F.hae) hA hSmem e8 rfl hal2
      hret1_14 hret1_16 eH rfl
    rw [List.erase_cons_head] at hA2 hst2
    obtain ⟨pk', hid'⟩ := idleLoop_succ hid hal1 hd2
    have hFS : FrameW (Wr env sp E) M (m1.setMem (BitVec.ofNat 64 env.alloc.heap)
        (m1.getMem (BitVec.ofNat 64 env.alloc.heap) - r1 .x11)) := hst2.mono fun a h => by
      rcases h with h | h | h | ⟨h1, h2, hp⟩
      · exact .inl h
      · exact h.elim
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr ⟨h1, h2, fun b hb hbm => hp ⟨b, hb, by simp, hbm⟩⟩))
    have hFe : FrameW (Wr env sp E) Me M := hFW.mono fun a ha => by
      unfold blkW at ha
      refine .inr (.inr (.inr ⟨by omega, by omega, fun b hb hbm => ?_⟩))
      exact (canon_apart hcan0 (x := a.toNat) ⟨ha.1, by simp only [Hole.stop]; omega⟩).2 b hb hbm
    have hFt := hFe.trans hFS fun a h => h
    have hFtN : FrameW (WrN env sp E) Me _ := hFt.mono fun a h => wr_wrN (by omega) h
    have hSl2 := slots_keep hSle (by omega) (by omega) (keep_low hFt (by omega) fun a ha hs => by
      rcases ha with h | h | h | h <;> omega)
    have hIn2 := hIne.keep (fun b hb => hb) hFtN
    have hSt2 : env.Static (m1.setMem (BitVec.ofNat 64 env.alloc.heap)
        (m1.getMem (BitVec.ofNat 64 env.alloc.heap) - r1 .x11)) := EnvH.static_setMem hret1_15 (by rw [eH]; omega)
  · have hj7 : j = 7 := by
      have := congrArg BitVec.toNat hc
      rw [add_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact Nat.succ.inj this
    subst hj7
    exact hexit rfl _ _ ⟨hz0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hSl2.2, hSl2.1, hIn2, l₂, pk', _, hid', hA2,
      hF0e.trans hFtN fun a h => h, hSt2, by simp only [MachineState.code_setMem, hret1_17, hcode, hcodee]⟩
  · have hj8 : j + 1 < 8 := by
      have h8 : j + 1 ≠ 8 := fun e => hc (by rw [add_ofNat, e])
      omega
    exact hnext hj8 _ _ ⟨hz0, hj8, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp only [Tactic.rf]; rw [add_ofNat], rfl,
      hSl2.2, hSl2.1, hIn2, l₂, pk', _, hid', hA2, hF0e.trans hFtN fun a h => h, hSt2,
      by simp only [MachineState.code_setMem, hret1_17, hcode, hcodee]⟩


/-! ## The eight passes -/

/-- The idle passes from pass `j`, `k = 8 - j` left. -/
theorem idle_from {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD : Nat} {sp : Word}
    (F : Fx env p i L needS needC needD sp) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {M0 : MachineState} (hw : WindowsH env sp M0)
    {res base bp : Word} {ws : List Word} {ib : Nat} {E : List Hole} {h₀ : LHeap}
    (hstop : ∀ fr st r' m', r' .x10 = 2 → idleLoop 2056 8 8 h₀.list = none →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hx : ∀ R M, ExZ env sp res base bp ws ib E h₀ M0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 996, ret, top⟩ :: rest, R, M⟩) :
    ∀ k j, j + k = 8 → ∀ R M, HdZ env sp res base bp ws ib E h₀ M0 j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 796, ret, top⟩ :: rest, R, M⟩
  | 0, j, hk, R, M, hI => absurd hI.2.1 (by omega)
  | k + 1, j, hk, R, M, hI => by
    refine ihead_ok F hw hstop (fun S l₁ R0 R1 M1 hm hpi => ?_) R M hI
    obtain ⟨-, -, -, -, -, -, -, -, -, -, l, pk, u, -, -, hA1, -, -, -, -, hcode1⟩ := id hm
    have hbS := hA1.1.2.2.1.block _ (List.mem_cons_self ..)
    have hb1 := hA1.1.1
    have ht1 := hA1.1.2.1
    simp only [Hole.stop] at hbS
    dsimp only at hb1 ht1
    have hS : InHeap env S.toNat 2056 := ⟨by omega, by omega, Nat.mod_eq_zero_of_dvd hbS.2.1⟩
    refine pre_loop F.hp F.hL hS (hw.after hcode1) (fun R2 M2 hpo => ?_) 255 R1 M1 hpi
    exact itail_ok F hw (fun hj R3 M3 hI3 => idle_from F hw hstop hx k (j + 1) (by omega) R3 M3 hI3)
      (fun hj => hx) hm R2 M2 hpo

/-- **The idle sort loop** (labels 394 to 497, entered at 398, a block with no nonzero word): the eight passes, each
allocating and freeing `starts`, to the loop's exit with the allocator the model's `idleLoop 2056 8 8` from the
block's entry list; the run stops (`a0 = 2`) only where that is `none`. -/
theorem idle_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD : Nat} {sp : Word}
    (F : Fx env p i L needS needC needD sp) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {M0 : MachineState} (hw : WindowsH env sp M0)
    {res base bp : Word} {ws : List Word} {ib : Nat} {E : List Hole} {h₀ : LHeap}
    (hstop : ∀ fr st r' m', r' .x10 = 2 → idleLoop 2056 8 8 h₀.list = none →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hx : ∀ R M, ExZ env sp res base bp ws ib E h₀ M0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 996, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, HdZ env sp res base bp ws ib E h₀ M0 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 796, ret, top⟩ :: rest, R, M⟩ :=
  idle_from F hw hstop hx 8 0 rfl

/-! ## The empty `members` -/

/-- The block's trace up to the drop of the (empty) pairs is the idle loop's. -/
theorem run_zero {l₀ l : HoleList} {pk : Nat} (h : idleLoop 2056 8 8 l₀ = some (l, pk)) :
    ∃ e pk', run (opsC 0 ++ opsS 0 ++ opsF) l₀ (fun _ => none) = some (l, e, pk') := by
  have e : run (opsC 0 ++ opsS 0 ++ opsF) l₀ (fun _ => none) =
      some (l, Function.update (fun _ => none) kPairs none, max pk l.hi) := by
    simp only [opsC, opsS, opsF, pushOps, List.nil_append, List.cons_append, run, h, freeK, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def]
  exact ⟨_, _, e⟩

set_option rv_sym.heap true in
/-- **The empty `members`** (labels 498 to 502, no nonzero word): its header `(0, 8, 0)` written, to label 594. -/
theorem zout_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD : Nat} {sp : Word}
    (F : Fx env p i L needS needC needD sp) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {M0 : MachineState} (hw : WindowsH env sp M0)
    {res base bp : Word} {ws : List Word} {ib : Nat} {E : List Hole} {h₀ : LHeap}
    (hx : ∀ R M, ZeroOut env sp res base bp ws ib E h₀ M0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1188, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, ExZ env sp res base bp ws ib E h₀ M0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 996, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hp := F.hp
  have hL := F.hL
  have hlay := env.layout
  have hge := hw.heap_ge
  have hle := hw.heapEnd_le
  have hstk := F.stk
  have hal16 := F.al
  have htop := F.top
  have hsl := hw.stackLimit_ge
  have hss := env.stat_le_stack
  obtain ⟨hz0, h2, h9, h8, h19, h21, h23, h27, hSl, hFr, hIn, l, pk, u, hid, hA, hF, hSt, hcode⟩ := id hI
  obtain ⟨e', pk', hrun⟩ := run_zero hid
  have e80 : (sp + 0x80#64).toNat = sp.toNat + 0x80 := toNat_add_ofNat (by omega)
  have e88 : (sp + 0x88#64).toNat = sp.toNat + 0x88 := toNat_add_ofNat (by omega)
  have e90 : (sp + 0x90#64).toNat = sp.toNat + 0x90 := toNat_add_ofNat (by omega)
  rv_introT hI
  rv_symT hp stop [1188] with [hL]
  all_goals try first
    | exact (hw.after (by simp only [MachineState.code_setMem, *])).noCodeAt
        (hw.stackObj (by omega) (by omega)) (by omega)
  have hW : ∀ a : Word, (a = sp + 0x80#64 ∨ a = sp + 0x88#64 ∨ a = sp + 0x90#64) →
      sp.toNat + 0x80 ≤ a.toNat ∧ a.toNat < sp.toNat + 0x98 := by
    rintro a (rfl | rfl | rfl) <;> omega
  have hFS : FrameW (fun a => a = sp + 0x80#64 ∨ a = sp + 0x88#64 ∨ a = sp + 0x90#64) M
      (((M.setMem (sp + 0x80#64) 0#64).setMem (sp + 0x88#64) 8#64).setMem (sp + 0x90#64) 0#64) :=
    (((FrameW.refl _ _).setMem (Or.inl rfl)).setMem (Or.inr (Or.inl rfl))).setMem (Or.inr (Or.inr rfl))
  have hFN : FrameW (WrN env sp E) M
      (((M.setMem (sp + 0x80#64) 0#64).setMem (sp + 0x88#64) 8#64).setMem (sp + 0x90#64) 0#64) :=
    hFS.mono fun a ha => .inl ⟨by have := hW a ha; omega, by have := hW a ha; omega⟩
  have hSl2 := slots_keep (M' := ((M.setMem (sp + 0x80#64) 0#64).setMem (sp + 0x88#64) 8#64).setMem
    (sp + 0x90#64) 0#64) ⟨hFr, hSl⟩ (by omega) (by omega) (keep_low hFS (by omega) fun a ha hs => by
      have := hW a ha; omega)
  refine hx _ _ ⟨hz0, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, hSl2.2, hSl2.1, hIn.keep (fun b hb => hb) hFN,
    l, e', pk', u, hrun, ?_, hF.trans hFN fun a h => h, ?_, ?_⟩
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  · exact MachineState.getMem_setMem_eq
  · refine allocAt_keep' hA hFS fun a ha => ⟨fun h1 => by have := hW a ha; omega, fun g hg hgm => ?_⟩
    have := hW a ha
    have h6 := hA.1.2.2.1.hole g hg
    have hb := hA.1.2.1
    simp only [Hole.Mem, Hole.stop] at hgm h6 hb; omega
  · exact EnvH.static_setMem_stack (EnvH.static_setMem_stack (EnvH.static_setMem_stack hSt (by omega)) (by omega))
      (by omega)
  · simp only [MachineState.code_setMem, hcode]

end Rv64mc.ProofF.BytecodeNew.Grp

/-- info: 'Rv64mc.ProofF.BytecodeNew.Grp.idle_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Grp.idle_ok

/-- info: 'Rv64mc.ProofF.BytecodeNew.Grp.zout_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Grp.zout_ok
