/-
  Rv64mcFaithful.ProofF.StackedOpening.Loop

  **The drop loop of `Vec<StackClaim>`** in `verify_stacked_opening` (labels 1337 to 1380 of
  `Rv64mc.GenF.Verifier.VerifyStackedOpening`): from the claims' length, capacity and buffer in the frame, every
  element's vectors are freed (`deallocate`, then `used` lowered) and the run reaches label 1380 with the heap's state
  `HeapSt env M later fin`: the elements' blocks off the list of blocks to free.

  The loop's head is label 1360, by `Total.loop` with the elements left. Its body is three parts, each one executor
  run with at most one call: `head_ok` (from 1360: the element's tag, and the first vector of a two-vector element),
  `free_ok` (from 1348: a vector at offset 16 or 32) and `next_ok` (from 1358: the next element, the back edge or the
  exit). The four back edges of the template (1373, 1375, 1377, 1379) are the jumps from `head_ok`'s paths into
  `free_ok` and `next_ok`.

  ## Main definitions

  * `Cur`, `Head`, `Next`, `Free`, `Exit`

  ## Main results

  * `next_ok`, `free_ok`, `head_ok`, `loop_ok`, `region_ok`
-/

import Rv64mcFaithful.ProofF.StackedOpening.Region

namespace Rv64mc.ProofF.StackedOpening

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.GenF.Verifier.VerifyStackedOpening (Link tmpl)

/-- The loop's registers and the buffer: `s2` the `HoleList`, `s3` the niche, `s4` the end, `s0`, `s1`, `s6` as at
the region's entry; the element `c` with `k` left, inside the claims' buffer `bB`, which is freed later. -/
def Cur (env : EnvH) (bB : Hole) (later : List Hole) (v8 v9 v22 : Word) (k : Nat) (c : Word) (r : Reg → Word) :
    Prop :=
  r .x18 = BitVec.ofNat 64 env.alloc.heap + 8#64 ∧ r .x19 = 0xffffffffffffffff#64 ∧
    r .x20 = c + BitVec.ofNat 64 (80 * k) ∧ r .x8 = v8 ∧
    r .x9 = v9 ∧ r .x22 = v22 ∧ bB ∈ later ∧ env.alloc.bottom ≤ bB.addr ∧ bB.stop ≤ env.alloc.top ∧
    bB.addr ≤ c.toNat ∧ c.toNat + 80 * k ≤ bB.stop ∧ c.toNat % 8 = 0 ∧ 0 < k

/-- The loop's head, label 1360. -/
def Head (env : EnvH) (sp : Word) (M0 : MachineState) (bB : Hole) (later fin : List Hole) (v8 v9 v22 : Word)
    (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  St env sp M0 r M ∧ Cur env bB later v8 v9 v22 k (r .x21) r ∧ HeapSt env M (elems M (r .x21) k ++ later) fin

/-- An element's blocks freed, label 1358. -/
def Next (env : EnvH) (sp : Word) (M0 : MachineState) (bB : Hole) (later fin : List Hole) (v8 v9 v22 : Word)
    (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  St env sp M0 r M ∧ Cur env bB later v8 v9 v22 k (r .x21) r ∧
    HeapSt env M (elems M (r .x21 + 80#64) (k - 1) ++ later) fin

/-- A vector of 16-byte elements to free, its capacity in `a3` and its pointer at offset `o`, label 1348. -/
def Free (env : EnvH) (sp : Word) (M0 : MachineState) (bB : Hole) (later fin : List Hole) (v8 v9 v22 : Word)
    (k : Nat) (o : Word) (r : Reg → Word) (M : MachineState) : Prop :=
  St env sp M0 r M ∧ Cur env bB later v8 v9 v22 k (r .x21) r ∧ r .x10 = o ∧ (o = 16#64 ∨ o = 32#64) ∧
    r .x13 ≠ 0#64 ∧
    HeapSt env M (⟨(M.getMem (r .x21 + o)).toNat, alignSize (r .x13 <<< 4).toNat⟩ ::
      (elems M (r .x21 + 80#64) (k - 1) ++ later)) fin

/-- The loop's exit, label 1380. -/
def Exit (env : EnvH) (sp : Word) (M0 : MachineState) (later fin : List Hole) (v8 v9 v22 : Word)
    (r : Reg → Word) (M : MachineState) : Prop :=
  St env sp M0 r M ∧ r .x8 = v8 ∧ r .x9 = v9 ∧ r .x22 = v22 ∧ HeapSt env M later fin

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needD : Nat} {sp : Word}
  {M0 : MachineState} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {bB : Hole}
  {later fin : List Hole} {v8 v9 v22 : Word}

/-- The loop's back edge, from an element with `k` left. -/
abbrev Back (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (H : Nat → (Reg → Word) → MachineState → Prop) (k : Nat) : Prop :=
  ∀ r M, H (k - 1) r M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 2720, ret, top⟩ :: rest, r, M⟩

/-- The continuation at the loop's exit. -/
abbrev Cont (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (X : (Reg → Word) → MachineState → Prop) : Prop :=
  ∀ r M, X r M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 2760, ret, top⟩ :: rest, r, M⟩

theorem vecBlocks_zero {p s : Word} : vecBlocks 0#64 p s = [] := rfl

theorem vecBlocks_ne {c p s : Word} (h : c ≠ 0#64) : vecBlocks c p s = [⟨p.toNat, alignSize s.toNat⟩] := by
  simp [vecBlocks, h]

theorem ofNat_80 (k : Nat) : BitVec.ofNat 64 (80 * (k + 1)) = 80#64 + BitVec.ofNat 64 (80 * k) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, BitVec.toNat_add]; omega

/-- Two elements or more left: the cursor plus 80 is not the end. -/
theorem ne_80 {c : Word} {k : Nat} (h : 80 * (k + 2) < 2 ^ 64) : c + 80#64 ≠ c + BitVec.ofNat 64 (80 * (k + 2)) := by
  intro e
  have e := congrArg (fun x => x - c) e
  simp only [BitVec.add_comm c, BitVec.add_sub_cancel] at e
  have e := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at e
  omega

set_option rv_sym.heap true in
/-- **The next element** (label 1358): the cursor advanced, the exit or the back edge. -/
theorem next_ok (F : Fx env p i L needD sp M0) {k : Nat}
    (hb : Back p i Q ret top rest (Head env sp M0 bB later fin v8 v9 v22) k)
    (hx : Cont p i Q ret top rest (Exit env sp M0 later fin v8 v9 v22)) {r : Reg → Word} {M : MachineState}
    (hN : Next env sp M0 bB later fin v8 v9 v22 k r M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 2716, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨⟨h2, h23, hf, hS, hcode⟩, ⟨h18, h19, h20, h8, h9, h22, hB, hBb, hBt, hcl, hch, hc8, hk⟩, hH⟩ := hN
  have hp := F.hp
  have hR := And.intro h2 (And.intro h23 (And.intro h18 (And.intro h19 (And.intro h20 (And.intro h8
    (And.intro h9 h22))))))
  have h80 : (r .x21 + 80#64).toNat = (r .x21).toNat + 80 := add_toNat (env := env) (o := 80) (by omega) (by omega)
  have hlt : 80 * k < 2 ^ 64 := by have := env.heap_le_static; have := env.staticLo.isLt; omega
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rv_introT hR
  rv_symT hp stop [2720, 2760]
  · -- the last element: the exit
    cases k with
    | zero => exact hx _ _ ⟨⟨rfl, rfl, hf, hS, hcode⟩, rfl, rfl, rfl, by simpa [elems] using hH⟩
    | succ k => exact absurd hc (ne_80 hlt)
  · -- the back edge
    cases k with
    | zero => exact absurd (by simp) hc
    | succ k =>
      clear hc
      have g1 : bB.addr ≤ (r .x21 + 80#64).toNat := by rw [h80]; omega
      have g2 : (r .x21 + 80#64).toNat + 80 * (k + 1 + 1 - 1) ≤ bB.stop := by rw [h80]; omega
      have g3 : (r .x21 + 80#64).toNat % 8 = 0 := by rw [h80]; omega
      have g4 : r .x21 + BitVec.ofNat 64 (80 * (k + 1 + 1)) =
          r .x21 + 80#64 + BitVec.ofNat 64 (80 * (k + 1 + 1 - 1)) := by
        rw [show k + 1 + 1 - 1 = k + 1 from rfl, ofNat_80 (k + 1), BitVec.add_assoc]
      exact hb _ _ ⟨⟨rfl, rfl, hf, hS, hcode⟩, ⟨rfl, rfl, g4, rfl, rfl, rfl, hB, hBb, hBt, g1, g2, g3, by omega⟩,
        hH⟩

set_option rv_sym.heap true in
/-- **A vector of 16-byte elements freed** (label 1348), then the next element. -/
theorem free_ok (F : Fx env p i L needD sp M0) {k : Nat} {o : Word}
    (hb : Back p i Q ret top rest (Head env sp M0 bB later fin v8 v9 v22) k)
    (hx : Cont p i Q ret top rest (Exit env sp M0 later fin v8 v9 v22)) {r : Reg → Word} {M : MachineState}
    (hF : Free env sp M0 bB later fin v8 v9 v22 k o r M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 2696, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨⟨h2, h23, hf, hS, hcode⟩, ⟨h18, h19, h20, h8, h9, h22, hB, hBb, hBt, hcl, hch, hc8, hk⟩, h10, ho, h13,
    hH⟩ := hF
  obtain ⟨lv, ⟨hh, hat⟩, hnd, hin, hdf⟩ := hH
  have hp := F.hp
  have hL := F.hL
  have hW := F.win.after hcode
  have hroom := F.room
  have hD := F.hD lv ⟨(M.getMem (r .x21 + o)).toNat, alignSize (r .x13 <<< 4).toNat⟩
  have hot : o.toNat ≤ 32 := by rcases ho with rfl | rfl <;> decide
  have hco : (r .x21 + o).toNat = (r .x21).toNat + o.toNat := by
    rw [BitVec.toNat_add]; have := env.heap_le_static; have := env.staticLo.isLt; omega
  have ho8 : o.toNat % 8 = 0 := by rcases ho with rfl | rfl <;> decide
  have hR := And.intro h2 (And.intro h23 (And.intro h18 (And.intro h19 (And.intro h20 (And.intro h8
    (And.intro h9 (And.intro h22 h10)))))))
  rv_introT hR
  rv_symT hp stop [2716] with [hL, hW.heap_ge, hW.heapEnd_le, hW.top_le, hW.alloc_ge, env.stat_le_stack, env.layout,
    F.room, F.al] using [hD]
  all_goals try first
    | exact hW.heap (by rw [hco]; omega) (by rw [hco]; omega)
    | exact used_win hW (by omega)
    | exact used_al
    | exact used_code hW (by omega) (by assumption)
    | exact hS
    | exact ⟨hh, hat⟩
    | exact hin _ (List.mem_cons_self ..)
    | exact list_toNat
  have hbB := hin bB (List.mem_cons_of_mem _ (List.mem_append_right _ hB))
  have hne : bB ≠ ⟨(M.getMem (r .x21 + o)).toNat, alignSize (r .x13 <<< 4).toNat⟩ := fun e =>
    (List.nodup_cons.1 hnd).1 (e ▸ List.mem_append_right _ hB)
  have hH := heap_step F.used hnd hin hdf hret1_17 hret1_16
  have h80 : (r .x21 + 80#64).toNat = (r .x21).toNat + 80 := add_toNat (env := env) (o := 80) (by omega) (by omega)
  rw [← elems_congr (lo := bB.addr) (hi := bB.stop) hBt
    (fun a h1 h2 => get_step hret1_14 hbB hne h1 h2 hBt hBb) (k - 1) _ (by omega) (by omega)] at hH
  refine next_ok F hb hx ?_
  exact ⟨⟨rfl, rfl, frame_step hf rfl hret1_14, static_used hret1_15,
    by rw [MachineState.code_setMem, hret1_18, hcode]⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, hB, hBb, hBt, hcl, hch, hc8,
    hk⟩, hH⟩

set_option rv_sym.heap true in
/-- **The loop's body from its head** (label 1360): the element's tag, and for a two-vector element its first
vector freed; then `free_ok` or `next_ok`. -/
theorem head_ok (F : Fx env p i L needD sp M0) {k : Nat}
    (hb : Back p i Q ret top rest (Head env sp M0 bB later fin v8 v9 v22) k)
    (hx : Cont p i Q ret top rest (Exit env sp M0 later fin v8 v9 v22)) {r : Reg → Word} {M : MachineState}
    (hI : Head env sp M0 bB later fin v8 v9 v22 k r M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 2720, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨⟨h2, h23, hf, hS, hcode⟩, ⟨h18, h19, h20, h8, h9, h22, hB, hBb, hBt, hcl, hch, hc8, hk⟩, hH⟩ := hI
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨lv, ⟨hh, hat⟩, hnd, hin, hdf⟩ := id hH
  have hp := F.hp
  have hL := F.hL
  have hW := F.win.after hcode
  have hroom := F.room
  have hD := F.hD lv ⟨(M.getMem (r .x21 + 8#64)).toNat, alignSize (M.getMem (r .x21) <<< 3).toNat⟩
  have hw : ∀ o : Nat, o ≤ 80 → (r .x21 + BitVec.ofNat 64 o).toNat = (r .x21).toNat + o := fun o ho =>
    add_toNat (env := env) (by omega) (by omega)
  have e8 := hw 8 (by omega); have e24 := hw 24 (by omega)
  have hR := And.intro h2 (And.intro h23 (And.intro h18 (And.intro h19 (And.intro h20 (And.intro h8
    (And.intro h9 h22))))))
  rv_introT hR
  rv_symT hp stop [2696, 2716] with [hL, hW.heap_ge, hW.heapEnd_le, hW.top_le, hW.alloc_ge, env.stat_le_stack,
    env.layout, F.room, F.al] using [hD]
  all_goals try first
    | exact hW.heap (by omega) (by omega)
    | exact used_win hW (by omega)
    | exact used_al
    | exact used_code hW (by omega) (by assumption)
    | exact hS
    | exact ⟨hh, hat⟩
    | exact list_toNat
  · -- tag `-1`, no vector
    refine next_ok F hb hx ?_
    exact ⟨⟨rfl, rfl, hf, hS, hcode⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, hB, hBb, hBt, hcl, hch, hc8, hk⟩,
      by simpa [Tactic.rf_get_x21, elems, elemBlocks, vecBlocks, hc_1, hc] using hH⟩
  · -- tag `-1`, a vector at 16
    refine free_ok F hb hx (o := 16#64) ?_
    exact ⟨⟨rfl, rfl, hf, hS, hcode⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, hB, hBb, hBt, hcl, hch, hc8, hk⟩, rfl,
      Or.inl rfl, hc, by simpa [Tactic.rf_get_x21, Tactic.rf_get_x13, elems, elemBlocks, vecBlocks, hc_1, hc] using hH⟩
  · -- two vectors, the first empty, the second empty
    refine next_ok F hb hx ?_
    exact ⟨⟨rfl, rfl, hf, hS, hcode⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, hB, hBb, hBt, hcl, hch, hc8, hk⟩,
      by simpa [Tactic.rf_get_x21, elems, elemBlocks, vecBlocks, hc_1, hc_2, hc] using hH⟩
  · -- two vectors, the first empty, the second at 32
    refine free_ok F hb hx (o := 32#64) ?_
    exact ⟨⟨rfl, rfl, hf, hS, hcode⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, hB, hBb, hBt, hcl, hch, hc8, hk⟩, rfl,
      Or.inr rfl, hc, by
        simpa [Tactic.rf_get_x21, Tactic.rf_get_x13, elems, elemBlocks, vecBlocks, hc_1, hc_2, hc] using hH⟩
  · -- the first vector is in use
    exact hin _ (by simp [elems, elemBlocks, vecBlocks, hc_1, hc])
  all_goals
    have hrem : elems M (r .x21) (k + 1) ++ later =
        ⟨(M.getMem (r .x21 + 8#64)).toNat, alignSize (M.getMem (r .x21) <<< 3).toNat⟩ ::
          (vecBlocks (M.getMem (r .x21 + 24#64)) (M.getMem (r .x21 + 32#64)) (M.getMem (r .x21 + 24#64) <<< 4) ++
            (elems M (r .x21 + 80#64) k ++ later)) := by
      simp only [elems, elemBlocks, hc_1, ↓reduceIte, vecBlocks_ne hc_2, List.cons_append, List.nil_append,
        List.append_assoc]
    rw [hrem] at hnd hin hdf
    have hbB := hin bB (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ hB)))
    have hne : bB ≠ ⟨(M.getMem (r .x21 + 8#64)).toNat, alignSize (M.getMem (r .x21) <<< 3).toNat⟩ := fun e =>
      (List.nodup_cons.1 hnd).1 (e ▸ List.mem_append_right _ (List.mem_append_right _ hB))
    have hH' := heap_step F.used hnd hin hdf hret1_17 hret1_16
    have g : ∀ a : Word, bB.addr ≤ a.toNat → a.toNat < bB.stop → _ := fun a h1 h2 =>
      get_step (v := MachineState.getMem m1 (BitVec.ofNat 64 env.alloc.heap) - r1 .x11) hret1_14 hbB hne h1 h2 hBt hBb
    have h80 : (r .x21 + 80#64).toNat = (r .x21).toNat + 80 := hw 80 (by omega)
    have e32 := hw 32 (by omega)
    have g24 := g (r .x21 + 24#64) (by rw [e24]; omega) (by rw [e24]; omega)
    have g32 := g (r .x21 + 32#64) (by rw [e32]; omega) (by rw [e32]; omega)
    rw [← elems_congr (lo := bB.addr) (hi := bB.stop) hBt g k _ (by rw [h80]; omega) (by rw [h80]; omega)] at hH'
    rw [g24] at hc
  · -- the second vector empty
    rw [hc, vecBlocks_zero, List.nil_append] at hH'
    refine next_ok F hb hx ?_
    exact ⟨⟨rfl, rfl, frame_step hf rfl hret1_14, static_used hret1_15,
      by rw [MachineState.code_setMem, hret1_18, hcode]⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, hB, hBb, hBt, hcl, hch, hc8, hk⟩, hH'⟩
  · -- the second vector at 32
    rw [vecBlocks_ne hc, ← g24, ← g32, List.singleton_append] at hH'
    refine free_ok F hb hx (o := 32#64) ?_
    exact ⟨⟨rfl, rfl, frame_step hf rfl hret1_14, static_used hret1_15,
      by rw [MachineState.code_setMem, hret1_18, hcode]⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, hB, hBb, hBt, hcl, hch, hc8, hk⟩, rfl, Or.inr rfl, by rw [g24]; exact hc, hH'⟩

/-- **The loop**, by `Total.loop` with the elements left as the measure. -/
theorem loop_ok (F : Fx env p i L needD sp M0)
    (hx : Cont p i Q ret top rest (Exit env sp M0 later fin v8 v9 v22)) :
    ∀ k r M, Head env sp M0 bB later fin v8 v9 v22 k r M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 2720, ret, top⟩ :: rest, r, M⟩ :=
  Total.loop (I := rvIsa) (Head env sp M0 bB later fin v8 v9 v22) fun k _ _ hH ih =>
    head_ok F (fun r' M' h => ih (k - 1) r' M' (by have := hH.2.1.2.2.2.2.2.2.2.2.2.2.2.2; omega) h) hx hH

/-- `80 * n` as the code computes it. -/
theorem shl_80 (x : Word) : (x <<< 6) + (x <<< 4) = BitVec.ofNat 64 (80 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

set_option rv_sym.heap true in
/-- **The drop of `Vec<StackClaim>`** (label 1337): its length and buffer read from the frame, nothing to do for an
empty vector, else the loop over its elements. -/
theorem region_ok (F : Fx env p i L needD sp M0)
    (hx : Cont p i Q ret top rest (Exit env sp M0 later fin v8 v9 v22)) {r : Reg → Word} {M : MachineState}
    (hS : St env sp M0 r M) (h8 : r .x8 = v8) (h22 : r .x22 = v22) (h9 : M.getMem (sp + 0x280#64) = v9)
    (hBx : (M.getMem (sp + 0x288#64)).toNat ≠ 0 → bB ∈ later ∧ env.alloc.bottom ≤ bB.addr ∧
      bB.stop ≤ env.alloc.top ∧ bB.addr = v9.toNat ∧ v9.toNat + 80 * (M.getMem (sp + 0x288#64)).toNat ≤ bB.stop ∧
      v9.toNat % 8 = 0)
    (hH : HeapSt env M (elems M v9 (M.getMem (sp + 0x288#64)).toNat ++ later) fin) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 2674, ret, top⟩ :: rest, r, M⟩ := by
  obtain ⟨h2, h23, hf, hS, hcode⟩ := hS
  have hp := F.hp
  have hW := F.win.after hcode
  have hroom := F.room
  have hfr := F.frame
  have hal16 := F.al
  have hR := And.intro h2 (And.intro h23 (And.intro h8 h22))
  rv_introT hR
  rv_symT hp stop [2720, 2760] with [hW.top_le, hW.alloc_ge, env.stat_le_stack, env.layout, F.room, F.frame]
  · exact slot_win F (o := 648) (by omega)
  · exact slot_win F (o := 640) (by omega)
  · -- empty: the exit
    refine hx _ _ ?_
    refine ⟨⟨rfl, rfl, hf, hS, hcode⟩, rfl, h9, rfl, ?_⟩
    rw [hc] at hH
    simpa [elems] using hH
  · -- the loop
    have hk : 0 < (M.getMem (sp + 0x288#64)).toNat := by
      rcases Nat.eq_zero_or_pos (M.getMem (sp + 0x288#64)).toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq h) hc
      · exact h
    clear hc
    obtain ⟨hB, hBb, hBt, hpa, hlen, hal⟩ := hBx (by omega)
    refine loop_ok F hx _ _ _ ⟨⟨rfl, rfl, hf, hS, hcode⟩, ⟨rfl, rfl, ?_, rfl, h9, rfl, hB, hBb, hBt, ?_, ?_, ?_, hk⟩,
      ?_⟩
    · show M.getMem (sp + 0x280#64) + ((M.getMem (sp + 0x288#64) <<< 6) + (M.getMem (sp + 0x288#64) <<< 4)) = _
      rw [shl_80]; rfl
    · show bB.addr ≤ (M.getMem (sp + 0x280#64)).toNat; rw [h9]; omega
    · show (M.getMem (sp + 0x280#64)).toNat + _ ≤ _; rw [h9]; omega
    · show (M.getMem (sp + 0x280#64)).toNat % 8 = 0; rw [h9]; omega
    · show HeapSt env M (elems M (M.getMem (sp + 0x280#64)) _ ++ later) fin; rw [h9]; exact hH

end Rv64mc.ProofF.StackedOpening

/-- info: 'Rv64mc.ProofF.StackedOpening.loop_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.StackedOpening.loop_ok

/-- info: 'Rv64mc.ProofF.StackedOpening.region_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.StackedOpening.region_ok

