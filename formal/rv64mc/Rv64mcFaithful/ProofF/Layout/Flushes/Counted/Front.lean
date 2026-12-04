/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Counted.Front

  **`counted`'s first side** (labels 0 to 35, pc 0 to 71): the saves (`cut_entry`), the arguments moved into
  callee-saved registers, `counter`'s header copied into the frame at `sp + 0x60`, the slices `(prefix, 2)`,
  `(sp + 0x60, 1)`, `(suffix, len)` stored at `sp + 0x30`, then `concat` into `sp` (`concat_callC`), `counter`'s
  drop (`drop1`) and the second side (`at150`).

  ## Main results

  * `at24`, `at0`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Counted.Mid

namespace Rv64mc.ProofF.Layout.Counted

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.StateDerived (Ent At)
open Rv64mc.GenF.Verifier.Layout.Flushes.Counted (Link tmpl)

variable {V : Ent} {L : Link} {nK nD nC nG : Nat} {A : Args}

/-- **A word of a region the precondition places by `HdrH`**: its number, outside the stack, in a window. -/
theorem hdrH_word (hO : Ok V L nK nD nC nG A) {w : Word} {n : Nat} (h : HdrH V.live V.own V.top w.toNat n) {k : Nat}
    (hk : k + 8 ≤ n) : (w + BitVec.ofNat 64 k).toNat = w.toNat + k ∧
      ¬(V.env.stackLimit.toNat ≤ (w + BitVec.ofNat 64 k).toNat ∧ (w + BitVec.ofNat 64 k).toNat < V.top.toNat) ∧
      inWindow (w + BitVec.ofNat 64 k) 8 = true := by
  have hI := hO.toImg
  have hw := hO.win
  have hs := hI.stk
  have hl := hI.slim
  have hn : w.toNat + n ≤ 0xc0000000 := by
    rcases h.2 with ⟨-, h3⟩ | ⟨c, hc, -, -, h3⟩
    · exact h3
    · have := hI.live_heap hc; simp only [Hole.stop] at h3 this; omega
  have e : (w + BitVec.ofNat 64 k).toNat = w.toNat + k := toNat_add_ofNat (by omega)
  refine ⟨e, ?_, ?_⟩
  · rw [e]
    rcases h.2 with ⟨h1, -⟩ | ⟨c, hc, -, h1, h3⟩
    · omega
    · have := hI.live_heap hc; simp only [Hole.stop] at h3 this; omega
  · rcases h.2 with ⟨h1, h3⟩ | ⟨c, hc, -, h1, h3⟩
    · exact hw.stackObj (by rw [e]; omega) (by rw [e]; omega)
    · have := hI.live_heap hc
      simp only [Hole.stop] at h3
      exact hw.heapObj (by rw [e]; omega) (by rw [e, hO.hae]; simp only [AllocEnv.image]; omega)

set_option maxHeartbeats 450000 in -- the nine stores read back, then the call's three slices
/-- **At the first `concat`** (label 35): the stores of labels 17 to 31 done, the call, `counter`'s drop, then
`at150`. -/
theorem call71 (hO : Ok V L nK nD nC nG A) {r r1 : Reg → Word} {M : MachineState} {g : LHeap}
    (hB : Cut V A.cbs 0 V.own r M g V.live)
    (hM : ∀ a : Word, ¬(V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.top.toNat) → M.getMem a = V.m0.getMem a)
    (h1 : r1 .x1 = L.s0.hi) (h2 : r1 .x2 = spC V) (hks : KS V r1) (h10 : r1 .x10 = spC V)
    (h11 : r1 .x11 = spC V + 48#64) (h8 : r1 .x8 = V.R0 .x10) (h9 : r1 .x9 = V.R0 .x15) (h18 : r1 .x18 = V.R0 .x14)
    (h19 : r1 .x19 = V.R0 .x11) (h20 : r1 .x20 = V.R0 .x13) :
    At V 71 r1 (((((((((M.setMem (spC V + 96#64) (V.m0.getMem (V.R0 .x12))).setMem
      (spC V + 104#64) (V.m0.getMem (V.R0 .x12 + 8#64))).setMem (spC V + 112#64)
      (V.m0.getMem (V.R0 .x12 + 16#64))).setMem (spC V + 48#64) (V.R0 .x11)).setMem (spC V + 56#64) 2#64).setMem
      (spC V + 64#64) (spC V + 96#64)).setMem (spC V + 72#64) 1#64).setMem (spC V + 80#64) (V.R0 .x14)).setMem
      (spC V + 88#64) (V.R0 .x15)) := by
  have hL := hO.hL
  have hf0 := hO.fr
  obtain ⟨hown, -, -, hl2, hh11, hs11, hp11, -, hf12, h15s, hh14, hs14, hp14⟩ := hO.pre
  rw [hO.hsp] at hh11 hh14
  obtain ⟨M1, hM1⟩ : ∃ M1, M1 = ((((((((M.setMem (spC V + 96#64) (V.m0.getMem (V.R0 .x12))).setMem
      (spC V + 104#64) (V.m0.getMem (V.R0 .x12 + 8#64))).setMem (spC V + 112#64)
      (V.m0.getMem (V.R0 .x12 + 16#64))).setMem
      (spC V + 48#64) (V.R0 .x11)).setMem (spC V + 56#64) 2#64).setMem (spC V + 64#64) (spC V + 96#64)).setMem
      (spC V + 72#64) 1#64).setMem (spC V + 80#64) (V.R0 .x14)).setMem (spC V + 88#64) (V.R0 .x15) := ⟨_, rfl⟩
  rw [← hM1]
  have s48 := slC_toNat hO (o := 48) (by omega)
  have s56 := slC_toNat hO (o := 56) (by omega)
  have s64 := slC_toNat hO (o := 64) (by omega)
  have s72 := slC_toNat hO (o := 72) (by omega)
  have s80 := slC_toNat hO (o := 80) (by omega)
  have s88 := slC_toNat hO (o := 88) (by omega)
  have s96 := slC_toNat hO (o := 96) (by omega)
  have s104 := slC_toNat hO (o := 104) (by omega)
  have s112 := slC_toNat hO (o := 112) (by omega)
  have kst : ∀ a : Word, ¬((spC V).toNat + 0x30 ≤ a.toNat ∧ a.toNat < (spC V).toNat + 0x78) →
      M1.getMem a = M.getMem a := fun a ha => by
    rw [hM1]
    simp (disch := (apply Tactic.ne_of_toNat; simp only [s48, s56, s64, s72, s80, s88, s96, s104, s112]; omega))
      only [MachineState.getMem_setMem_ne]
  have vst : M1.getMem (spC V + 48#64) = V.R0 .x11 ∧ M1.getMem (spC V + 56#64) = 2#64 ∧
      M1.getMem (spC V + 64#64) = spC V + 96#64 ∧ M1.getMem (spC V + 72#64) = 1#64 ∧
      M1.getMem (spC V + 80#64) = V.R0 .x14 ∧ M1.getMem (spC V + 88#64) = V.R0 .x15 ∧
      M1.getMem (spC V + 96#64) = V.m0.getMem (V.R0 .x12) ∧
      M1.getMem (spC V + 104#64) = V.m0.getMem (V.R0 .x12 + 8#64) ∧
      M1.getMem (spC V + 112#64) = V.m0.getMem (V.R0 .x12 + 16#64) := by
    rw [hM1]
    simp (disch := (apply Tactic.ne_of_toNat; simp only [s48, s56, s64, s72, s80, s88, s96, s104, s112]; omega))
      only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq, and_self]
  obtain ⟨v48, v56, v64, v72, v80, v88, v96, v104, v112⟩ := vst
  have hcode1 : M1.code = M.code := by rw [hM1]; simp only [MachineState.code_setMem]
  have hheap : ∀ y : Word, y.toNat < 0x78000000 → M1.getMem y = V.m0.getMem y := fun y hy =>
    (kst y (by omega)).trans (hM y (by have := hO.toImg.slim; omega))
  have hcl : ∀ b ∈ A.cbs, b ∈ V.live := fun b hb =>
    hO.toImg.own_sub b (by rw [hown]; exact List.mem_append_right _ hb)
  have hc1 : FormAtH M1 (spC V + BitVec.ofNat 64 96) A.counter A.cbs := by
    refine Layout.formAtH_move hf12 v96 ?_ ?_ fun y ⟨b, hb, hm⟩ => hheap y ?_
    · rw [show spC V + BitVec.ofNat 64 96 + 8#64 = spC V + 104#64 by rw [BitVec.add_assoc]; rfl, v104]
    · rw [show spC V + BitVec.ofNat 64 96 + 16#64 = spC V + 112#64 by rw [BitVec.add_assoc]; rfl, v112]
    · have := hO.toImg.live_heap (hcl b hb); simp only [Hole.Mem, Hole.stop] at hm this; omega
  have hB1 : ∀ r' : Reg → Word, r' .x2 = spC V → KS V r' → Cut V A.cbs 0 V.own r' M1 g V.live := fun _ h2 hks =>
    hB.store hO (fun a ha => kst a (by omega)) hcode1 h2 hks
  have hlvo : ∀ b ∈ V.live, b ∉ V.own → b ∈ V.live := fun b hb _ => hb
  have hc0 : SrcH V.live V.own V.top (V.R0 .x11).toNat (24 * A.pre.length) := by
    rw [hl2]; exact .inr hh11
  have hc2 : SrcH V.live V.own V.top (V.R0 .x14).toNat (24 * A.suffix.length) := hh14
  have hflat : [A.pre, [A.counter], A.suffix].flatten = A.pre ++ [A.counter] ++ A.suffix := by simp
  refine concat_callC hO (ss := [A.pre, [A.counter], A.suffix]) (D := 0) (B := V.own) (M := M1) (g := g)
    (lv := V.live) (P := PK V A) (by simp only [PK, countedP]; omega) hO.hstop (hB1 _ h2 hks)
    (fun b hb _ => hb) (by body_at) (callee_site hL.concat hL.s0 h1) (o := 0)
    (by omega) (by omega) (h10.trans (BitVec.add_zero _).symm)
    h11 rfl
    (hss3 (by rw [v56, hl2]) (by rw [v72]; rfl) (by rw [v88, h15s])
      (by rw [v48]; exact srcH_cut hO hlvo hc0)
      (by rw [v64, s96]; exact .inr ⟨by have := hO.al; omega, .inl ⟨by omega, by
        simp only [List.length_singleton]; omega⟩⟩)
      (by rw [v80]; exact srcH_cut hO hlvo hc2)
      ⟨_, by rw [v48]; exact sliceC_keep hO (hB1 r hB.hsp hB.ks) hc0 hs11 hp11, fun b hb => (hp11 b hb).1⟩
      ⟨A.cbs ++ [], by rw [v64]; exact FormSliceAtH.cons hc1 FormSliceAtH.nil (by simp only [List.length_nil]; omega),
        fun b hb => hcl b (by simpa using hb)⟩
      ⟨_, by rw [v80]; exact sliceC_keep hO (hB1 r hB.hsp hB.ks) hc2 hs14 hp14, fun b hb => (hp14 b hb).1⟩)
    fun r2 M2 g2 lv2 e1b hC2 hF2 habi hK hfr hperm => ?_
  obtain ⟨-, a8, a9, a18, a19, a20, -⟩ := habi
  rw [h8] at a8
  rw [h9] at a9
  rw [h18] at a18
  rw [h19] at a19
  rw [h20] at a20
  rw [hflat] at hF2
  have he1 := slotV_of hF2
  refine drop1 hO (B1 := flushesBufs V.m0 (V.R0 .x10).toNat ++ e1b) hC2 ?_
    (fun b hb _ => hperm.symm.subset (List.mem_append_right _ hb)) (formC_kp hc1 hK (by omega) (by omega) hcl)
    a8 a9 a18 a19 a20 fun r3 M3 g3 lv3 hC3 hlv3 hkp hab b8 b9 b18 b19 b20 b23 =>
      at150 hO hC3 (List.Perm.refl _) hlv3 (by simp only [PK, countedP, pairP]; omega) b8 b9 b18 b19 b20 b23
        (slotV_drop hO he1 (by omega) hab hkp fun b hb => hC3.memB (List.mem_append_right _ hb))
  rw [hown, List.perm_iff_count]
  intro x
  simp only [List.count_append]
  omega


set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **After the saves** (label 12): the arguments moved, `counter`'s header copied, the slices stored, the first
`concat` into `sp`, `counter`'s drop, then `at150`. -/
theorem at24 (hO : Ok V L nK nD nC nG A) {r : Reg → Word} {M : MachineState} {g : LHeap}
    (hB : Cut V A.cbs 0 V.own r M g V.live)
    (hM : ∀ a : Word, ¬(V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.top.toNat) → M.getMem a = V.m0.getMem a)
    (h10 : r .x10 = V.R0 .x10) (h11 : r .x11 = V.R0 .x11) (h12 : r .x12 = V.R0 .x12) (h13 : r .x13 = V.R0 .x13)
    (h14 : r .x14 = V.R0 .x14) (h15 : r .x15 = V.R0 .x15) : At V 24 r M := by
  have hp := hO.hp
  have hL := hO.hL
  have hf0 := hO.fr
  have hh12 := hO.pre.2.2.2.2.2.2.2.1
  rw [hO.hsp] at hh12
  obtain ⟨e0, o0, w0⟩ := hdrH_word hO hh12 (k := 0) (by decide)
  obtain ⟨e8, o8, w8⟩ := hdrH_word hO hh12 (k := 8) (by decide)
  obtain ⟨e16, o16, w16⟩ := hdrH_word hO hh12 (k := 16) (by decide)
  rw [BitVec.add_zero] at e0 o0 w0
  have hR := And.intro hB.hsp (And.intro h10 (And.intro h11 (And.intro h12 (And.intro h13 (And.intro h14 h15)))))
  unfold At
  rv_introT hR
  rv_symTH hp stop [71]
  all_goals try with_reducible first
    | exact slC_win hO (by omega) | exact slC_al hO (by omega) (by omega) | exact w0 | exact w8 | exact w16
  all_goals try with_reducible
    exact hO.win.noCodeAt_of_code (by simp only [MachineState.code_setMem, hB.code]) (slC_win hO (by omega)) (by decide)
  exact call71 hO hB hM rfl rfl hB.ks rfl rfl rfl rfl rfl rfl rfl

/-- A save's slot below the entry's top is in the stack window. -/
theorem wtopC (hO : Ok V L nK nD nC nG A) {c : Word} (h1 : 18446744073709551408 ≤ c.toNat)
    (h2 : c.toNat ≤ 18446744073709551608) : inWindow (V.top + c) 8 = true := by
  have hf := hO.fr
  have e : (V.top + c).toNat = V.top.toNat - (2 ^ 64 - c.toNat) := toNat_neg (by omega) (by omega)
  exact inWindow_iff.2 (.inr ⟨by rw [e]; omega, by rw [e]; omega⟩)

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **At the entry** (label 0): the saves (`cut_entry`), then `at24`. -/
theorem at0 (hO : Ok V L nK nD nC nG A) : At V 0 V.R0 V.m0 := by
  have hp := hO.hp
  have hf0 := hO.fr
  have hR := And.intro hO.hsp hO.hra
  unfold At
  rv_introT hR
  rv_symTH hp stop [24]
  all_goals try with_reducible
    exact hO.win.noCodeAt_of_code (by simp only [MachineState.code_setMem]) (wtopC hO (by decide) (by decide))
      (by decide)
  refine (cut_entry hO ?_ ?_).elim fun g ⟨hC, hM⟩ => at24 hO hC hM rfl rfl rfl rfl rfl rfl
  · rfl
  · exact ⟨rfl, rfl⟩

end Rv64mc.ProofF.Layout.Counted
