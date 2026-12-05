/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideDrop

  **Part B36's monomials' loop** (wave B2), labels 3285 to 3298: each term's monomial freed where its capacity is
  not zero (the cursor `x9` the term's address plus 8, `x19` the end); to label 3299 with the terms' buffer alone left
  to free. The product's registers (`PR`) are kept. The terms' buffer and the rest of the drop are `SideBuf`'s.

  ## Main results

  * `Vx.b36_loop`: the monomials' loop, from label 3287 to 3299
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideEv

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.Blk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.VerifyBusBalance
open Rv64mc.ProofF.Bus.VerifyBusBalance.Bf (Core)
open Rv64mc.ProofF.Auto (AllocAtS free_hi)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- **The terms' buffer's words kept** by a memory agreeing on the blocks `lv`, the buffer among them. -/
theorem buf_keep {R0 : Reg → Word} {lv : List Hole} {wr : Nat → Prop} {M M' : MachineState} {P : Word} {capF : Nat}
    {buf : List Hole} (hB : BufH P (40 * capF) buf) (hb : ∀ x ∈ buf, x ∈ lv) (ag : Agr R0 lv wr M M') :
    ∀ y : Word, P.toNat ≤ y.toNat → y.toNat < P.toNat + 40 * capF → M'.getMem y = M.getMem y := by
  intro y h1 h2
  rcases hB with ⟨h0, -⟩ | ⟨-, x, rfl, hx1, hx2⟩
  · omega
  · have := le_alignSize (40 * capF)
    exact ag.2 x (hb x (List.mem_singleton_self _)) y (by omega) (by simp only [Hole.stop]; omega)

/-- The cursor one term on. -/
theorem cur_succ (P : Word) (j : Nat) :
    P + 8#64 + BitVec.ofNat 64 (40 * j) + 40#64 = P + 8#64 + BitVec.ofNat 64 (40 * (j + 1)) := by
  rw [show 40 * (j + 1) = 40 * j + 40 by omega, BitVec.ofNat_add, BitVec.add_assoc]

/-- The term's capacity word, eight bytes below the cursor. -/
theorem cur_cap (P : Word) (j : Nat) :
    P + 8#64 + BitVec.ofNat 64 (40 * j) + 18446744073709551608#64 = P + BitVec.ofNat 64 (40 * j) := by
  rw [BitVec.add_assoc P, BitVec.add_comm 8#64, ← BitVec.add_assoc, BitVec.add_assoc (P + _),
    show (8#64 + 18446744073709551608#64 : Word) = 0#64 from rfl, BitVec.add_zero]

/-- The term's buffer word, at the cursor. -/
theorem cur_ptr (P : Word) (j : Nat) : P + 8#64 + BitVec.ofNat 64 (40 * j) = P + BitVec.ofNat 64 (40 * j) + 8#64 := by
  rw [BitVec.add_assoc, BitVec.add_comm 8#64, ← BitVec.add_assoc]

/-- The cursor reaches the end exactly at the last term. -/
theorem cur_end {P : Word} {j n : Nat} (hn : 40 * n < 2 ^ 64) (hj : j < n) :
    P + 8#64 + BitVec.ofNat 64 (40 * (j + 1)) = P + 8#64 + BitVec.ofNat 64 (40 * n) ↔ j + 1 = n := by
  constructor
  · intro h
    have h'' := congrArg BitVec.toNat ((BitVec.add_right_inj _).1 h)
    have h1 : 40 * (j + 1) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 40 hj) hn
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hn] at h''
    exact Nat.eq_of_mul_eq_mul_left (by decide) h''
  · intro h; rw [h]

set_option maxHeartbeats 215000 in -- three executor runs: the step, the skipped and the freed monomial
set_option maxRecDepth 16384 in
set_option rv_sym.heap true in
/-- **The monomials' loop** (labels 3285 to 3298, entered at 3287 with the cursor at term `j0`): each monomial's
buffer freed where its capacity is not zero; to label 3299 with the terms' buffer alone left to free, the frame
words and `PR` kept. -/
theorem Vx.b36_loop (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hnD : 0x5d0 + nD ≤ need)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {ts : List E} {S : SideVals} {fj : List (List Form)} {caps : List (List Nat)}
    {Xb : Nat} {a c : Word × Word} {pr : E} {M1 : MachineState} {P : Word} {capF : Nat} {buf : List Hole}
    {ebs : List (List Hole)}
    (hT : ∀ q (hq : q < ebs.length), ∃ cq w, M1.getMem (P + BitVec.ofNat 64 (40 * q)) = BitVec.ofNat 64 cq ∧
      M1.getMem (P + BitVec.ofNat 64 (40 * q) + 8#64) = w ∧ cq < 2 ^ 64 ∧ w.toNat + 8 * cq < 2 ^ 64 ∧
      BufH w (8 * cq) ebs[q])
    (hB : BufH P (40 * capF) buf) (hcap : ebs.length ≤ capF) (hPc : P.toNat + 40 * capF < 2 ^ 64)
    (hk3 : k < 3) (htv : B.mid.tv.length ≤ 3) (hsl : B.slot.length ≤ 4) (hc1 : caps.length ≤ fj.length)
    (hc2 : ∀ i (hi : i < caps.length) (hi' : i < fj.length), caps[i].length ≤ fj[i].length)
    (hk : ∀ live' regs' M', Core env l bs live0 R0 m0 τ0 live' regs' M' bc bL wb bp bm bk bb bfs bfm bt buf B tb fp0 fp1
        k ts S fj caps Xb →
      (∀ c, c < 0x5d0 → M'.getMem (spOf R0 + BitVec.ofNat 64 c) = M1.getMem (spOf R0 + BitVec.ofNat 64 c)) →
      regs' .x23 = P → PR a c pr regs' → Run p i Q ret top rest m0 6598 regs' M') :
    ∀ d j0 live' regs' M', ebs.length - j0 = d → j0 < ebs.length →
      Core env l bs live0 R0 m0 τ0 live' regs' M' bc bL wb bp bm bk bb bfs bfm bt (buf ++ (ebs.drop j0).flatten) B tb
        fp0 fp1 k ts S fj caps Xb →
      (∀ c, c < 0x5d0 → M'.getMem (spOf R0 + BitVec.ofNat 64 c) = M1.getMem (spOf R0 + BitVec.ofNat 64 c)) →
      (∀ y : Word, P.toNat ≤ y.toNat → y.toNat < P.toNat + 40 * capF → M'.getMem y = M1.getMem y) →
      regs' .x9 = P + 8#64 + BitVec.ofNat 64 (40 * j0) → regs' .x19 = P + 8#64 + BitVec.ofNat 64 (40 * ebs.length) →
      regs' .x23 = P → PR a c pr regs' → Run p i Q ret top rest m0 6574 regs' M' := by
  intro d
  refine Nat.strong_induction_on d ?_
  intro d ih j0 live' regs' M' hd hj hC fw bw r9 r19 r23 hPR hcd
  have hp := V.hp
  have hL := V.hL
  have hs := V.sp_toNat
  have hlim := V.lim
  have hae := V.hae
  have hw : WindowsH env top M' := V.win.after hcd
  have hlay := env.layout
  have hao := env.alloc_ok.2.2.1
  obtain ⟨i1, -⟩ := imgFacts hae
  have hAW : allocW env = 0xa0002008#64 := by simp [allocW, i1]
  have hAW8 : allocW env + 8#64 = 0xa0002010#64 := by rw [hAW]; rfl
  have hn40 : 40 * ebs.length < 2 ^ 64 := by omega
  -- label 3285: the cursor one term on, then the end test
  have next : ∀ live'' regs'' M'', Core env l bs live0 R0 m0 τ0 live'' regs'' M'' bc bL wb bp bm bk bb bfs bfm bt
        (buf ++ (ebs.drop (j0 + 1)).flatten) B tb fp0 fp1 k ts S fj caps Xb →
      (∀ c, c < 0x5d0 → M''.getMem (spOf R0 + BitVec.ofNat 64 c) = M1.getMem (spOf R0 + BitVec.ofNat 64 c)) →
      (∀ y : Word, P.toNat ≤ y.toNat → y.toNat < P.toNat + 40 * capF → M''.getMem y = M1.getMem y) →
      regs'' .x9 = P + 8#64 + BitVec.ofNat 64 (40 * j0) →
      regs'' .x19 = P + 8#64 + BitVec.ofNat 64 (40 * ebs.length) → regs'' .x23 = P → PR a c pr regs'' →
      Run p i Q ret top rest m0 6570 regs'' M'' := by
    intro live'' regs'' M'' hC'' fw'' bw'' q9 q19 q23 qPR hcd''
    have hR : regs'' .x9 = P + 8#64 + BitVec.ofNat 64 (40 * j0) ∧
        regs'' .x19 = P + 8#64 + BitVec.ofNat 64 (40 * ebs.length) := ⟨q9, q19⟩
    rv_introT hR
    rv_symTH hp stop [6574, 6598] with [hL]
    · rw [cur_succ, cur_end hn40 hj] at hc
      have hX : buf ++ (ebs.drop (j0 + 1)).flatten = buf := by rw [hc, List.drop_length]; simp
      rw [hX] at hC''
      exact hk _ _ _ (core_regs hC'' (Tactic.rf_get_x2 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)) fw''
        ((Tactic.rf_get_x23 ..).trans q23) (qPR.congr (Tactic.rf_get_x8 ..) (Tactic.rf_get_x25 ..)
        (Tactic.rf_get_x18 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x22 ..)
        (Tactic.rf_get_x20 ..)) hcd''
    · rw [cur_succ, cur_end hn40 hj] at hc
      exact ih (d - 1) (by omega) (j0 + 1) _ _ _ (by omega) (by omega)
        (core_regs hC'' (Tactic.rf_get_x2 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)) fw'' bw''
        ((Tactic.rf_get_x9 ..).trans (cur_succ P j0)) (Tactic.rf_get_x19 ..) ((Tactic.rf_get_x23 ..).trans q23)
        (qPR.congr (Tactic.rf_get_x8 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x21 ..)
        (Tactic.rf_get_x24 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x20 ..)) hcd''
  obtain ⟨cq, w, h0, h8, hcq, hw8, hBq⟩ := hT j0 hj
  have hin : P.toNat + 40 * j0 + 40 ≤ P.toNat + 40 * capF := by omega
  have hP40 : (P + BitVec.ofNat 64 (40 * j0)).toNat = P.toNat + 40 * j0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hP48 : (P + BitVec.ofNat 64 (40 * j0) + 8#64).toNat = P.toNat + 40 * j0 + 8 := by
    rw [BitVec.toNat_add, hP40]; simp only [BitVec.toNat_ofNat]; omega
  have m0' : M'.getMem (P + 8#64 + BitVec.ofNat 64 (40 * j0) + 18446744073709551608#64) = BitVec.ofNat 64 cq := by
    rw [cur_cap, bw _ (by omega) (by omega), h0]
  have m8' : M'.getMem (P + 8#64 + BitVec.ofNat 64 (40 * j0)) = w := by
    rw [cur_ptr, bw _ (by omega) (by omega), h8]
  -- the buffer is a block in use, in the heap, 8-aligned
  have hbuf0 : buf = [⟨P.toNat, alignSize (40 * capF)⟩] := by
    rcases hB with ⟨h0', -⟩ | ⟨-, x, rfl, hx1, hx2⟩
    · omega
    · cases x; simp only at hx1 hx2; rw [hx1, hx2]
  obtain ⟨τ0', ⟨g0, hA0, -, -⟩, -⟩ := hC.budget
  have hbl : (⟨P.toNat, alignSize (40 * capF)⟩ : Hole) ∈ live' :=
    hC.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (by
      rw [hbuf0]; exact List.mem_singleton_self _))))
  obtain ⟨c1, c2, c3⟩ := allocAt_block hA0 hbl
  dsimp only at c1 c2 c3
  have hal := le_alignSize (40 * capF)
  have hR : regs' .x2 = top + 18446744073709550128#64 ∧ regs' .x26 = 0xa0002008#64 ∧ regs' .x27 = 0xa0002010#64 ∧
      regs' .x9 = P + 8#64 + BitVec.ofNat 64 (40 * j0) ∧ regs' .x19 = P + 8#64 + BitVec.ofNat 64 (40 * ebs.length) :=
    ⟨hC.fr.sp.trans V.sp_eq, hC.sd.alloc.1.trans hAW, hC.sd.alloc.2.trans hAW8, r9, r19⟩
  have wc : inWindow (P + 8#64 + BitVec.ofNat 64 (40 * j0) + 18446744073709551608#64) 8 = true := by
    rw [cur_cap]; exact hw.heapObj (by rw [hP40]; have := hw.heap_ge; omega) (by rw [hP40]; omega)
  have ac : (P + 8#64 + BitVec.ofNat 64 (40 * j0) + 18446744073709551608#64).toNat % 8 = 0 := by
    rw [cur_cap, hP40]; omega
  have wp : inWindow (P + 8#64 + BitVec.ofNat 64 (40 * j0)) 8 = true := by
    rw [cur_ptr]; exact hw.heapObj (by rw [hP48]; have := hw.heap_ge; omega) (by rw [hP48]; omega)
  have ap : (P + 8#64 + BitVec.ofNat 64 (40 * j0)).toNat % 8 = 0 := by rw [cur_ptr, hP48]; omega
  have eD : (ebs.drop j0).flatten = ebs[j0] ++ (ebs.drop (j0 + 1)).flatten := by
    rw [List.drop_eq_getElem_cons hj, List.flatten_cons]
  by_cases hz : cq = 0
  · -- a monomial without a buffer: nothing to free
    subst hz
    have he : ebs[j0] = [] := BufH.zero (by simpa using hBq)
    rw [eD, he, List.nil_append] at hC
    rv_introT hR
    rv_symTH hp stop [6570] with [hL]
    all_goals try first | with_reducible exact wc | with_reducible exact wp | exact absurd m0' hc
    refine next _ _ _ (core_regs hC ((Tactic.rf_get_x2 ..).trans hR_1.symm) ((Tactic.rf_get_x26 ..).trans hR_2.symm)
      ((Tactic.rf_get_x27 ..).trans hR_3.symm)) fw bw (Tactic.rf_get_x9 ..) (Tactic.rf_get_x19 ..)
      ((Tactic.rf_get_x23 ..).trans r23) (hPR.congr (Tactic.rf_get_x8 ..) (Tactic.rf_get_x25 ..)
      (Tactic.rf_get_x18 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x22 ..)
      (Tactic.rf_get_x20 ..)) hcd
  · -- a monomial's buffer freed
    have hbq : ebs[j0] = [⟨w.toNat, alignSize (8 * cq)⟩] := by
      rcases hBq with ⟨h', -⟩ | ⟨-, x, hx, hx1, hx2⟩
      · omega
      · cases x; simp only at hx1 hx2; rw [hx, hx1, hx2]
    rw [eD, hbq, List.singleton_append] at hC
    have hC1 := core_perm hC (List.perm_middle (l₁ := buf) (l₂ := (ebs.drop (j0 + 1)).flatten)
      (a := (⟨w.toNat, alignSize (8 * cq)⟩ : Hole)))
    obtain ⟨τ, ⟨g, hA, -, hτg⟩, hτ⟩ := hC1.budget
    have hb : (⟨w.toNat, alignSize (8 * cq)⟩ : Hole) ∈ live' :=
      hC1.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..)))
    obtain ⟨l', hd, -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := hDe.site hae hb rfl hd (A := 0xa0002008#64) (by rw [i1]; rfl)
    have hA' := AllocAtS.intro hA
    have hsz : (BitVec.ofNat 64 cq <<< 3).toNat = 8 * cq := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcq]; omega
    have hne : BitVec.ofNat 64 cq ≠ 0#64 := fun e => hz (by
      have := congrArg BitVec.toNat e; rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcq] at this)
    rv_introT hR
    rv_symTH hp stop [6570] with [hL, hnD] using [hgD]
    all_goals try first
      | with_reducible exact wc | with_reducible exact wp | exact absurd (m0'.symm.trans hc) hne
    · exact V.static hC.fr.frame
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf_get_x13]
      rw [m0', hsz]
    have hwt := V.win.top_le
    have hst0 := env.stat_le_stack
    have hf1 : FrameW (StepW env (live'.erase ⟨w.toNat, alignSize (8 * cq)⟩) (spOf R0)) M' m1 := by
      rw [V.sp_eq]; exact hret1_14
    have hfA : FrameW (StepW env (live'.erase ⟨w.toNat, alignSize (8 * cq)⟩) (spOf R0)) M'
        (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) :=
      hf1.setMem (by
        rw [← hAW]
        exact StepW.static (by simp [allocW, i1]) (by
          have : 0 < env.alloc.statSize := by
            have := (env.alloc_fields.2.2.1 env.alloc.firstSizeOff (List.mem_cons_self ..)).2; omega
          simp [allocW, i1]; omega))
    have ag : Agr R0 (live'.erase ⟨w.toNat, alignSize (8 * cq)⟩) (fun _ => False) M'
        (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) :=
      Vx.blk_agr V hA (fun _ hx => List.erase_subset hx) (Nat.le_refl _) (hfA.mono fun x hx => .inl hx)
    have hE : (live'.erase ⟨w.toNat, alignSize (8 * cq)⟩).Perm (loopOwn bL wb bp bm bk bb bfs bfm bt k R0 M' ++
        (buf ++ (ebs.drop (j0 + 1)).flatten) ++ live0) := by
      have hP0 := hC1.perm.trans (by simpa only [List.append_assoc, List.cons_append] using
        (List.perm_middle (l₁ := loopOwn bL wb bp bm bk bb bfs bfm bt k R0 M')
          (l₂ := (buf ++ (ebs.drop (j0 + 1)).flatten) ++ live0) (a := (⟨w.toNat, alignSize (8 * cq)⟩ : Hole))))
      simpa using hP0.erase (⟨w.toNat, alignSize (8 * cq)⟩ : Hole)
    have hbin : ∀ x ∈ buf, x ∈ live'.erase ⟨w.toNat, alignSize (8 * cq)⟩ := fun x hx =>
      hE.symm.subset (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hx)))
    refine next _ _ _ (Vx.core_free V hC1 hA hτg hτ hd hf1 hAW.symm hret1_18 hk3 htv hsl hc1 hc2
      (by simp only [Tactic.rf_get_x2, V.sp_eq]) (by simp only [Tactic.rf_get_x26, hR_2])
      (by simp only [Tactic.rf_get_x27, hR_3])) (fun c hc => (Vx.free_kf V hf1 hAW.symm hc).trans (fw c hc))
      (fun y h1 h2 => (buf_keep hB hbin ag y h1 h2).trans (bw y h1 h2)) (Tactic.rf_get_x9 ..)
      (Tactic.rf_get_x19 ..) ((Tactic.rf_get_x23 ..).trans r23)
      (hPR.congr (Tactic.rf_get_x8 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x21 ..)
        (Tactic.rf_get_x24 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x20 ..))
      (MachineState.code_setMem.trans (hret1_19.trans hcd))

end Rv64mc.ProofF.Bus.VerifyBusBalance.Blk
