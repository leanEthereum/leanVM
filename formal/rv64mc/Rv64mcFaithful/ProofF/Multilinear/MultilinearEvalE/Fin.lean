/-
  Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.Fin

  **`multilinear_eval::<E>`'s result** (labels 967 to 979), `FinGoal`: `Ok(cur[0])` at the slot, then the copy freed
  (`deallocate`, then `used -= size`), to the epilogue with the entry's blocks in use.

  ## Main results

  * `fin`
-/

import Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalE.Common
import Rv64mcFaithful.ProofF.Shared.Lemmas.Free

namespace Rv64mc.ProofF.Multilinear.MultilinearEvalE

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (EListAtH ESliceH)
open Rv64mc.ProofF.Alloc.Hyps (DeallocW DeallocPost)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Multilinear.MultilinearEvalE.Link}
  {nN nM need : Nat}

/-- `free_site` with the call's frame and post first, so that they fix the call's registers. -/
theorem free_site' {env : EnvH} (hae : env.alloc = AllocEnv.image) {M m1 : MachineState} {h : LHeap}
    {regsC r1 : Reg → Word} (hf : ∀ a, ¬ DeallocW env h.list regsC M a → m1.getMem a = M.getMem a)
    (hpost : DeallocPost h.list regsC M r1 m1) {live own : List Hole} {m0 : MachineState} {lv : List Hole}
    {b : Hole} {rem fin : List Hole} {sp top : Word} (hC2 : regsC .x2 = sp)
    (hsl : env.stackLimit.toNat ≤ sp.toNat) (hsp : sp.toNat ≤ top.toNat)
    (hat : AllocAt env.alloc M h lv) (hn : (b :: rem).Nodup) (hin : ∀ c ∈ b :: rem, c ∈ lv ∧ c ∈ own)
    (hd : lv.diff (b :: rem) = fin) (hlo : ∀ c ∈ live, c ∉ own → c ∈ lv)
    (hkp : ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = m0.getMem a)
    (h10 : regsC .x10 = 0xa0002010#64) (h11 : (regsC .x11).toNat = b.addr)
    (h13 : alignSize (regsC .x13).toNat = b.size) (hS1 : env.Static m1) (hc1 : m1.code = M.code) :
    HS env live own m0 (m1.setMem allocA (m1.getMem allocA - r1 .x11)) rem fin ∧
      FrameW (Wr env top live own) M (m1.setMem allocA (m1.getMem allocA - r1 .x11)) ∧
      (∀ a : Word, sp ≤ a → (m1.setMem allocA (m1.getMem allocA - r1 .x11)).getMem a = M.getMem a) ∧
      env.Static (m1.setMem allocA (m1.getMem allocA - r1 .x11)) ∧
      (m1.setMem allocA (m1.getMem allocA - r1 .x11)).code = M.code :=
  free_site hae hC2 hsl hsp hat hn hin hd hlo hkp h10 h11 h13 hf hpost hS1 hc1

set_option rv_sym.heap true in
/-- **The result**: `Ok(cur[0])` at the slot, the copy freed, the epilogue. -/
theorem fin : FinGoal env p i L nN nM need := by
  intro X Q ret rest r M he F hE hF kR
  obtain ⟨hFr, hIn, hSz, bO, hOb, ⟨g, hA⟩, h8, h9, h11, h18, h30, hel⟩ := hF
  have hcode := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h2 := hFr.1
  have hp := F.hp
  have hL := F.hL
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have htop : 0x260 ≤ X.top.toNat := top_ge F
  have hal : X.top.toNat % 16 = 0 := F.al
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hroom := F.roomD
  rw [← he] at hroom
  have hae : X.env.alloc = AllocEnv.image := he ▸ F.hae
  have hD : DeallocSpecTC X.env p L.deallocate.idx 80 := he ▸ F.hD
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env hwin
  have hs := sp_toNat (X := X) htop
  -- the copy
  obtain ⟨o1, o2, -, o4, o5, o6⟩ := hOb
  simp only [GenF.Layouts.E.byteSize] at o6
  have hpw : (pw bO).toNat = bO.addr := by unfold pw; rw [BitVec.toNat_ofNat]; omega
  have hlen : (curAt X.mle X.pt X.n).length = 1 := by rw [curAt_length hSz le_rfl, Nat.sub_self, Nat.pow_zero]
  have he0 := hel.2 0 (by rw [List.length_map, hlen]; omega)
  simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize, Nat.mul_zero, List.getElem_map,
    BitVec.add_zero] at he0
  have ht1 : 1 ≤ X.t := by rw [hSz.2]; exact Nat.one_le_two_pow
  -- the slot
  obtain ⟨hs8, hs1, hs24, hsl⟩ := slot_at hE hA fun b hb => List.mem_cons_of_mem _ hb
  have hsw := inWindow_iff.1 hs1
  set a := X.regs .x10 with ha
  have e8 : (a + 8#64).toNat = a.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (a + 16#64).toNat = a.toNat + 16 := toNat_add_ofNat (by omega)
  let Ws : Word → Prop := fun y => a.toNat ≤ y.toNat ∧ y.toNat < a.toNat + 24
  have hf1 : FrameW Ws M (((M.setMem a 0#64).setMem (a + 8#64) (M.getMem (pw bO))).setMem (a + 16#64)
      (M.getMem (pw bO + 8#64))) := by
    refine (((FrameW.refl _ _).setMem ?_).setMem ?_).setMem ?_ <;> simp only [Ws, e8, e16] <;> omega
  have hfr1 : ∀ o, o < 0x260 → ¬ Ws (X.at_ o) := fun o ho h => by
    have h' : a.toNat ≤ (X.at_ o).toNat ∧ (X.at_ o).toNat < a.toNat + 24 := h
    have := hsl _ h'.1 h'.2
    simp only [Ctx.at_] at h' this
    rw [fr_toNat htop ho] at h' this
    rcases this with h' | h' <;> omega
  have hA1 := Rv64mc.ProofF.Heap.allocAt_keep' hA hf1 fun y hy => by
    rcases hsl y hy.1 hy.2 with h' | ⟨h1, h3, b, hb, hm⟩
    · refine ⟨by omega, fun c hc hm => ?_⟩
      have hc1 := hA.1.2.2.1.hole c hc
      have hc2 : g.list.top = X.env.alloc.top := hA.1.2.1
      simp only [Hole.Mem, Hole.stop] at hm hc1
      omega
    · refine ⟨by omega, fun c hc hm' => ?_⟩
      exact (hA.1.2.2.1.hole_live hc (List.mem_cons_of_mem _ hb)).not_mem hm' hm
  have hsa : X.top.toNat ≤ a.toNat ∨ a.toNat + 24 ≤ X.sp.toNat := by
    rcases hsl a le_rfl (by omega) with h | ⟨-, h3, -⟩
    · exact .inl h
    · rcases hsl (a + 16#64) (by omega) (by omega) with h' | ⟨-, h3', -⟩ <;> omega
  have h13 : alignSize (BitVec.ofNat 64 (16 * X.t)).toNat = bO.size := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), o1]; rfl
  have h30s : M.getMem (X.sp + 48#64) = 0xa0002010#64 := h30
  unfold AtO at kR ⊢
  have hR := And.intro h2 (And.intro h8 (And.intro h9 (And.intro h11 h18)))
  rv_introT hR
  rv_symTH hp stop [1960] with [hL, hroom] using [free_contract hae hD g (bO :: X.live) bO]
  · rw [inWindow_iff, hpw]; omega
  · rw [hpw]; omega
  · rw [inWindow_iff, toNat_add_ofNat (by omega), hpw]; omega
  · rw [toNat_add_ofNat (by omega), hpw]; omega
  · rcases hsl a le_rfl (by omega) with h | ⟨h1, h3, -⟩ <;> omega
  · rcases hsl (a + 8#64) (by omega) (by omega) with h | ⟨h1, h3, -⟩ <;> omega
  · rcases hsl (a + 16#64) (by omega) (by omega) with h | ⟨h1, h3, -⟩ <;> omega
  · refine freePre_intro hA1 List.mem_cons_self ?_ ?_ ?_ ?_
    · exact h30s
    · exact hpw
    · rfl
    · exact h13
  · -- the epilogue
    have hcd1 : (((M.setMem a 0#64).setMem (a + 8#64) (M.getMem (pw bO))).setMem (a + 16#64)
        (M.getMem (pw bO + 8#64))).code = X.m.code := by simp only [MachineState.code_setMem]; exact hcode
    obtain ⟨hHS, hW2, hab, hst2, hcd2⟩ := free_site' hae hret1_14 hret1_16 (live := X.live) (own := [bO])
      (sp := X.sp) (top := X.top) rfl (by rw [hs]; omega) (by rw [hs]; omega) hA1 (List.nodup_singleton bO)
      (fun c hc => ⟨List.mem_singleton.1 hc ▸ List.mem_cons_self, hc⟩)
      (by simp [List.diff_cons] : (bO :: X.live).diff [bO] = X.live) (fun c hc _ => List.mem_cons_of_mem _ hc)
      (fun _ _ _ _ => rfl) h30s hpw h13 hret1_15 hret1_17
    obtain ⟨h', lv, hat2, -, -, hd2, -, -⟩ := hHS
    rw [List.diff_nil] at hd2
    subst hd2
    have hown : ∀ b ∈ X.live, b ∉ [bO] := fun b hb e => o2 (List.mem_singleton.1 e ▸ hb)
    let W : Word → Prop := fun y => Ws y ∨ Shared.Wr X.env X.top X.live [bO] y
    have hf12 : FrameW W M _ := fun y hy => (hW2 y fun h => hy (.inr h)).trans (hf1 y fun h => hy (.inl h))
    have hW : ∀ y, W y → X.Wr y := fun y hy => by
      unfold Ctx.Wr HeapW
      rw [hE.x2]
      rcases hy with h | h
      · exact .inr (.inl h)
      · unfold Shared.Wr MayWriteH at h
        rcases h with h | h | h | ⟨h1, h3, h4⟩
        · exact .inl h
        · exact h.elim
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr ⟨h1, h3, fun ⟨b, hb, _, hm⟩ => h4 ⟨b, hb, hown b hb, hm⟩⟩))
    have hkS : ∀ y, a.toNat ≤ y.toNat → y.toNat < a.toNat + 24 → ¬ Shared.Wr X.env X.top X.live [bO] y :=
      fun y h1 h3 => slot_not_wr hwin (by omega) hown (hsl y h1 h3)
    have ne8 : a ≠ a + 8#64 := fun e => by have := congrArg BitVec.toNat e; omega
    have ne16 : a ≠ a + 16#64 := fun e => by have := congrArg BitVec.toNat e; omega
    have ne816 : a + 8#64 ≠ a + 16#64 := fun e => by have := congrArg BitVec.toNat e; omega
    refine kR _ _ ⟨Fr.keep hFr hf12 hW (fun o h1 h3 => ?_) rfl hst2 (hcd2.trans hcd1), In.keep hE hIn hf12 hW, ?_,
      fun h => by rw [mle_full hSz] at h; exact absurd h (Option.some_ne_none _), h', hat2⟩
    · rw [hab _ (by rw [BitVec.le_def, Ctx.at_, fr_toNat htop (by omega)]; omega)]
      exact hf1 _ (hfr1 o (by omega))
    · rw [mle_full hSz, List.getD_eq_getElem _ _ (by rw [hlen]; omega), ← ha]
      refine ⟨?_, ?_, ?_⟩
      · rw [hW2 _ (hkS a le_rfl (by omega)), MachineState.getMem_setMem_ne ne16,
          MachineState.getMem_setMem_ne ne8, MachineState.getMem_setMem_eq]
      · simp only [GenF.Layouts.ResultE.Ok.f0]
        rw [hW2 (a + 8#64) (hkS _ (by omega) (by omega)), MachineState.getMem_setMem_ne ne816,
          MachineState.getMem_setMem_eq]
        exact he0.1
      · simp only [GenF.Layouts.ResultE.Ok.f0]
        rw [hW2 (a + 16#64) (hkS _ (by omega) (by omega)), MachineState.getMem_setMem_eq]
        exact he0.2

end Rv64mc.ProofF.Multilinear.MultilinearEvalE

/-- info: 'Rv64mc.ProofF.Multilinear.MultilinearEvalE.fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Multilinear.MultilinearEvalE.fin
