/-
  Rv64mcFaithful.ProofF.Transcript.Merkle.LeafE

  **An empty leaf's hash** (labels 279 to 303): `keccak_hash` of no byte inlined, `memset(sp + 0xc8, 0, 0x50)`,
  lane `0` the pad's first bit, `memset(sp + 0x58, 0, 0x70)`, lane `16` the pad's last, `keccak_f(sp + 0x50)`, its
  lanes `0` to `3` to `0x30 .. 0x48`; then the siblings' count tested (`lf_tail'`).

  ## Main results

  * `leaf_nil`
-/

import Rv64mcFaithful.ProofF.Transcript.Merkle.LeafT

namespace Rv64mc.ProofF.Transcript.Merkle

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.ProofF.Transcript.NextScalars (Cx)
open Rv64mc.GenF.Verifier.Transcript.Transcript.Merkle (Link tmpl)

variable {X : Ctx} {need : Nat}

/-- **The state from its lanes but `16`**, and the code's store of it. -/
theorem lane16_at {M : MachineState} {b : Word} {ws : List Word} (hw : b.toNat + 200 < 2 ^ 64) (hl : ws.length = 25)
    (h : ∀ i < 25, i ≠ 16 → M.getMem (b + BitVec.ofNat 64 (8 * i)) = ws.getD i 0) {a16 v16 : Word}
    (e16 : a16 = b + 128#64) (hv16 : ws.getD 16 0 = v16) : WordsAt (M.setMem a16 v16) b ws := by
  subst e16 hv16
  refine ⟨by omega, fun k hk => ?_⟩
  rw [← List.getD_eq_getElem _ 0 hk]
  rw [hl] at hk
  by_cases k16 : k = 16
  · subst k16; exact MachineState.getMem_setMem_eq
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
    rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)]; omega))]
  exact h k hk k16

set_option rv_sym.heap true in
-- Two calls to `memset`, one to `keccak_f`, and the loads and stores around them, each step through the executor.
set_option maxHeartbeats 660000 in
/-- **An empty leaf** (labels 279 to 305): to `Chk k` or `SibAt k 0`. -/
theorem leaf_nil {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (hms : MemsetGH X.env p L.memset.idx 0) (hkf : KeccakFC X.env p L.keccakF.idx 656)
    {Q : State rvIsa → Prop} {rest : List Frame} {k : Nat}
    (hS : ∀ R M, SibAt X k 0 R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 348, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    (hC : ∀ R M, Chk X k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 612, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hA : PathAt X k R M) (hl : (X.P k).leaf = []) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 558, X.regs .x1, X.top⟩ :: rest, R, M⟩ := by
  obtain ⟨hLp, hx18⟩ := hA
  obtain ⟨F, H, T, hPh, hFx, hCk, hR⟩ := id hLp
  obtain ⟨-, -, -, -, f28⟩ := hFx.norm
  have hW := O.win.after F.code
  have hroom := O.room'
  have hO := O.room
  have hng := O.need_ge
  have hal := O.align
  have hw := O.win.winFacts
  unfold WinFacts at hw
  have hx2 : R .x2 = X.top + 18446744073709551232#64 := F.2.2.1
  have hsp : (X.top + 18446744073709551232#64).toNat = X.top.toNat - 0x180 :=
    Rv64mc.ProofF.Heap.toNat_neg rfl (by omega)
  have e30 := top_add O (c := 18446744073709551280#64) (by decide)
  have e50 := top_add O (c := 18446744073709551312#64) (by decide)
  have e58 := top_add O (c := 18446744073709551320#64) (by decide)
  have e60 := top_add O (c := 18446744073709551328#64) (by decide)
  have e68 := top_add O (c := 18446744073709551336#64) (by decide)
  have ec8 := top_add O (c := 18446744073709551432#64) (by decide)
  have ed0 := top_add O (c := 18446744073709551440#64) (by decide)
  simp only [BitVec.toNat_ofNat] at e30 e50 e58 e60 e68 ec8 ed0
  have hwin : ∀ c : Word, 2 ^ 64 - 0x180 ≤ c.toNat → c.toNat ≤ 2 ^ 64 - 8 → inWindow (X.top + c) 8 = true :=
    fun c h1 h2 => O.win.stack (by rw [top_add O h1]; omega) (by rw [top_add O h1]; omega)
  have hal8 : ∀ c : Word, 2 ^ 64 - 0x180 ≤ c.toNat → c.toNat % 8 = 0 → (X.top + c).toNat % 8 = 0 :=
    fun c h1 h2 => by rw [top_add O h1]; omega
  rv_introT hx2
  rv_symTH hp stop [608] with [hL] using [hms, hkf st0]
  · exact F.static
  · show WordsAt _ (X.top + 18446744073709551312#64) st0
    rw [f28]
    have z1 : ∀ o, o % 8 = 0 → o + 8 ≤ 80 → m1.getMem (X.top + 18446744073709551432#64 + BitVec.ofNat 64 o) = 0#64 :=
      fun o h1 h2 => zero_words (n := 80) (by rw [ec8]; omega) (by rw [ec8]; omega)
        (fun t ht => by rw [hret1_16 t ht]; decide) h1 h2
    have z2 : ∀ o, o % 8 = 0 → o + 8 ≤ 112 → m2.getMem (X.top + 18446744073709551320#64 + BitVec.ofNat 64 o) = 0#64 :=
      fun o h1 h2 => zero_words (n := 112) (by rw [e58]; omega) (by rw [e58]; omega)
        (fun t ht => by rw [hret2_16 t ht]; decide) h1 h2
    have hst : ∀ i < 25, i ≠ 0 → i ≠ 16 → st0.getD i 0 = 0#64 := by decide
    refine lane16_at (by omega) rfl (fun j hj h16 => ?_) (by rw [BitVec.add_assoc]; rfl) rfl
    have ej : (X.top + 18446744073709551312#64 + BitVec.ofNat 64 (8 * j)).toNat = X.top.toNat - 0x130 + 8 * j := by
      rw [toNat_add_ofNat (by omega), e50]; omega
    rcases (by omega : j = 0 ∨ (1 ≤ j ∧ j ≤ 14) ∨ 15 ≤ j) with h | h | h
    · subst h
      rw [hret2_14 _ (by simp only [StackW, ej, hsp, e58, BitVec.toNat_ofNat]; omega)]
      simp only [Nat.mul_zero, BitVec.add_zero, MachineState.getMem_setMem_eq]
      rfl
    · rw [hst j hj (by omega) h16,
        show X.top + 18446744073709551312#64 + BitVec.ofNat 64 (8 * j) =
          X.top + 18446744073709551320#64 + BitVec.ofNat 64 (8 * j - 8) from BitVec.eq_of_toNat_eq (by
          rw [ej, toNat_add_ofNat (by omega), e58]; omega)]
      exact z2 _ (by omega) (by omega)
    · rw [hst j hj (by omega) h16, hret2_14 _ (by simp only [StackW, ej, hsp, e58, BitVec.toNat_ofNat]; omega),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ej, e50]; omega)),
        show X.top + 18446744073709551312#64 + BitVec.ofNat 64 (8 * j) =
          X.top + 18446744073709551432#64 + BitVec.ofNat 64 (8 * j - 120) from BitVec.eq_of_toNat_eq (by
          rw [ej, toNat_add_ofNat (by omega), ec8]; omega)]
      exact z1 _ (by omega) (by omega)
  · exact hwin _ (by decide) (by decide)
  · exact hal8 _ (by decide) (by decide)
  · exact hwin _ (by decide) (by decide)
  · exact hal8 _ (by decide) (by decide)
  · exact hwin _ (by decide) (by decide)
  · exact hal8 _ (by decide) (by decide)
  all_goals have hW3 : WindowsH X.env X.top m3 := O.win.after (by
    simp only [hret3_17, MachineState.code_setMem, hret2_18, hret1_18, F.code])
  · exact hwin _ (by decide) (by decide)
  · exact hal8 _ (by decide) (by decide)
  · exact hW3.noCodeAt (hwin _ (by decide) (by decide)) (by decide)
  · exact hwin _ (by decide) (by decide)
  · exact hal8 _ (by decide) (by decide)
  · exact hW3.noCodeAt (hwin _ (by decide) (by decide)) (by decide)
  · exact hwin _ (by decide) (by decide)
  · exact hal8 _ (by decide) (by decide)
  · exact hW3.noCodeAt (hwin _ (by decide) (by decide)) (by decide)
  · exact hwin _ (by decide) (by decide)
  · exact hal8 _ (by decide) (by decide)
  · exact hW3.noCodeAt (hwin _ (by decide) (by decide)) (by decide)
  · have hs : ∀ c : Word, 2 ^ 64 - 0x150 ≤ c.toNat → c.toNat ≤ 2 ^ 64 - 0x70 → Scr X (X.top + c) :=
      fun c h1 h2 => by unfold Scr; rw [top_add O (by omega), O.sp_toNat]; omega
    have hsW : ∀ a : Word, StackW X.env (X.top + 18446744073709551232#64) (fun _ => False) a ∨
        (X.top.toNat - 0x130 ≤ a.toNat ∧ a.toNat < X.top.toNat - 0x68) → Scr X a := fun a ha => by
      unfold Scr; simp only [StackW, or_false] at ha; rw [O.sp_toNat]; rw [hsp] at ha; omega
    have hk : FrameW (Scr X) M _ :=
      ((((((((FrameW.mono hret1_14 fun a ha => hsW a (by
        simp only [StackW, ec8, BitVec.toNat_ofNat] at ha ⊢; omega)).setMem
        (v := 1#64) (hs (18446744073709551312#64) (by decide) (by decide))).trans hret2_14 fun a ha => hsW a (by
        simp only [StackW, e58, BitVec.toNat_ofNat] at ha ⊢; omega)).setMem
        (v := M.getMem (X.top + 18446744073709551272#64)) (hs (18446744073709551440#64) (by decide) (by decide))).trans
        hret3_14 fun a ha => hsW a (by
          simp only [StackW, Shared.stateW, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha ⊢
          rw [e50] at ha; omega)).setMem
        (v := m3.getMem (X.top + 18446744073709551312#64))
        (hs (18446744073709551280#64) (by decide) (by decide))).setMem
        (v := m3.getMem (X.top + 18446744073709551320#64))
        (hs (18446744073709551288#64) (by decide) (by decide))).setMem
        (v := m3.getMem (X.top + 18446744073709551328#64))
        (hs (18446744073709551296#64) (by decide) (by decide))).setMem
        (v := m3.getMem (X.top + 18446744073709551336#64)) (hs (18446744073709551304#64) (by decide) (by decide))
    have n0 := kf_word hret3_16 (rfl : st0.length = 25) (i := 0) (by decide)
    have n1 := kf_word hret3_16 (rfl : st0.length = 25) (i := 1) (by decide)
    have n2 := kf_word hret3_16 (rfl : st0.length = 25) (i := 2) (by decide)
    have n3 := kf_word hret3_16 (rfl : st0.length = 25) (i := 3) (by decide)
    rw [← leaf_nil_words (by decide)] at n0 n1 n2 n3
    simp only [Nat.reduceMul, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] at n0 n1 n2 n3
    refine lf_tail' hp O hS hC ⟨hLp.scr O hk (by
      simp only [MachineState.code_setMem, hret3_17, hret2_18, hret1_18]) rfl, hx18, ?_⟩
    rw [hl, n0, n1, n2, n3]
    simp only [Ctx.at_eq, BitVec.reduceAdd]
    exact digest_four (Proof.Merkle.RootP.length_keccakHashRust _) (by rw [e30]; omega) (by rw [e30]; omega)
      (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)

end Rv64mc.ProofF.Transcript.Merkle
