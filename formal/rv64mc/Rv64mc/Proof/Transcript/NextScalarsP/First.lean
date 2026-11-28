/-
  Rv64mc.Proof.Transcript.NextScalarsP.First

  `next_scalars`' first scalar, partially (instruction 24, `FInv`): the iterator returned `Some v`, the shunt's start
  is `1`; `alloc(64)` returns a block of four, aligned and fresh (a null block goes to `handle_error`), `v` is stored
  at its start, the shunt copied to `sp + 0x50` and the header written (capacity `4`, length `1`), and the loop's
  head (`LInv`) holds with `[v]`.

  ## Main definitions

  * `FInv`

  ## Main results

  * `first_ok`
-/

import Rv64mc.Proof.Transcript.NextScalarsP.Loop
import Rv64mc.Spec.Runtime.Alloc
import Rv64mc.Spec.Runtime.Panic

namespace Rv64mc.Proof.Transcript.NextScalarsP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Transcript.NextScalars
open Rv64mc.Spec.Runtime Rv64mc.Proof.Transcript
open Rv64mc.Gen.Verifier.Transcript.Transcript.NextScalars (Link tmpl)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

/-- Before `alloc` (instruction 24): `v`'s limbs in `s3`, `s4`; the shunt at `sp + 0x18` (the transcript, the
    start `1`, the end, the residual's address), the residual `Ok`'s niche, the transcript at `t`, the Model's run
    `[v]` followed by the scalars left from `t`. -/
def FInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t0 t : Model.TState) (v : E)
    (R : Reg → Word) (M : MachineState) : Prop :=
  BaseR top regs R ∧ R .x9 = regs .x9 ∧ R .x18 = regs .x18 ∧ R .x19 = (Model.limbs v).1 ∧
    R .x20 = (Model.limbs v).2 ∧ R .x21 = regs .x21 ∧ BaseM env ret top regs m M ∧
    M.getMem (top + 18446744073709551448#64) = regs .x11 ∧ M.getMem (top + 18446744073709551456#64) = 1#64 ∧
    M.getMem (top + 18446744073709551464#64) = regs .x12 ∧
    M.getMem (top + 18446744073709551472#64) = top + 18446744073709551432#64 ∧
    M.getMem (top + 18446744073709551432#64) = 18446744073709551615#64 ∧ TrM t0 (regs .x11) t M ∧
    ext [v] ((Model.TM.nextScalars ((regs .x12).toNat - 1)).run t) = (Model.TM.nextScalars (regs .x12).toNat).run t0 ∧
    1 ≤ (regs .x12).toNat

set_option rv_sym.heap true in
/-- **The first scalar**: into a block of four, on to the loop's head. -/
theorem first_ok (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {G : State rvIsa → Prop} {n : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t0 : Model.TState} {needA needH : Nat} (hal : AllocSpec env p L.alloc.idx needA)
    (hhr : NoReturn env p L.handleError.idx needH)
    (hstkA : env.stackLimit.toNat + 192 + needA ≤ top.toNat) (hstkH : env.stackLimit.toNat + 192 + needH ≤ top.toNat)
    (htop : top.toNat % 16 = 0) (hC : Ctx env top t0 regs m) {t : Model.TState}
    {v : E} (hloop : ∀ cap ptr R M, LInv env ret top regs m t0 t cap ptr [v] R M →
      rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 104, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, FInv env ret top regs m t0 t v R M → rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 48, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hinv
  obtain ⟨-, -, -, -, -, -, hB, hTw, hsw, hew, hrw, hres, hTr, hrun, h1⟩ := id hinv
  rv_intro hinv
  rv_sym hp stop [104] with [hL, (by omega : env.stackLimit.toNat + 192 ≤ top.toNat)] using [hal, hhr]
  have hlay := env.layout
  obtain ⟨hF, hSt, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := hB
  obtain ⟨hlk, hsp, hso, hsl⟩ := hTr
  obtain ⟨hTt, hTl⟩ := hC.fT
  simp only [Layouts.Transcript.byteSize] at hTl
  have hlim : env.stackLimit.toNat ≤ top.toNat := by omega
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hF.2.1
  have hnmM : (env.next m).toNat ≤ (env.next M).toNat := hF.1
  have hn1 : (env.next m1).toNat ≤ env.heapEnd.toNat := hret1_14.2.1
  have e192 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have kA : ∀ b : Word, top.toNat - 192 ≤ b.toNat → m1.getMem b = M.getMem b := fun b hb =>
    hret1_14.getMem_above (by rw [e192]; omega) (by rw [e192]; omega) id
  have tn : ∀ c : Nat, 0 < c → c ≤ 192 → (top + BitVec.ofNat 64 (2 ^ 64 - c)).toNat = top.toNat - c :=
    fun c h1 h2 => by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [(kA _ (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)).trans hTw,
    (kA _ (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)).trans hsw,
    (kA _ (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)).trans hew,
    (kA _ (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)).trans hrw]
  have h64 : (r1 .x10).toNat + 64 = (env.next m1).toNat := by simpa using hret1_18
  have b8 : (r1 .x10 + 8#64).toNat = (r1 .x10).toNat + 8 := toNat_add_ofNat (by omega)
  -- the seven stores into the frame, then the block's two words
  have hk7 : ∀ b : Word, (b.toNat + 8 ≤ top.toNat - 136 ∨ top.toNat - 80 ≤ b.toNat) →
      (((((((((m1.setMem (r1 .x10) (Model.limbs v).1).setMem (r1 .x10 + 8#64) (Model.limbs v).2).setMem
        (top + 18446744073709551504#64) (regs .x11)).setMem (top + 18446744073709551512#64) 1#64).setMem
        (top + 18446744073709551520#64) (regs .x12)).setMem (top + 18446744073709551528#64)
        (top + 18446744073709551432#64)).setMem (top + 18446744073709551480#64) 4#64).setMem
        (top + 18446744073709551488#64) (r1 .x10)).setMem (top + 18446744073709551496#64) 1#64).getMem b =
      ((m1.setMem (r1 .x10) (Model.limbs v).1).setMem (r1 .x10 + 8#64) (Model.limbs v).2).getMem b := by
    intro b hb
    have ne : ∀ w : Word, 2 ^ 64 - 136 ≤ w.toNat → w.toNat < 2 ^ 64 - 80 → b ≠ top + w := fun w h1 h2 =>
      Tactic.ne_of_toNat (by rw [BitVec.toNat_add]; have := w.isLt; omega)
    rw [MachineState.getMem_setMem_ne (ne 18446744073709551496#64 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (ne 18446744073709551488#64 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (ne 18446744073709551480#64 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (ne 18446744073709551528#64 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (ne 18446744073709551520#64 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (ne 18446744073709551512#64 (by decide) (by decide)),
      MachineState.getMem_setMem_ne (ne 18446744073709551504#64 (by decide) (by decide))]
  have hk2 : ∀ b : Word, (b.toNat + 8 ≤ (r1 .x10).toNat ∨ (r1 .x10).toNat + 16 ≤ b.toNat) →
      ((m1.setMem (r1 .x10) (Model.limbs v).1).setMem (r1 .x10 + 8#64) (Model.limbs v).2).getMem b =
        m1.getMem b := fun b hb => by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [b8]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  have kF : ∀ c : Nat, 0 < c → c ≤ 192 → (144 ≤ c ∨ c ≤ 80) →
      (((((((((m1.setMem (r1 .x10) (Model.limbs v).1).setMem (r1 .x10 + 8#64) (Model.limbs v).2).setMem
        (top + 18446744073709551504#64) (regs .x11)).setMem (top + 18446744073709551512#64) 1#64).setMem
        (top + 18446744073709551520#64) (regs .x12)).setMem (top + 18446744073709551528#64)
        (top + 18446744073709551432#64)).setMem (top + 18446744073709551480#64) 4#64).setMem
        (top + 18446744073709551488#64) (r1 .x10)).setMem (top + 18446744073709551496#64) 1#64).getMem
        (top + BitVec.ofNat 64 (2 ^ 64 - c)) = M.getMem (top + BitVec.ofNat 64 (2 ^ 64 - c)) := fun c h1 h2 h3 => by
    rw [hk7 _ (by rw [tn c h1 h2]; omega), hk2 _ (by rw [tn c h1 h2]; omega), kA _ (by rw [tn c h1 h2]; omega)]
  refine hloop 4 (r1 .x10) _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, hret1_17, ?_⟩, ⟨hlk, ?_, ?_, hsl⟩, by simpa using hrun,
    by simp, by simpa using h1, by simp, ?_⟩
  · have nb : r1 .x10 ≠ env.nextAddr := Tactic.ne_of_toNat (by omega)
    refine Tactic.frame_slot (Tactic.frame_slot (Tactic.frame_slot (Tactic.frame_slot (Tactic.frame_slot
      (Tactic.frame_slot (Tactic.frame_slot (Tactic.frame_fresh (Tactic.frame_fresh
      (hF.trans hret1_14 (by rw [e192]; omega) fun _ h => h.elim) rfl (by omega) (by omega))
      (Tactic.next_setMem nb) (by rw [b8]; omega) (by rw [b8]; omega)) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_) ?_ ?_
    all_goals rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · have st : ∀ w : Word, 2 ^ 64 - 192 ≤ w.toNat → env.staticHi.toNat ≤ (top + w).toNat := fun w hw => by
      rw [BitVec.toNat_add]; have := w.isLt; omega
    exact Tactic.static_store (Tactic.static_store (Tactic.static_store (Tactic.static_store (Tactic.static_store
      (Tactic.static_store (Tactic.static_store (Tactic.static_store (Tactic.static_store hret1_15
      (Or.inl (by omega))) (Or.inl (by rw [b8]; omega))) (Or.inr (st _ (by decide)))) (Or.inr (st _ (by decide))))
      (Or.inr (st _ (by decide)))) (Or.inr (st _ (by decide)))) (Or.inr (st _ (by decide))))
      (Or.inr (st _ (by decide)))) (Or.inr (st _ (by decide)))
  · exact (kF 8 (by omega) (by omega) (by omega)).trans hs1
  · exact (kF 16 (by omega) (by omega) (by omega)).trans hs2
  · exact (kF 24 (by omega) (by omega) (by omega)).trans hs3
  · exact (kF 32 (by omega) (by omega) (by omega)).trans hs4
  · exact (kF 40 (by omega) (by omega) (by omega)).trans hs5
  · exact (kF 48 (by omega) (by omega) (by omega)).trans hs6
  · exact (kF 56 (by omega) (by omega) (by omega)).trans hs7
  · simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
  · simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_eq]; rfl
  · simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
  · simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]; rfl
  · simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
  · simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
  · exact (kF 184 (by omega) (by omega) (by omega)).trans hres
  · refine ⟨by omega, ?_⟩
    have hx := hk7 env.nextAddr (Or.inl (by omega))
    rw [hk2 _ (Or.inr (by omega))] at hx
    simp only [Env.next, Layouts.E.byteSize]
    rw [hx]
    simp only [Env.next] at h64
    omega
  · exact hsp.keep (by simpa using (by omega : (regs .x11).toNat + 328 < 2 ^ 64)) fun b hb => by
      unfold InRange at hb
      simp only [Layouts.Transcript.sponge, BitVec.add_zero] at hb
      rw [hk7 b (Or.inr (by omega)), hk2 b (Or.inr (by omega)), kA b (by omega)]
  · have ho : (regs .x11 + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat = (regs .x11).toNat + 336 := by
      simp only [Layouts.Transcript.stream_offset]; rw [toNat_add_ofNat (by omega)]
    rw [hk7 _ (Or.inr (by omega)), hk2 _ (Or.inr (by omega)), kA _ (by omega)]
    exact hso
  · have hs := Walk.Main.EListAt.snoc (M := m1) (a := r1 .x10) (es := []) (e := Model.limbs v)
      (v0 := (Model.limbs v).1) (v1 := (Model.limbs v).2) ⟨by simp; omega, fun k hk => absurd hk (by simp)⟩
      (by simp; omega) rfl rfl
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.nil_append] at hs
    rw [show r1 .x10 + BitVec.ofNat 64 0 = r1 .x10 by simp] at hs
    refine hs.keep fun b hb => ?_
    unfold InRange at hb
    simp only [List.length_singleton, Layouts.E.byteSize] at hb
    exact hk7 b (Or.inl (by omega))

end Rv64mc.Proof.Transcript.NextScalarsP
