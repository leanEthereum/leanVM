/-
  Rv64mcFaithful.ProofF.Transcript.Sumcheck.Err

  **`sumcheck`'s error exit** (part 6, labels 497 to 512): from `Er`, `Err` stored at `sret` (the niche `2^64 - 1`,
  the discriminant in `s7` at `sret + 8`, `s9` at `sret + 16`, unspecified padding), the point's buffer freed (the
  inlined `GlobalAlloc::dealloc`: `deallocate` through its site contract `DeallocSpecTC.site`, then `used -= size`),
  to `RetS` at label 513 with the contract's `none` post and the live set as at entry.

  ## Main results

  * `sumcheck_nil`, `err_ok`
-/

import Rv64mcFaithful.ProofF.Transcript.Sumcheck.Exit
import Rv64mcFaithful.ProofF.Auto.Site

namespace Rv64mc.ProofF.Transcript.Sumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Auto (AllocAtS)
open Rv64mc.ProofF.Transcript.NextScalars (Cx)
open Rv64mc.GenF.Verifier.Transcript.Sumcheck (Link tmpl)
open Rv64mc.ProofF.Runtime.FromElemOpt (keepA_of_unw)
open LeanVM.Parameters (E)

/-- With no round, `sumcheck` succeeds. -/
theorem sumcheck_nil (claim : E) (count : Nat) (t : Model.TState) :
    (Model.TM.sumcheck claim count []).run t = some (([], claim), t) := rfl

set_option rv_sym.heap true in
/-- **The error exit** (labels 497 to 512): from `Er`, `Err` at `sret`, the point's buffer freed, `RetS`. -/
theorem err_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {X : Ctx} {need needF : Nat} (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m)
    (hDe : DeallocSpecTC X.env p L.deallocate.idx needF) (hnF : 0x150 + needF ≤ need)
    {Q : State rvIsa → Prop} {rest : List Frame}
    (hk : ∀ R M, RetS X R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1026, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hE : Er X R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 994, X.regs .x1, X.top⟩ :: rest, R, M⟩ := by
  obtain ⟨F, ⟨Qp, ⟨g, hA, hhi⟩, h88, h90, hQb, hQl⟩, h0, h22, h24, hnone, hnf, h23⟩ := hE
  have hae := O.alloc
  have hAd : allocA.toNat = X.env.alloc.heap := by rw [hae]; rfl
  obtain ⟨hW, -, -, -, -, -, hs8, hsw, hsst, -, -, -, -, -, -, -, -, -, -, huS⟩ := id C
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, -⟩ := hwf
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env hW
  have hsp := O.sp_toNat
  have hroom := O.room'
  have hn := F.n_lt
  have hnF' := O.room
  have hng := O.need_ge
  simp only [GenF.Needs.Verifier.Transcript.Sumcheck] at hng
  obtain ⟨hPre, hx2t, hx2, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, hFr, hSt, hcd⟩ := F
  have hFr' : FrameW X.Wr X.m M := hFr
  clear hFr
  obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 (List.mem_cons_self ..)
  have hgD := hDe.site hae (b := X.pb Qp) (lv := _ :: X.live)
    (List.mem_cons_self ..) (List.erase_cons_head ..) hd' hAd
  simp only [Ctx.at_eq, BitVec.reduceAdd] at h0 h88 h90
  have hx2' : R .x2 = X.top + 0xfffffffffffffeb0#64 := hx2
  have hWM : WindowsH X.env X.top M := hW.after hcd
  set sr := X.regs .x10 with hsr
  have hsl : ∀ y : Word, sr.toNat ≤ y.toNat → y.toNat < sr.toNat + 24 → Auto.KeepA X.env g y :=
    fun y h1 h2 => keepA_of_unw hA.1 (fun b hb => List.mem_cons_of_mem _ hb) (huS y h1 h2)
  have e8 : (sr + 8#64).toNat = sr.toNat + 8 := toNat_add_ofNat (k := 8) (by omega)
  have e16 : (sr + 16#64).toNat = sr.toNat + 16 := toNat_add_ofNat (k := 16) (by omega)
  have hsS : ∀ y : Word, sr.toNat ≤ y.toNat → y.toNat < sr.toNat + 24 →
      y.toNat < X.env.staticLo.toNat ∨ X.env.staticHi.toNat ≤ y.toNat := fun y h1 h2 => by omega
  rv_introT hx2'
  rv_symTH hp stop [1026] with [hL] using [hgD]
  -- no round: the Model succeeds
  · exfalso
    rw [h88] at *
    have := congrArg BitVec.toNat ‹BitVec.ofNat 64 X.n = 0#64›
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    have he : X.eqs = [] := List.eq_nil_of_length_eq_zero this
    unfold Ctx.count at hnone
    rw [he, sumcheck_nil] at hnone
    cases hnone
  · rw [h0]
    exact AllocAtS.intro (Auto.allocAt_setMem (Auto.allocAt_setMem (Auto.allocAt_setMem hA
      (hsl _ le_rfl (by omega))) (hsl _ (by omega) (by omega))) (hsl _ (by omega) (by omega)))
  · show (M.getMem _).toNat = _
    rw [h90]; rfl
  · show alignSize (M.getMem _ <<< 4).toNat = _
    have e : (BitVec.ofNat 64 X.n <<< 4).toNat = 16 * X.n := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (by omega : X.n < 2 ^ 64)]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [h88, e]
    rfl
  -- `used -= size`, then `RetS`
  rw [h22]
  have hM1 : ∀ y : Word, ¬ StepW X.env X.live (X.top + 0xfffffffffffffeb0#64) y → y ≠ allocA →
      (m1.setMem allocA (m1.getMem allocA - r1 .x11)).getMem y =
        (((M.setMem sr 18446744073709551615#64).setMem (sr + 8#64) (R .x23)).setMem (sr + 16#64)
          (R .x25)).getMem y := fun y h1 h2 => by
    rw [MachineState.getMem_setMem_ne h2, hret1_14 y h1, h0]
  have hspe : (X.top + 0xfffffffffffffeb0#64).toNat = X.top.toNat - 336 := by
    rw [← hsp]; rfl
  have hFW : FrameW (fun y => StepW X.env X.live (X.top + 0xfffffffffffffeb0#64) y ∨
      (sr.toNat ≤ y.toNat ∧ y.toNat < sr.toNat + 24) ∨ y = allocA) M
      (m1.setMem allocA (m1.getMem allocA - r1 .x11)) := fun y hy => by
    simp only [not_or] at hy
    obtain ⟨hy1, hy2, hy3⟩ := hy
    rw [hM1 y hy1 hy3, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e16]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e8]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  have hcode : (m1.setMem allocA (m1.getMem allocA - r1 .x11)).code = X.m.code := by
    simp only [MachineState.code_setMem] at hret1_19 ⊢; exact hret1_19.trans hcd
  have hnS : ∀ y : Word, X.top.toNat - 336 ≤ y.toNat →
      ¬ StepW X.env X.live (X.top + 0xfffffffffffffeb0#64) y := fun y h1 h => by
    rcases h with h | h | h | ⟨ha, hb, -⟩
    · rw [hspe] at h; omega
    · exact h
    · omega
    · omega
  have hsv : ∀ o, 0xe8 ≤ o → o < 0x150 →
      (m1.setMem allocA (m1.getMem allocA - r1 .x11)).getMem (X.at_ o) = M.getMem (X.at_ o) := fun o h1 h2 => by
    have e := O.at_toNat (o := o) h2
    refine hFW _ ?_
    rintro (h | h | h)
    · exact hnS _ (by omega) h
    · omega
    · rw [h] at e; omega
  have hSW : ∀ y : Word, StepW X.env X.live (X.top + 0xfffffffffffffeb0#64) y → X.Wr y := fun y h =>
    h.heapW (fun b hb _ => hb) (by rw [hx2t, hspe]; omega)
  apply hk
  refine ⟨⟨hPre, hx2t, rfl, (hsv _ (by omega) (by omega)).trans s1, (hsv _ (by omega) (by omega)).trans s2,
    (hsv _ (by omega) (by omega)).trans s3, (hsv _ (by omega) (by omega)).trans s4,
    (hsv _ (by omega) (by omega)).trans s5, (hsv _ (by omega) (by omega)).trans s6,
    (hsv _ (by omega) (by omega)).trans s7, (hsv _ (by omega) (by omega)).trans s8,
    (hsv _ (by omega) (by omega)).trans s9, (hsv _ (by omega) (by omega)).trans s10,
    (hsv _ (by omega) (by omega)).trans s11, (hsv _ (by omega) (by omega)).trans s12,
    (hsv _ (by omega) (by omega)).trans s13, fun y hy => (hFW y ?_).trans (hFr' y hy),
    X.env.static_frameW hSt hFW fun a ha => ?_, hcode⟩, _, X.live, hret1_18.get,
    ⟨fun b hb _ => hb, fun b hb hbl => absurd hb hbl⟩, ?_⟩
  · rintro (h | h | h)
    · exact hy (hSW y h)
    · exact hy (HeapW.out (.inl ⟨h.1, by
        have := h.2; have := congrArg BitVec.toNat hsr
        simp only [GenF.Layouts.ResultVecEE.byteSize] at *; omega⟩))
    · exact hy (HeapW.static (by rw [h, hAd]) (by rw [h, hAd]; omega))
  · rcases ha with h | h | h
    · exact h.static_apart
    · omega
    · rw [h, hAd]; omega
  · show Spec X.env X.t X.bs X.claim X.eqs X.live X.regs X.m _ X.live
    unfold Spec
    rw [show (Model.TM.sumcheck X.claim (X.regs .x14).toNat X.eqs).run X.t = none from hnone]
    have hK : ∀ y : Word, sr.toNat ≤ y.toNat → y.toNat < sr.toNat + 24 →
        (m1.setMem allocA (m1.getMem allocA - r1 .x11)).getMem y =
          (((M.setMem sr 18446744073709551615#64).setMem (sr + 8#64) (R .x23)).setMem (sr + 16#64)
            (R .x25)).getMem y := fun y h1 h2 =>
      hM1 y (fun h => huS y h1 h2 (h.heapW (fun b hb _ => hb) (by rw [hx2t, hspe]; omega)))
        (fun h => huS y h1 h2 (HeapW.static (by rw [h, hAd]) (by rw [h, hAd]; omega)))
    refine ⟨List.Perm.refl _, ?_, ?_, hnf⟩
    · simp only [GenF.Layouts.ResultVecEE.tagOffset, GenF.Layouts.ResultVecEE.Err.tag]
      rw [BitVec.add_zero, hK _ le_rfl (by omega),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e16]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e8]; omega)), MachineState.getMem_setMem_eq]
    · unfold ErrWordOk
      simp only [GenF.Layouts.ResultVecEE.Err.f0]
      rw [show (BitVec.ofNat 64 8 : Word) = 8#64 from rfl, hK _ (by rw [e8]; omega) (by rw [e8]; omega),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e16, e8]; omega)), MachineState.getMem_setMem_eq]
      exact h23

end Rv64mc.ProofF.Transcript.Sumcheck
