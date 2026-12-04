/-
  Rv64mcFaithful.ProofF.Transcript.Sumcheck.OkExit

  **`sumcheck`'s `Ok` exit** (labels 471 to 482): the point's header `(cap, ptr, len)` from `0x88 .. 0x98` and the
  claim from `0x78`, `0x80` stored at `sret`, to `RetS` at label 513 with the contract's `some` post. Reached from
  `entry` with no round (the empty point, no buffer) and from `push` after the last round (the point's buffer).

  ## Main results

  * `ok_exit`
-/

import Rv64mcFaithful.ProofF.Transcript.Sumcheck.Exit
import Rv64mcFaithful.ProofF.Auto.Site

namespace Rv64mc.ProofF.Transcript.Sumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Transcript.NextScalars (Cx)
open Rv64mc.GenF.Verifier.Transcript.Sumcheck (Link tmpl)
open Rv64mc.ProofF.Runtime.FromElemOpt (keepA_of_unw heapW_of_blk Unwritten)
open LeanVM.Parameters (E)

set_option maxHeartbeats 560000 in -- the post restates the point, the claim and the transcript through five stores
set_option rv_sym.heap true in
/-- **The `Ok` exit** (labels 471 to 482): the header and the claim stored at `sret`, `RetS`. -/
theorem ok_exit {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {X : Ctx} {need : Nat} (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m)
    (U : Unwritten X.env X.live X.regs X.m (X.regs .x10) 40) {Q : State rvIsa → Prop} {rest : List Frame}
    (hk : ∀ R M, RetS X R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1026, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (F : Fr X R M) (h0 : M.getMem (X.at_ 0) = X.regs .x10)
    {pt : List E} {c : E} {t' : Model.TState} {cap : Nat} {ptr : Word} {bufs : List Hole} {h : LHeap}
    (hrun : (Model.TM.sumcheck X.claim X.count X.eqs).run X.t = some ((pt, c), t'))
    (h88 : M.getMem (X.at_ 0x88) = BitVec.ofNat 64 cap) (h90 : M.getMem (X.at_ 0x90) = ptr)
    (h98 : M.getMem (X.at_ 0x98) = BitVec.ofNat 64 pt.length)
    (h78 : M.getMem (X.at_ 0x78) = (Model.limbs c).1) (h80 : M.getMem (X.at_ 0x80) = (Model.limbs c).2)
    (hcl : cap = pt.length) (hcap : cap < 2 ^ 64) (hnw : ptr.toNat + 16 * cap < 2 ^ 64)
    (hbuf : BufH ptr (16 * cap) bufs)
    (hel : ∀ k (hk : k < pt.length), EAtH M (ptr + BitVec.ofNat 64 (16 * k)) (Model.limbs pt[k]))
    (hA : AllocAt X.env.alloc M h (bufs ++ X.live)) (hfr : ∀ b ∈ bufs, b ∉ X.live)
    (hst : ∀ b ∈ bufs, b.stop ≤ X.τ + X.D) (T : Tr X t' M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 942, X.regs .x1, X.top⟩ :: rest, R, M⟩ := by
  have hle : pt.length ≤ cap := hcl.ge
  have hae := O.alloc
  have hAd : allocA.toNat = X.env.alloc.heap := by rw [hae]; rfl
  obtain ⟨hW, -, -, -, -, -, hs8, hsw, hsst, -, q8, -, -, -, -, -, -, -, -, -⟩ := id C
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, -⟩ := hwf
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env hW
  have hsp := O.sp_toNat
  have hroom := O.room'
  obtain ⟨hPre, hx2t, hx2, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, hFr, hSt, hcd⟩ := F
  have hFr' : FrameW X.Wr X.m M := hFr
  clear hFr
  obtain ⟨-, ⟨hbl, -, -, -, hdS, -, -, hapA, hapQ, hapB⟩, -⟩ := id hPre
  simp only [Ctx.at_eq, BitVec.reduceAdd] at h0 h88 h90 h98 h78 h80
  have hx2' : R .x2 = X.top + 0xfffffffffffffeb0#64 := hx2
  have hWM : WindowsH X.env X.top M := hW.after hcd
  have ex2 := congrArg BitVec.toNat hx2t
  unfold DstOk at hdS
  simp only [GenF.Layouts.ResultVecEE.byteSize] at hdS
  set sr := X.regs .x10 with hsr
  have esr := congrArg BitVec.toNat hsr
  have e : ∀ k, k < 40 → (sr + BitVec.ofNat 64 k).toNat = sr.toNat + k := fun k hk =>
    toNat_add_ofNat (by omega)
  rv_introT hx2'
  rv_symTH hp stop [1026]
  rw [h0, h88, h90, h98, h78, h80]
  -- the five stores' frame
  have hs0 : sr.toNat % 8 = 0 := by rw [esr]; exact hs8
  let W : Word → Prop := fun y => sr.toNat ≤ y.toNat ∧ y.toNat < sr.toNat + 40 ∧ y.toNat % 8 = 0
  have hne : ∀ y : Word, ¬ W y → ∀ k, k < 40 → k % 8 = 0 → y ≠ sr + BitVec.ofNat 64 k := fun y hy k hk h8 he => by
    apply hy; rw [he]; show sr.toNat ≤ _ ∧ _ ∧ _; rw [e k hk]; omega
  have hFW : FrameW W M ((((M.setMem sr (BitVec.ofNat 64 cap)).setMem (sr + 8#64) ptr).setMem (sr + 16#64)
      (BitVec.ofNat 64 pt.length)).setMem (sr + 24#64) (Model.limbs c).1 |>.setMem (sr + 32#64) (Model.limbs c).2) :=
    fun y hy => by
      rw [MachineState.getMem_setMem_ne (hne y hy 32 (by omega) (by omega)),
        MachineState.getMem_setMem_ne (hne y hy 24 (by omega) (by omega)),
        MachineState.getMem_setMem_ne (hne y hy 16 (by omega) (by omega)),
        MachineState.getMem_setMem_ne (hne y hy 8 (by omega) (by omega)),
        MachineState.getMem_setMem_ne (by simpa using hne y hy 0 (by omega) (by omega))]
  have hWo : ∀ y : Word, W y → X.Wr y := fun y hy =>
    HeapW.out (.inl ⟨by rw [← esr]; exact hy.1, by
      have := hy.2.1; simp only [GenF.Layouts.ResultVecEE.byteSize]; omega⟩)
  have hWu : ∀ y : Word, W y → ¬ HeapW X.env X.live [] (fun _ _ _ => False) X.regs X.m y := fun y hy =>
    U y (by rw [← esr]; exact hy.1) (by have := hy.2.1; omega)
  have hsv : ∀ o, 0xe8 ≤ o → o < 0x150 → ¬ W (X.at_ o) := fun o h1 h2 hy => by
    obtain ⟨hy1, hy2, -⟩ := hy
    have := O.at_toNat (o := o) h2
    rcases hdS with h | h | h <;> omega
  apply hk
  refine ⟨⟨hPre, hx2t, rfl, (hFW _ (hsv _ (by omega) (by omega))).trans s1,
    (hFW _ (hsv _ (by omega) (by omega))).trans s2, (hFW _ (hsv _ (by omega) (by omega))).trans s3,
    (hFW _ (hsv _ (by omega) (by omega))).trans s4, (hFW _ (hsv _ (by omega) (by omega))).trans s5,
    (hFW _ (hsv _ (by omega) (by omega))).trans s6, (hFW _ (hsv _ (by omega) (by omega))).trans s7,
    (hFW _ (hsv _ (by omega) (by omega))).trans s8, (hFW _ (hsv _ (by omega) (by omega))).trans s9,
    (hFW _ (hsv _ (by omega) (by omega))).trans s10, (hFW _ (hsv _ (by omega) (by omega))).trans s11,
    (hFW _ (hsv _ (by omega) (by omega))).trans s12, (hFW _ (hsv _ (by omega) (by omega))).trans s13,
    fun y hy => (hFW y fun h => hy (hWo y h)).trans (hFr' y hy),
    X.env.static_frameW hSt hFW fun a ha => by
      obtain ⟨ha1, ha2, -⟩ := ha; rcases hdS with h | h | h <;> omega,
    by simp only [MachineState.code_setMem]; exact hcd⟩, h, bufs ++ X.live,
    Auto.allocAt_frame hA hFW fun a ha => keepA_of_unw hA.1 (fun b hb => List.mem_append_right _ hb) (hWu a ha),
    ⟨fun b hb _ => List.mem_append_right _ hb, fun b hb hbl => (List.mem_append.1 hb).elim (hst b)
      fun h => absurd h hbl⟩, ?_⟩
  show Spec X.env X.t X.bs X.claim X.eqs X.live X.regs X.m _ _
  unfold Spec
  rw [show (Model.TM.sumcheck X.claim (X.regs .x14).toNat X.eqs).run X.t = some ((pt, c), t') from hrun]
  have hs4 : ∀ k, k < 40 → k % 8 = 0 → ((((((M.setMem sr (BitVec.ofNat 64 cap)).setMem (sr + 8#64) ptr).setMem
      (sr + 16#64) (BitVec.ofNat 64 pt.length)).setMem (sr + 24#64) (Model.limbs c).1).setMem (sr + 32#64)
      (Model.limbs c).2).getMem (sr + BitVec.ofNat 64 k) =
      (if k = 0 then BitVec.ofNat 64 cap else if k = 8 then ptr else if k = 16 then BitVec.ofNat 64 pt.length
        else if k = 24 then (Model.limbs c).1 else (Model.limbs c).2)) := by
    intro k hk h8
    have ek := e k hk
    have e8 := e 8 (by omega); have e16 := e 16 (by omega); have e24 := e 24 (by omega); have e32 := e 32 (by omega)
    have ne : ∀ j, j < 40 → j ≠ k → sr + BitVec.ofNat 64 k ≠ sr + BitVec.ofNat 64 j := fun j hj hjk =>
      Tactic.ne_of_toNat (by rw [ek, e j hj]; omega)
    have ne0 : k ≠ 0 → sr + BitVec.ofNat 64 k ≠ sr := fun hk0 => Tactic.ne_of_toNat (by rw [ek]; omega)
    rcases (by omega : k = 0 ∨ k = 8 ∨ k = 16 ∨ k = 24 ∨ k = 32) with rfl | rfl | rfl | rfl | rfl
    · simp only [BitVec.add_zero, ↓reduceIte]
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e32]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e24]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e16]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e8]; omega)), MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne (ne 32 (by omega) (by omega)),
        MachineState.getMem_setMem_ne (ne 24 (by omega) (by omega)),
        MachineState.getMem_setMem_ne (ne 16 (by omega) (by omega)), MachineState.getMem_setMem_eq]
      rfl
    · rw [MachineState.getMem_setMem_ne (ne 32 (by omega) (by omega)),
        MachineState.getMem_setMem_ne (ne 24 (by omega) (by omega)), MachineState.getMem_setMem_eq]
      rfl
    · rw [MachineState.getMem_setMem_ne (ne 32 (by omega) (by omega)), MachineState.getMem_setMem_eq]
      rfl
    · rw [MachineState.getMem_setMem_eq]
      rfl
  have hEl : ∀ k (hk : k < pt.length), EAtH ((((((M.setMem sr (BitVec.ofNat 64 cap)).setMem (sr + 8#64)
      ptr).setMem (sr + 16#64) (BitVec.ofNat 64 pt.length)).setMem (sr + 24#64) (Model.limbs c).1).setMem
      (sr + 32#64) (Model.limbs c).2)) (ptr + BitVec.ofNat 64 (16 * k)) (Model.limbs pt[k]) := by
    intro k hk
    rcases hbuf with ⟨h0', -⟩ | ⟨-, ⟨q, sz⟩, rfl, hba, hbs⟩
    · omega
    have hal := le_alignSize (16 * cap)
    simp only at hba hbs
    have hn : ∀ o, o < 16 → ¬ W (ptr + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 o) := fun o ho hy => by
      have ey : (ptr + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 o).toNat = ptr.toNat + 16 * k + o := by
        rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
      exact hWu _ hy (heapW_of_blk hA.1 (by rw [ey]; omega) (by rw [ey]; omega))
    exact ⟨(hFW _ (hn 0 (by omega))).trans (hel k hk).1, (hFW _ (hn 8 (by omega))).trans (hel k hk).2⟩
  refine ⟨bufs, List.Perm.refl _, hfr, ?_, ?_, ?_, ?_, ?_⟩
  · show PVecAtH _ _ _ (sr + BitVec.ofNat 64 0) _ _
    refine ⟨cap, ptr, bufs, List.replicate pt.length [], ?_, ?_, ?_, by simpa using hle, hcap, hnw, hbuf,
      by simp, fun k hk _ => ⟨by simpa using hEl k (by simpa using hk), by simp⟩, by simp⟩
    · rw [BitVec.add_zero]; exact (hs4 0 (by omega) (by omega)).trans (by simp)
    · rw [BitVec.add_zero]; exact hs4 8 (by omega) (by omega)
    · rw [BitVec.add_zero, List.length_map]; exact hs4 16 (by omega) (by omega)
  · show _ = BitVec.ofNat 64 pt.length
    simp only [GenF.Layouts.VecEE.f0, GenF.Layouts.Vec.cap]
    exact (hs4 0 (by omega) (by omega)).trans (by simp [hcl])
  · show EAtH _ (sr + BitVec.ofNat 64 24) _
    unfold EAtH
    simp only [GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_assoc, BitVec.reduceAdd]
    exact ⟨hs4 24 (by omega) (by omega), hs4 32 (by omega) (by omega)⟩
  · have hq : proofAddr M (X.regs .x11) = X.m.getMem (X.regs .x11 + 328#64) := T.2
    refine T.1.keep hFW (fun x h1 h2 hy => ?_) (fun x h1 h2 hy => ?_) fun b hb x h1 h2 hy => ?_
    · obtain ⟨hy1, hy2, -⟩ := hy
      unfold Rv64mc.Spec.Transcript.Apart at hapA
      simp only [GenF.Layouts.ResultVecEE.byteSize, GenF.Layouts.Transcript.byteSize] at hapA h2
      omega
    · obtain ⟨hy1, hy2, hy3⟩ := hy
      rw [hq] at h1 h2
      unfold Rv64mc.Spec.Transcript.Apart proofAddr at hapQ
      simp only [GenF.Layouts.ResultVecEE.byteSize, GenF.Layouts.Proof.byteSize,
        GenF.Layouts.Transcript.proof] at hapQ h2
      omega
    · obtain ⟨hy1, hy2, hy3⟩ := hy
      have hbk := hA.1.2.2.1.block b (List.mem_append_right _ (hbl b hb))
      rw [hA.1.1, hA.1.2.1] at hbk
      simp only [Hole.stop] at hbk
      have hab := hapB b hb
      unfold Rv64mc.Spec.Transcript.Apart at hab
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hab
      simp only [GenF.Layouts.ResultVecEE.byteSize] at hab
      omega
  · have hT8 := T.1.nowrap
    simp only [GenF.Layouts.Transcript.byteSize] at hT8
    unfold proofAddr
    refine (hFW _ fun hy => ?_).trans T.2
    obtain ⟨hy1, hy2, -⟩ := hy
    unfold Rv64mc.Spec.Transcript.Apart at hapA
    simp only [GenF.Layouts.ResultVecEE.byteSize, GenF.Layouts.Transcript.byteSize,
      GenF.Layouts.Transcript.proof] at hapA hy1 hy2
    rw [toNat_add_ofNat (by omega)] at hy1 hy2
    omega

end Rv64mc.ProofF.Transcript.Sumcheck
