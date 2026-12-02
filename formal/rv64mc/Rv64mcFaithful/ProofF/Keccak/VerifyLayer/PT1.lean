/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PT1

  **V-T of `verify_layer`, the sum and the check** (`GT1`, labels 465 to 548): `Σ mu` one element at a time; past
  the sum `projected + iota · Σ mu` by three `clmul`s and the inlined reduction, compared with the claim's value word
  by word (either mismatch to `KeccakProduct`, 1193); on a match the segments' buffer freed (`deallocate` and the
  inlined `used` update, `dealloc_site`) and the product's header reloaded, to `grind_check(3)`'s call (549). The
  transcript is kept across the callees and the free by T's announced `TranscriptAtH.keep` (`TrKeepT`).

  ## Main results

  * `eMul_mid`, `limbs_inj`, `whenChecked_require`, `sum_take_succ`, `stepW_img`, `slot3`, `value_rd`, `keep3`
  * `tr_step`, `ebuf_step`
  * `gT1_of`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PS2
import Rv64mcFaithful.ProofF.Drop.DropGlueVecVecForm.State

namespace Rv64mc.ProofF.Keccak.VerifyLayer

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap

/-- **`Model.eMul` with its middle product's left operand summed the other way round**, as the check computes it. -/
theorem eMul_mid (a b : Model.Limbs) : Model.eMul a b =
    (reduce64 (Spec.Field.lo128 (Model.clmul a.1 b.1) ^^^ Spec.Field.lo128 (Model.clmul a.2 b.2))
        (Spec.Field.hi128 (Model.clmul a.1 b.1) ^^^ Spec.Field.hi128 (Model.clmul a.2 b.2)),
      reduce64 (Spec.Field.lo128 (Model.clmul (a.2 ^^^ a.1) (b.1 ^^^ b.2)) ^^^
          Spec.Field.lo128 (Model.clmul a.1 b.1) ^^^ Spec.Field.lo128 (Model.clmul a.2 b.2) ^^^
          Spec.Field.lo128 (Model.clmul a.2 b.2) <<< 1)
        (Spec.Field.hi128 (Model.clmul (a.2 ^^^ a.1) (b.1 ^^^ b.2)) ^^^ Spec.Field.hi128 (Model.clmul a.1 b.1) ^^^
          Spec.Field.hi128 (Model.clmul a.2 b.2) ^^^
            (Spec.Field.hi128 (Model.clmul a.2 b.2) <<< 1 ||| Spec.Field.lo128 (Model.clmul a.2 b.2) >>> 63))) := by
  rw [eMul_eq_halves, BitVec.xor_comm a.1 a.2]

theorem limbs_inj {x y : E} (h : Model.limbs x = Model.limbs y) : x = y := by
  rw [← Model.ofLimbsW_limbs x, h, Model.ofLimbsW_limbs]

/-- **A prefix sum, one more element.** -/
theorem sum_take_succ (xs : List E) {k : Nat} (h : k < xs.length) :
    Model.limbs (Model.sumRust (xs.take (k + 1))) =
      Model.eAdd (Model.limbs (Model.sumRust (xs.take k))) (Model.limbs xs[k]) := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, limbs_sumRust_snoc]

/-- **A step's write set on the image**: the stack below `sp'`, the allocator's static, or the heap outside `lv`. -/
theorem stepW_img {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {lv : List Hole} {sp' a : Word} (h : StepW V.env lv sp' a) :
    (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp'.toNat) ∨
      (0xa0002008 ≤ a.toNat ∧ a.toNat < 0xa0002038) ∨
      (0x20000000 ≤ a.toNat ∧ a.toNat < 0x78000000 ∧ ∀ c ∈ lv, ¬ c.Mem a.toNat) := by
  have hae := hO.hae
  rcases h with h | h | h | ⟨h1, h2, hp⟩
  · exact .inl h
  · exact h.elim
  · rw [hae] at h; simp only [AllocEnv.image] at h; exact .inr (.inl h)
  · rw [hae] at h1 h2; simp only [AllocEnv.image] at h1 h2
    exact .inr (.inr ⟨h1, h2, fun c hc hm => hp ⟨c, hc, by simp, hm⟩⟩)

/-- **A frame slot read past three callees** that keep the stack at or above `sp`. -/
theorem slot3 {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {M m1 m2 m3 : MachineState} (h1 : ∀ a, V.sp ≤ a → m1.getMem a = M.getMem a)
    (h2 : ∀ a, V.sp ≤ a → m2.getMem a = m1.getMem a) (h3 : ∀ a, V.sp ≤ a → m3.getMem a = m2.getMem a)
    {off : Nat} (ho : off < 0x4e0) : m3.getMem (V.sl off) = M.getMem (V.sl off) := by
  have t : (V.sl off).toNat = V.top.toNat - 0x4e0 + off := sl_toNat hO ho
  have hle : V.sp ≤ V.sl off := by rw [BitVec.le_def, t, sp_toNat hO]; have := hO.frame; omega
  rw [h3 _ hle, h2 _ hle, h1 _ hle]

/-- **The claim's value** at a cut: its two words, in a window, 8-aligned. -/
theorem value_rd {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {r : Reg → Word} {M : MachineState} (hB : Base V bs spent r M) :
    M.getMem (V.ca + 72#64) = (Model.limbs V.c.value).1 ∧ M.getMem (V.ca + 80#64) = (Model.limbs V.c.value).2 ∧
      inWindow (V.ca + 72#64) 8 = true ∧ inWindow (V.ca + 80#64) 8 = true ∧
      (V.ca + 72#64).toNat % 8 = 0 ∧ (V.ca + 80#64).toNat % 8 = 0 := by
  obtain ⟨t72, a72, k72, w72⟩ := hdr_kept hO hB (k := 72) (by decide)
  obtain ⟨t80, a80, k80, w80⟩ := hdr_kept hO hB (k := 80) (by decide)
  obtain ⟨-, -, -, -, ⟨-, -, -, -, hkc, -, -⟩, -⟩ := hO.vl
  obtain ⟨-, -, -, hv, -⟩ := hkc
  simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.KeccakClaim.value, BitVec.add_zero,
    BitVec.add_assoc, BitVec.ofNat_add_ofNat] at hv
  have h8 : V.ca.toNat % 8 = 0 := by have := a72; omega
  exact ⟨k72.trans hv.1, k80.trans hv.2, w72, w80, by rw [t72]; omega, by rw [t80]; omega⟩

/-- **A cut's state kept across three `clmul`s.** -/
theorem keep3 (hTK : TrKeepT) {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat}
    (hO : Ok V L need) {product : List E} {t1 : Model.TState} {pcap : Nat} {pptr : Word} {bP bS : List Hole}
    {sptr : Word} {spent : Nat} {r : Reg → Word} {M m1 m2 m3 : MachineState}
    (hB : Base V (bP ++ bS) spent r M) (hTr : Tr V (bP ++ bS) t1 M) (hIo : Io V product t1 pcap pptr bP bS sptr M)
    (k1 : ∀ a, ¬ StackW V.env V.sp (fun _ => False) a → m1.getMem a = M.getMem a)
    (k2 : ∀ a, ¬ StackW V.env V.sp (fun _ => False) a → m2.getMem a = m1.getMem a)
    (k3 : ∀ a, ¬ StackW V.env V.sp (fun _ => False) a → m3.getMem a = m2.getMem a)
    (a1 : ∀ a, V.sp ≤ a → m1.getMem a = M.getMem a) (a2 : ∀ a, V.sp ≤ a → m2.getMem a = m1.getMem a)
    (a3 : ∀ a, V.sp ≤ a → m3.getMem a = m2.getMem a) (s3 : V.env.Static m3) (c1 : m1.code = M.code)
    (c2 : m2.code = m1.code) (c3 : m3.code = m2.code) :
    KeepHi V M m3 ∧ Base V (bP ++ bS) spent (fun _ => V.sp) m3 ∧ Tr V (bP ++ bS) t1 m3 ∧
      Io V product t1 pcap pptr bP bS sptr m3 ∧ muPtr V m3 = muPtr V M ∧
      ∀ off, off < 0x4e0 → m3.getMem (V.sl off) = M.getMem (V.sl off) := by
  have hK3 : KeepHi V M m3 := ((KeepHi.call hO k1).trans (KeepHi.call hO k2)).trans (KeepHi.call hO k3)
  have hsl : ∀ off, off < 0x4e0 → m3.getMem (V.sl off) = M.getMem (V.sl off) := fun off ho => slot3 hO a1 a2 a3 ho
  have hsv : Saved V m3 := fun k hk => by
    have hk' : k < 13 := by simpa [savedRegs] using hk
    rw [hsl _ (by omega)]; exact hB.2.1 k hk
  have hB3 := base_keep (r' := fun _ => V.sp) hO hB hK3 s3 (by rw [c3, c2, c1]) hsv rfl
  have hw56 := hdr_kept hO hB (k := 56) (by decide)
  have e56 : (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.weights + GenF.Layouts.Vec.ptr)).toNat =
    V.ca.toNat + 56 := hw56.1
  have hca : m3.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.weights + GenF.Layouts.Vec.ptr)) =
      M.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.weights + GenF.Layouts.Vec.ptr)) :=
    (hdr_kept_w hO hB3 ⟨by rw [e56]; omega, by rw [e56]; omega⟩).trans
      (hdr_kept_w hO hB ⟨by rw [e56]; omega, by rw [e56]; omega⟩).symm
  have hw8 := hdr_kept hO hB (k := 8) (by decide)
  have e8 : (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.mu + GenF.Layouts.Vec.ptr)).toNat =
    V.ca.toNat + 8 := hw8.1
  have hmu : muPtr V m3 = muPtr V M :=
    (hdr_kept_w hO hB3 ⟨by rw [e8]; omega, by rw [e8]; omega⟩).trans
      (hdr_kept_w hO hB ⟨by rw [e8]; omega, by rw [e8]; omega⟩).symm
  refine ⟨hK3, hB3, tr_keep hTK hO hTr hK3, io_keep hO hB.2.2.2.2.2 hK3 hIo (fun off hoff => ?_) hca, hmu, hsl⟩
  simp only [ioSlots, List.mem_cons, List.mem_nil_iff, or_false] at hoff
  rcases hoff with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    exact hsl _ (by decide)

/-- **The transcript at a cut is kept by a step** (a free) that keeps every block in use at the entry: the
transcript is on the caller's stack, its `Proof` and blocks off the free heap (`TranscSlotPre`). -/
theorem tr_step (hTK : TrKeepT) {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat}
    (hO : Ok V L need) {bs : List Hole} {tk : Model.TState} {M M' : MachineState} {lv : List Hole} {sp' : Word}
    (hT : Tr V bs tk M) (hF : FrameW (StepW V.env lv sp') M M') (hlv : ∀ c ∈ V.live, c ∈ lv)
    (hsp : sp'.toNat ≤ V.sp.toNat) : Tr V bs tk M' := by
  obtain ⟨-, -, ⟨hbl, ⟨-, -, hrq, -⟩, -, hoff, -⟩, ⟨htr1, htr2⟩, -, -⟩ := hO.vl
  rw [hO.sp0] at htr1 hrq
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hs := V.env.stat_le_stack
  rw [hO.hae] at hs; simp only [AllocEnv.image] at hs
  obtain ⟨hT1, hq⟩ := hT
  simp only [Ent.tr] at hq ⊢
  rw [← hq] at hrq hoff
  unfold BytecodeNew.ReadOk at hrq
  unfold OffFree at hoff
  rw [hO.hae] at hoff; simp only [AllocEnv.image] at hoff
  simp only [GenF.Layouts.Proof.byteSize, GenF.Layouts.Transcript.byteSize] at hrq htr2 hoff
  have hpq : proofAddr M' (V.regs .x11) = proofAddr M (V.regs .x11) := by
    unfold proofAddr
    refine hF _ fun hx => ?_
    rcases stepW_img hO hx with h | h | h
    all_goals (rw [BitVec.toNat_add, BitVec.toNat_ofNat] at h; simp only [GenF.Layouts.Transcript.proof] at h; omega)
  refine ⟨hTK _ _ _ _ _ _ _ hT1 hF (fun x h1 h2 hx => ?_) (fun x h1 h2 hx => ?_) (fun b hb x h1 h2 hx => ?_),
    hpq.trans hq⟩
  · simp only [GenF.Layouts.Transcript.byteSize, Ent.tr] at h1 h2
    rcases stepW_img hO hx with h | h | h <;> omega
  · simp only [GenF.Layouts.Proof.byteSize, Ent.tr] at h1 h2
    rcases hrq with h0 | ⟨-, h3 | h3⟩
    · simp at h0
    · rcases hoff with h0 | ⟨ho1, ho2⟩ | ⟨c, hc, hc1, hc2⟩
      · simp at h0
      · rcases stepW_img hO hx with h | h | h <;> omega
      · have hcb := hO.blk hc
        simp only [Hole.stop] at hcb
        rcases stepW_img hO hx with h | h | ⟨-, -, h⟩
        · omega
        · omega
        · exact h c (hlv c hc) ⟨by omega, by simp only [Hole.stop]; omega⟩
    · rcases stepW_img hO hx with h | h | h <;> omega
  · have hc := hbl b hb
    have hcb := hO.blk hc
    simp only [Hole.stop] at hcb
    rcases stepW_img hO hx with h | h | ⟨-, -, h⟩
    · omega
    · omega
    · exact h b (hlv b hc) ⟨by omega, by simp only [Hole.stop]; omega⟩

/-- **A buffer of `E`s in a block the call owns is kept by a step** that keeps that block in use. -/
theorem ebuf_step {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {M M' : MachineState} {lv : List Hole} {sp' : Word} (hH : Heap V bs spent M)
    (hF : FrameW (StepW V.env lv sp') M M') {ptr : Word} {cap : Nat} {xs : List E} {b : List Hole}
    (hE : EBuf M ptr cap xs b) (hb : ∀ c ∈ b, c ∈ bs ∧ c ∈ lv) : EBuf M' ptr cap xs b := by
  obtain ⟨hbuf, hle, hlt, hl, he⟩ := hE
  refine ⟨hbuf, hle, hlt, hl, fun k hk => ?_⟩
  have hsl := hO.pre.2.stackLimit_ge
  simp only [List.length_map] at hk
  obtain ⟨h0, h1⟩ := he k (by simpa using hk)
  rcases hbuf with ⟨h0c, -⟩ | ⟨-, c, rfl, hca, hcs⟩
  · simp only [GenF.Layouts.E.byteSize] at h0c; omega
  have hcb := own_block hO hH (hb c (by simp)).1
  have hcl := (hb c (by simp)).2
  have hal := Drop.VecVecForm.le_alignSize (GenF.Layouts.E.byteSize * cap)
  simp only [GenF.Layouts.E.byteSize] at hal hcs hlt
  refine ⟨(hF _ fun hw => ?_).trans h0, (hF _ fun hw => ?_).trans h1⟩
  · simp only [Layouts.E.c0, Layouts.E.byteSize, BitVec.add_zero] at hw
    have e : (ptr + BitVec.ofNat 64 (16 * k)).toNat = ptr.toNat + 16 * k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rcases stepW_img hO hw with h | h | ⟨-, -, h⟩
    · omega
    · omega
    · exact h c hcl ⟨by omega, by simp only [Hole.stop]; omega⟩
  · simp only [Layouts.E.c1, Layouts.E.byteSize] at hw
    have e : (ptr + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8).toNat = ptr.toNat + 16 * k + 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
    rcases stepW_img hO hw with h | h | ⟨-, -, h⟩
    · omega
    · omega
    · exact h c hcl ⟨by omega, by simp only [Hole.stop]; omega⟩

set_option hygiene false in
/-- **The check's word against the Model's**: the product normalized, its three `clmul`s and the projected value's
words opaque. -/
macro "vl_eq" : tactic => `(tactic| (
  simp only [Model.eAdd]
  rw [eMul_mid]
  field_norm
  generalize Model.clmul (r .x24) (M.getMem (muPtr V M + BitVec.ofNat 64 (16 * k + 8) + 18446744073709551608#64) ^^^
    r .x22) = c1
  generalize Model.clmul (r .x20) (M.getMem (muPtr V M + BitVec.ofNat 64 (16 * k + 8)) ^^^ r .x19) = c2
  generalize Model.clmul (r .x20 ^^^ r .x24) (M.getMem (muPtr V M + BitVec.ofNat 64 (16 * k + 8) +
    18446744073709551608#64) ^^^ r .x22 ^^^ (M.getMem (muPtr V M + BitVec.ofNat 64 (16 * k + 8)) ^^^ r .x19)) = c3
  generalize M.getMem (V.sp + 496#64) = p0
  generalize M.getMem (V.sp + 512#64) = p1
  ac_rfl))

/-- **`whenChecked (require P)` passes** where `P` holds. -/
theorem whenChecked_require (P : Prop) [Decidable P] (h : P) (t1 : Model.TState) :
    (Model.TM.whenChecked (Model.TM.require P)).run t1 = some ((), t1) := by
  have e : (Model.TM.require P : Model.TM Unit) = pure () := by
    funext t; simp [Model.TM.require, h]; rfl
  unfold Model.TM.whenChecked
  rw [e]
  show (if t1.checked = true then (pure () : Model.TM Unit) else pure ()).run t1 = _
  split <;> rfl

set_option maxHeartbeats 300000 in
-- one executor run over nine paths: the sum's step, three `clmul`s, the two checks and the free
set_option rv_sym.heap true in
theorem gT1_of (hTK : TrKeepT) : GT1 := by
  intro V L need k r M hO hC hk1 hk2 hk3
  obtain ⟨product, t1, pcap, pptr, bP, bS, sptr, hk, hB, hTr, hIo, h21, h10, h24, h22⟩ := hC
  obtain ⟨hPr, hS1, hck, ⟨scap, h2b0, hEB⟩, h210, h258, h1f0, h200, h228, hRc, h220, h230⟩ := id hIo
  have hp := hO.hp
  have hL := hO.hL
  obtain ⟨nC, hCl, hnC⟩ := hO.callees.2.1
  have hC' := keepAbove hCl
  obtain ⟨nD, hD, hnD⟩ := hO.callees.2.2.2.1
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hB.2.2.2.2.2
  have hFree := Drop.VecVecForm.free_contract hO.hae hD g ((bP ++ bS) ++ V.live)
    ⟨sptr.toNat, alignSize (16 * scap)⟩
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hst := hO.pre.1.2.1
  have hsl := hO.pre.2.stackLimit_ge
  have hstkC : V.env.stackLimit.toNat + nC ≤ V.sp.toNat := by omega
  have hstkD : V.env.stackLimit.toNat + nD ≤ V.sp.toNat := by omega
  have hWs : WindowsH V.env V.sp M := hW.callee (by omega)
  have hal : V.sp.toNat % 16 = 0 := by omega
  have hAl : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans hO.hDA
  -- `mu`'s element `k`
  obtain ⟨-, -, -, -, ⟨-, -, -, -, hkc, hcb, -⟩, hva⟩ := hO.vl
  obtain ⟨-, -, -, -, -, -, -, -, -, hmu16, -⟩ := hva
  obtain ⟨bm, bp, bw, -, hmv, -, -, hcbs⟩ := hkc
  rw [hcbs] at hcb
  have hkm : k < V.c.mu.length := by omega
  have hcv := claim_vec_rd hO hB (off := 0) (by decide) hmv (fun b hb => hcb b (by simp [hb])) hkm
  obtain ⟨e0, e8, hP8, hPlo, hPhi, r0, r1⟩ := hcv
  have hA8 : muPtr V M + BitVec.ofNat 64 (16 * k + 8) + 18446744073709551608#64 =
      muPtr V M + BitVec.ofNat 64 (16 * k) := by
    rw [← BitVec.ofNat_add_ofNat, BitVec.add_assoc, BitVec.add_assoc,
      show (BitVec.ofNat 64 8 + 18446744073709551608#64 : Word) = 0#64 from rfl, BitVec.add_zero]
  have m0 : M.getMem (muPtr V M + BitVec.ofNat 64 (16 * k + 8) + 18446744073709551608#64) =
      (Model.limbs V.c.mu[k]).1 := by rw [hA8]; exact r0
  have m1 : M.getMem (muPtr V M + BitVec.ofNat 64 (16 * k + 8)) = (Model.limbs V.c.mu[k]).2 := r1
  have q0 : (muPtr V M + BitVec.ofNat 64 (16 * k)).toNat = (muPtr V M).toNat + 16 * k := e0
  have q8 : (muPtr V M + BitVec.ofNat 64 (16 * k + 8)).toNat = (muPtr V M).toNat + 16 * k + 8 := e8
  have hP8' : (muPtr V M).toNat % 8 = 0 := hP8
  have hPlo' : 0x20000000 ≤ (muPtr V M).toNat := hPlo
  have hPhi' : (muPtr V M).toNat + 16 * V.c.mu.length ≤ 0x78000000 := hPhi
  have hca60 : M.getMem (V.sp + 96#64) = V.ca := hS1.2.2.1
  have hvr := value_rd hO hB
  have hss := V.env.stat_le_stack
  rw [hO.hae] at hss; simp only [AllocEnv.image] at hss
  have eP : M.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.mu + GenF.Layouts.Vec.ptr)) = muPtr V M := rfl
  -- past the sum: `Σ mu` in `(x22, x19)` after the last element, the check's value
  have hXof : muPtr V M + BitVec.ofNat 64 (16 * k + 8) + 16#64 =
      M.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.mu + GenF.Layouts.Vec.ptr)) + 264#64 →
      Model.limbs (Model.projectedRust V.c.mu product + Model.iotaRust V.shape V.step V.c * Model.sumRust V.c.mu) =
        Model.eAdd (M.getMem (V.sp + 496#64), M.getMem (V.sp + 512#64))
          (Model.eMul (r .x24, r .x20) (M.getMem (muPtr V M + BitVec.ofNat 64 (16 * k + 8) +
            18446744073709551608#64) ^^^ r .x22, M.getMem (muPtr V M + BitVec.ofNat 64 (16 * k + 8)) ^^^ r .x19)) :=
    fun hc1 => by
    rw [eP] at hc1
    have e := congrArg BitVec.toNat hc1
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e
    have ht : V.c.mu.take (k + 1) = V.c.mu := List.take_of_length_le (by omega)
    have hsumF : Model.limbs (Model.sumRust V.c.mu) = (M.getMem (muPtr V M + BitVec.ofNat 64 (16 * k + 8) +
        18446744073709551608#64) ^^^ r .x22, M.getMem (muPtr V M + BitVec.ofNat 64 (16 * k + 8)) ^^^ r .x19) := by
      rw [← ht, sum_take_succ _ hkm]
      simp only [Model.eAdd]
      rw [← h22.1, ← h22.2, ← m0, ← m1, BitVec.xor_comm (r .x22), BitVec.xor_comm (r .x19)]
    rw [← Model.eAdd_eq, ← Model.eMul_eq, hsumF,
      show Model.limbs (Model.projectedRust V.c.mu product) = (M.getMem (V.sp + 496#64), M.getMem (V.sp + 512#64))
        from Prod.ext h1f0.symm h200.symm,
      show Model.limbs (Model.iotaRust V.shape V.step V.c) = (r .x24, r .x20) from Prod.ext h24.1.symm h24.2.symm]
  have hR := And.intro hB.1 (And.intro h21 h10)
  unfold At
  rv_introT hR
  rv_symTH hp stop [930, 1098, 2386] with [hL, hnC, hnD] using [hC', hFree]
  -- the next element
  · have hlt : k + 1 < 16 := by
      by_contra hh
      apply hc
      rw [eP]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine hk1 _ _ hlt ⟨product, t1, pcap, pptr, bP, bS, sptr, hlt, ⟨rfl, hB.2⟩, hTr, hIo, ?_, rfl, h24, ?_⟩
    · rw [Tactic.rf_get_x21]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · unfold LimbsIn
      rw [Tactic.rf_get_x22, Tactic.rf_get_x19, sum_take_succ _ hkm]
      simp only [Model.eAdd]
      rw [← h22.1, ← h22.2, ← m0, ← m1]
      exact ⟨BitVec.xor_comm _ _, BitVec.xor_comm _ _⟩
  · exact hB.2.2.2.1
  · rw [hca60]; exact hvr.2.2.1
  -- the low word differs
  · have hX := hXof hc_1
    obtain ⟨hK3, hB3, hTr3, hIo3, -, -⟩ := keep3 hTK hO hB hTr hIo hret1_14 hret2_14 hret3_14 hret1_18 hret2_18
      hret3_18 hret3_15 hret1_19 hret2_19 hret3_19
    have hv3 := value_rd hO hB3
    refine hk3 _ _ ⟨product, t1, pcap, pptr, bP, bS, sptr, ⟨rfl, hB3.2⟩, hTr3, hIo3, fun heq => hc ?_⟩
    rw [hca60, hv3.1, ← heq, hX]
    vl_eq
  · rw [hca60]; exact hvr.2.2.2.1
  -- the high word differs
  · have hX := hXof hc_1
    obtain ⟨hK3, hB3, hTr3, hIo3, -, -⟩ := keep3 hTK hO hB hTr hIo hret1_14 hret2_14 hret3_14 hret1_18 hret2_18
      hret3_18 hret3_15 hret1_19 hret2_19 hret3_19
    have hv3 := value_rd hO hB3
    refine hk3 _ _ ⟨product, t1, pcap, pptr, bP, bS, sptr, ⟨rfl, hB3.2⟩, hTr3, hIo3, fun heq => hc ?_⟩
    rw [hca60, hv3.2.1, ← heq, hX]
    vl_eq
  all_goals
    have hX := hXof hc_1
    obtain ⟨hK3, hB3, hTr3, hIo3, -, hsl3⟩ := keep3 hTK hO hB hTr hIo hret1_14 hret2_14 hret3_14 hret1_18 hret2_18
      hret3_18 hret3_15 hret1_19 hret2_19 hret3_19
    have hv3 := value_rd hO hB3
    have heq : Model.projectedRust V.c.mu product + Model.iotaRust V.shape V.step V.c * Model.sumRust V.c.mu =
        V.c.value := limbs_inj (Prod.ext (by rw [← hv3.1, ← hca60, ← hc_2, hX]; vl_eq)
          (by rw [← hv3.2.1, ← hca60, ← hc_3, hX]; vl_eq))
    have hPC : PC V product t1 := whenChecked_require _ heq t1
    obtain ⟨hbuf, hle, hlt, hEL⟩ := hEB
    simp only [GenF.Layouts.E.byteSize] at hlt
    have hat3 : AllocAt V.env.alloc m3 g ((bP ++ bS) ++ V.live) := Drop.VecVecForm.allocAt_above hat hK3.low
  -- `segments` empty: nothing to free
  · have hs0 : scap = 0 := by
      have e := congrArg BitVec.toNat ((show M.getMem (V.sp + 688#64) = _ from h2b0).symm.trans hc)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show scap < 2 ^ 64 by omega)] at e
      simpa using e
    have hb0 : bS = [] := by
      rcases hbuf with ⟨-, h⟩ | ⟨hpos, -⟩
      · exact h
      · simp only [GenF.Layouts.E.byteSize, hs0] at hpos; omega
    subst hb0
    rw [List.append_nil] at hB3 hTr3
    have hS3 := hIo3.2.1
    refine hk2 _ _ ⟨product, t1, pcap, pptr, bP, ⟨rfl, hB3.2⟩, hTr3, hIo3.1, hPC, ?_, ?_, ?_, ?_, ?_,
      hS3.2.2.2.2.1, hS3.2.2.1⟩
    · exact hS1.1
    · exact hS1.2.1
    · exact hS1.2.2.2.2.2.1
    · exact hS1.2.2.2.2.2.2.1
    · exact hS1.2.2.2.2.2.2.2
  -- the free's precondition
  · have hs0 : scap ≠ 0 := fun h => hc (by rw [show M.getMem (V.sp + 688#64) = _ from h2b0, h])
    obtain ⟨blk, rfl, hba, hbsz⟩ :
        ∃ blk, bS = [blk] ∧ blk.addr = sptr.toNat ∧ blk.size = alignSize (16 * scap) := by
      rcases hbuf with ⟨h0, -⟩ | ⟨-, b, h1, h2, h3⟩
      · simp only [GenF.Layouts.E.byteSize] at h0; omega
      · exact ⟨b, h1, h2, h3⟩
    obtain ⟨ba, bsz⟩ := blk
    simp only at hba hbsz
    subst hba hbsz
    refine Drop.VecVecForm.freePre_intro hat3 (by simp) ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hAl]; rfl
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
      rw [show M.getMem (V.sp + 528#64) = sptr from h210]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show M.getMem (V.sp + 688#64) = _ from h2b0,
        BitVec.toNat_ofNat]; exact congrArg alignSize (by omega)
  -- the segments freed: to `grind_check(3)`'s call
  · have hs0 : scap ≠ 0 := fun h => hc (by rw [show M.getMem (V.sp + 688#64) = _ from h2b0, h])
    obtain ⟨blk, rfl, hba, hbsz⟩ :
        ∃ blk, bS = [blk] ∧ blk.addr = sptr.toNat ∧ blk.size = alignSize (16 * scap) := by
      rcases hbuf with ⟨h0, -⟩ | ⟨-, b, h1, h2, h3⟩
      · simp only [GenF.Layouts.E.byteSize] at h0; omega
      · exact ⟨b, h1, h2, h3⟩
    obtain ⟨ba, bsz⟩ := blk
    simp only at hba hbsz
    subst hba hbsz
    have hbP : (⟨sptr.toNat, alignSize (16 * scap)⟩ : Hole) ∉ bP := by
      intro h; simp [List.nodup_append] at hnd; exact hnd.2 _ h rfl
    obtain ⟨l', hd, -, -, hA4, hF4⟩ := dealloc_site (offs_of_image hO.hae) hat3
      (b := ⟨sptr.toNat, alignSize (16 * scap)⟩) (by simp)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hAl, hO.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
          rw [show M.getMem (V.sp + 528#64) = sptr from h210])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
          rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show M.getMem (V.sp + 688#64) = _ from h2b0,
            BitVec.toNat_ofNat]; exact congrArg alignSize (by omega))
      hret4_14 hret4_16 (a := L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) (by rw [hAl, hO.hae]; rfl) rfl
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hF4
    have herase : ((bP ++ [(⟨sptr.toNat, alignSize (16 * scap)⟩ : Hole)]) ++ V.live).erase
        ⟨sptr.toNat, alignSize (16 * scap)⟩ = bP ++ V.live := by
      rw [List.erase_append_left _ (by simp), List.erase_append_right _ hbP]; simp
    rw [herase] at hA4 hF4
    set M2 := m4.setMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo)
      (m4.getMem (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo) - r4 .x11) with hM2
    have hlvE : ∀ c ∈ V.live, c ∈ bP ++ V.live := fun c hc => List.mem_append_right _ hc
    have hfs : ∀ off, off < 0x4e0 → M2.getMem (V.sl off) = M.getMem (V.sl off) := fun off ho => by
      have t : (V.sl off).toNat = V.top.toNat - 0x4e0 + off := sl_toNat hO ho
      rw [hF4 _ fun hw => by rcases stepW_img hO hw with h | h | h <;> omega]
      exact hsl3 off ho
    have hH2 : Heap V bP (nsD 47 + ekD (V.c.point.length - V.pb)) M2 := by
      refine ⟨⟨_, hA4, le_trans (Canon.dealloc_hi hat3.1.2.2.1
        (b := ⟨sptr.toNat, alignSize (16 * scap)⟩) (by simp) hd) hhi⟩,
        hnd.sublist (List.sublist_append_left _ _), fun c hc => hbs c (List.mem_append_left _ hc),
        fun c hc a ha => ?_⟩
      refine (hF4 a fun hw => ?_).trans ((hB3.2.2.2.2.2).2.2.2 c hc a ha)
      have hcb := hO.blk hc
      have ha' := ha
      simp only [Hole.Mem, Hole.stop] at ha' hcb
      rcases stepW_img hO hw with h | h | ⟨-, -, h⟩
      · omega
      · omega
      · exact h c (hlvE c hc) ha
    have hsv2 : Saved V M2 := fun j hj => by
      have hj' : j < 13 := by simpa [savedRegs] using hj
      rw [hfs _ (by omega)]; exact hB.2.1 j hj
    have hS2 : V.env.Static M2 := by
      have hlay := V.env.layout
      have hok := V.env.alloc_ok
      unfold AllocEnv.Ok at hok
      rw [hO.hae] at hlay hok; simp only [AllocEnv.image] at hlay hok
      refine V.env.static_setMem hret4_15 ?_
      rw [hAl]; show 2684362760 < _ ∨ _ ≤ 2684362760; omega
    have hB2 : Base V bP (nsD 47 + ekD (V.c.point.length - V.pb)) (fun _ => V.sp) M2 :=
      ⟨rfl, hsv2, FrameW.trans hB3.2.2.1 hF4 (fun a h => StepW.heapW h (fun c hc _ => hlvE c hc)
        (by rw [hO.sp0]; omega)), hS2,
        by rw [hM2, MachineState.code_setMem, hret4_17, hret3_19, hret2_19, hret1_19]; exact hB.2.2.2.2.1, hH2⟩
    have hm4 : ∀ off, off < 0x4e0 → m4.getMem (V.sl off) = M.getMem (V.sl off) := fun off ho => by
      have t : (V.sl off).toNat = V.top.toNat - 0x4e0 + off := sl_toNat hO ho
      rw [← hfs off ho, hM2, MachineState.getMem_setMem_ne]
      intro e
      have e' := congrArg BitVec.toNat e
      rw [hAl, t, show (0xa0002008#64 : Word).toNat = 2684362760 from rfl] at e'
      omega
    have r9 : m4.getMem (V.sp + 64#64) = V.tr := (hm4 0x40 (by decide)).trans hS1.1
    have r8 : m4.getMem (V.sp + 72#64) = V.res := (hm4 0x48 (by decide)).trans hS1.2.1
    have r18 : m4.getMem (V.sp + 80#64) = BitVec.ofNat 64 pcap := (hm4 0x50 (by decide)).trans hS1.2.2.2.2.2.1
    have r20 : m4.getMem (V.sp + 568#64) = 47#64 := (hm4 0x238 (by decide)).trans hS1.2.2.2.2.2.2.2
    have s208 : M2.getMem (V.sl 0x208) = BitVec.ofNat 64 V.shape.depth := (hfs 0x208 (by decide)).trans hS1.2.2.2.2.1
    have s60 : M2.getMem (V.sl 0x60) = V.ca := (hfs 0x60 (by decide)).trans hS1.2.2.1
    have hTr2 := tr_step hTK hO hTr3 hF4 hlvE (le_refl _)
    have hE2 : EBuf M2 pptr pcap product bP :=
      ebuf_step hO hB3.2.2.2.2.2 hF4 hIo3.1.2.2 fun c hc => ⟨by simp [hc], by simp [hc]⟩
    exact hk2 _ _ ⟨product, t1, pcap, pptr, bP, ⟨rfl, hB2.2⟩, hTr2, ⟨hPr.1, hPr.2.1, hE2⟩, hPC, r9, r8, r18,
      hS1.2.2.2.2.2.2.1, r20, s208, s60⟩

end Rv64mc.ProofF.Keccak.VerifyLayer

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.gT1_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.gT1_of
