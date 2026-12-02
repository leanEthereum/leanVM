/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer.ModelB

  **What the parts of `verify_layer` share** (the projected loop's Model steps from V-A's `ModelA`, merged here):
  `funcAcc_succ`, `projAcc_succ`, `projAcc_47` (one more mask, one more term); `evec_read`, `mu_read` (an element
  of a `Vec<E>` kept since the entry, `mu`'s through the claim); `Ok.fr`, `Ok.slot`, `Ok.blk`, `Ok.ca_lt`,
  `hdr_kept_w` (the entry's facts a part reads); the frame's bounds from `Ok` (`Ok.frame`, `sp_toNat`), a frame
  slot's address as a number and its window (`sl_toNat`, `sl_win`); the claim's header and vectors read at a cut
  (`hdr_kept`, `claim_vec_rd`); the Model's prefixes one step on (`rcAcc_succ`, `limbs_sumRust_snoc`, `bit_test`);
  what a callee or a store into the frame keeps (`KeepHi`: only the stack below `top` changed; `base_keep`, `tr_keep`,
  `heap_keep`, `ebuf_keep`, `static_keep`).

  ## Main results

  * `Ok.frame`, `Ok.vl`, `Ok.sp0`, `sp_toNat`, `sl_toNat`, `sl_win`, `live_block`, `own_block`, `live_rd`,
    `hdr_kept`, `claim_vec_rd`
  * `limbs_sumRust_snoc`, `rcAcc_succ`, `bit_test`
  * `KeepHi`, `KeepHi.call`, `KeepHi.store`, `heap_keep`, `base_keep`, `hdr_out`, `tr_keep`, `static_keep`,
    `ebuf_keep`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.Parts
import Rv64mcFaithful.ProofF.Heap.Step
import Rv64mcFaithful.ProofF.Drop.DropGlueVecVecForm
import Rv64mc.Model.Extra.Transcript
import Rv64mcFaithful.ProofF.Keccak.Segments

namespace Rv64mc.ProofF.Keccak.VerifyLayer

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending

theorem sumRust_append (a b : List E) : Model.sumRust (a ++ b) = Model.sumRust a + Model.sumRust b := by
  simp only [Model.sumRust_eq, sumE, List.foldl_append]
  rw [Model.foldl_add_eq_add_sum, Model.foldl_add_eq_add_sum, Model.foldl_add_eq_add_sum]
  simp

theorem sumRust_single (x : E) : Model.sumRust [x] = x := by
  simp [Model.sumRust_eq, sumE]

theorem sumRust_nil : Model.sumRust [] = 0 := by simp [Model.sumRust_eq, sumE]

/-- **One more mask**: the functional of `c` over `k + 1` masks. -/
theorem funcAcc_succ (mu : List E) (c k : Nat) :
    funcAcc mu c (k + 1) =
      if Model.bit64 (Model.rmfeProjectRust.getD k 0#64) c then funcAcc mu c k + mu.getD k 0 else funcAcc mu c k := by
  unfold funcAcc
  rw [List.range_succ, List.filter_append, List.map_append, sumRust_append, List.filter_singleton]
  by_cases h : Model.bit64 (Model.rmfeProjectRust.getD k 0#64) c = true
  · simp only [h, Bool.cond_true, ↓reduceIte, List.map_cons, List.map_nil, sumRust_single]
  · simp only [h, Bool.cond_false, Bool.false_eq_true, ↓reduceIte, List.map_nil, sumRust_nil, add_zero]

/-- **One more mask, on the limbs.** -/
theorem funcAcc_succ_limbs (mu : List E) (c k : Nat) :
    Model.limbs (funcAcc mu c (k + 1)) =
      if Model.bit64 (Model.rmfeProjectRust.getD k 0#64) c then
        Model.eAdd (Model.limbs (funcAcc mu c k)) (Model.limbs (mu.getD k 0))
      else Model.limbs (funcAcc mu c k) := by
  rw [funcAcc_succ]; split <;> simp [Model.eAdd_eq]

/-- **One more term**: the projected value's first `c + 1` terms. -/
theorem projAcc_succ (mu product : List E) (c : Nat) :
    projAcc mu product (c + 1) = projAcc mu product c + funcAcc mu c 16 * product.getD c 0 := by
  unfold projAcc
  rw [List.range_succ, List.map_append, sumRust_append]
  simp [sumRust_single, projTerm, funcAcc]

/-- **The projected loop's end is the Model's projected value.** -/
theorem projAcc_47 (mu product : List E) : projAcc mu product 47 = Model.projectedRust mu product := rfl

/-! ## Reads of the claim -/

open Rv64mc.ProofF.Shared Rv64mc.Heap Rv64mc.Heap.Llff

/-- **An element of an `EVecAtH` in a block kept since `Mo`**: its two limbs read in `M` as in `Mo`, and its
16 bytes inside one of the vector's blocks. -/
theorem evec_read {Mo M : MachineState} {a : Word} {xs : List E} {bs live : List Hole}
    (hv : EVecAtH Mo a (xs.map Model.limbs) bs) (hbs : ∀ b ∈ bs, b ∈ live)
    (hkeep : ∀ b ∈ live, ∀ w : Word, b.Mem w.toNat → M.getMem w = Mo.getMem w)
    {k : Nat} (hk : k < xs.length) :
    M.getMem (Mo.getMem (a + 8#64) + BitVec.ofNat 64 (16 * k)) = (Model.limbs (xs.getD k 0)).1 ∧
      M.getMem (Mo.getMem (a + 8#64) + BitVec.ofNat 64 (16 * k + 8)) = (Model.limbs (xs.getD k 0)).2 ∧
      ∃ b ∈ bs, b.addr = (Mo.getMem (a + 8#64)).toNat ∧
        (Mo.getMem (a + 8#64)).toNat + 16 * k + 16 ≤ b.stop := by
  obtain ⟨cap, ptr, buf, ebs, -, hptr, -, hle, -, hlt, hbuf, hlen, hel, rfl⟩ := hv
  rw [show (8#64 : Word) = BitVec.ofNat 64 GenF.Layouts.Vec.ptr from rfl, hptr]
  simp only [List.length_map] at hle hlen
  have hcap : 0 < 16 * cap := by omega
  obtain ⟨b, rfl, hba, hbs'⟩ : ∃ b, buf = [b] ∧ b.addr = ptr.toNat ∧ b.size = alignSize (16 * cap) := by
    rcases hbuf with ⟨h0, -⟩ | ⟨-, b, h1, h2, h3⟩
    · simp only [GenF.Layouts.E.byteSize] at h0; omega
    · exact ⟨b, h1, h2, h3⟩
  have hsz : 16 * cap ≤ b.size := by
    rw [hbs']; unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by norm_num))
  have hb : b ∈ live := hbs b (by simp)
  obtain ⟨h1, h2⟩ := (hel k (by simpa using hk) (by rw [hlen]; simpa using hk)).1
  have hk' : k < cap := by omega
  have e0 : ptr + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k) + BitVec.ofNat 64 GenF.Layouts.E.c0 =
      ptr + BitVec.ofNat 64 (16 * k) := by simp [GenF.Layouts.E.byteSize, GenF.Layouts.E.c0]
  have e1 : ptr + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k) + BitVec.ofNat 64 GenF.Layouts.E.c1 =
      ptr + BitVec.ofNat 64 (16 * k + 8) := by
    simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c1, BitVec.add_assoc, BitVec.ofNat_add]
  rw [e0] at h1
  rw [e1] at h2
  simp only [GenF.Layouts.E.byteSize] at hlt
  have hm0 : b.Mem (ptr + BitVec.ofNat 64 (16 * k)).toNat := by
    simp only [Hole.Mem, Hole.stop]; rw [toNat_add_ofNat (by omega)]; omega
  have hm1 : b.Mem (ptr + BitVec.ofNat 64 (16 * k + 8)).toNat := by
    simp only [Hole.Mem, Hole.stop]; rw [toNat_add_ofNat (by omega)]; omega
  refine ⟨?_, ?_, b, by simp, hba, by simp only [Hole.stop]; omega⟩
  · rw [hkeep b hb _ hm0, h1]; simp [List.getElem?_eq_getElem hk]
  · rw [hkeep b hb _ hm1, h2]; simp [List.getElem?_eq_getElem hk]

/-! ## The entry and the frame -/

/-- **The frame's bounds**: room for the frame below `top`, `top` in the stack window, 16-aligned. -/
theorem Ok.frame {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (h : Ok V L need) :
    V.env.stackLimit.toNat + 0x4e0 ≤ V.top.toNat ∧ V.top.toNat ≤ 0xc0000000 ∧ V.top.toNat % 16 = 0 ∧
      0xa0000000 ≤ V.env.stackLimit.toNat := by
  obtain ⟨n, -, hn⟩ := h.callees.1
  have hst := h.pre.1.2.1
  exact ⟨by omega, h.pre.2.top_le, h.pre.1.2.2.2.2, h.pre.2.stackLimit_ge⟩

/-- `sp` as a number. -/
theorem sp_toNat {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (h : Ok V L need) :
    V.sp.toNat = V.top.toNat - 0x4e0 := by
  have := h.frame
  exact Heap.toNat_neg rfl (by omega)

/-- A frame slot's address as a number. -/
theorem sl_toNat {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (h : Ok V L need)
    {off : Nat} (ho : off < 0x4e0) : (V.sp + BitVec.ofNat 64 off).toNat = V.top.toNat - 0x4e0 + off := by
  have := h.frame
  rw [BitVec.toNat_add, sp_toNat h, BitVec.toNat_ofNat]; omega

/-- A frame slot's doubleword is in the stack window, 8-aligned. -/
theorem sl_win {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (h : Ok V L need)
    {off : Nat} (ho : off + 8 ≤ 0x4e0) (h8 : off % 8 = 0) :
    inWindow (V.sp + BitVec.ofNat 64 off) 8 = true ∧ (V.sp + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have := h.frame
  rw [inWindow_iff, sl_toNat h (by omega)]
  omega

/-- **The entry's precondition.** -/
theorem Ok.vl {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (h : Ok V L need) :
    VlPre V.env V.t V.bs V.shape V.step V.c V.cbs V.live [] V.τ V.regs V.m := h.pre.1.2.2.2.1.1

/-- The entry's `sp` is `top`. -/
theorem Ok.sp0 {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (h : Ok V L need) :
    V.regs .x2 = V.top := h.pre.1.1.2

section EntryA

variable {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat}


/-- **The frame's numbers**: `sp`, the room below it, the windows. -/
theorem Ok.fr (O : Ok V L need) : V.sp.toNat = V.top.toNat - 0x4e0 ∧
    V.env.stackLimit.toNat + 0x4e0 ≤ V.top.toNat ∧ V.top.toNat ≤ 0xc0000000 ∧ V.top.toNat % 16 = 0 ∧
    V.regs .x2 = V.top := by
  obtain ⟨⟨⟨-, h2⟩, hn, -, -, h16⟩, hw⟩ := O.pre
  obtain ⟨n, -, hn'⟩ := O.callees.1
  have ht := hw.top_le
  refine ⟨Heap.toNat_neg (k := 0x4e0) rfl (by have := hw.stackLimit_ge; omega), by omega, ht, h16, h2⟩

/-- **A slot of the frame** is in the stack window, 8-aligned where its offset is. -/
theorem Ok.slot (O : Ok V L need) {off w : Nat} (h : off + w ≤ 0x4e0) :
    inWindow (V.sp + BitVec.ofNat 64 off) w = true ∧
      (V.sp + BitVec.ofNat 64 off).toNat = V.top.toNat - 0x4e0 + off := by
  obtain ⟨hs, hl, ht, -, -⟩ := O.fr
  have e : (V.sp + BitVec.ofNat 64 off).toNat = V.top.toNat - 0x4e0 + off := by
    rw [toNat_add_ofNat (by omega), hs]
  exact ⟨O.pre.2.stack (by omega) (by omega), e⟩

/-- **The claim's header is kept** at every cut: on the caller's stack (apart from the slot and the transcript) or
in a block in use at the entry. -/
theorem hdr_kept_w (O : Ok V L need) {bs : List Hole} {spent : Nat} {r : Reg → Word} {M : MachineState}
    (hB : Base V bs spent r M) {w : Word} (hw : V.ca.toNat ≤ w.toNat ∧ w.toNat < V.ca.toNat + 88) :
    M.getMem w = V.m.getMem w := by
  obtain ⟨-, -, -, -, ⟨-, hst, hap1, hap2, -⟩, -⟩ := O.vl
  simp only [NextWeights.StableAt, Drop.Claim.HdrAtN, GenF.Layouts.KeccakClaim.byteSize] at hst
  obtain ⟨-, hcase⟩ := hst
  obtain ⟨-, -, hF, -, -, -, -, -, hkeep⟩ := hB
  rcases hcase with ⟨hlo, hhi⟩ | ⟨b, hb, -, hbl, hbh⟩
  · refine hF w fun hW => ?_
    obtain ⟨-, hfl, -, -, h2⟩ := O.fr
    rw [h2] at hlo
    have hsl := V.env.stat_le_stack
    have hlay := V.env.layout
    have hok := V.env.alloc_ok
    unfold AllocEnv.Ok at hok
    simp only [Ent.ca] at hlo hw
    rcases hW with h | h | h | h
    · rw [h2] at h; omega
    · simp only [VlOut, TrOut, Spec.Transcript.Apart, GenF.Layouts.KeccakClaim.byteSize,
        GenF.Layouts.ResultKeccakClaim.byteSize, GenF.Layouts.Transcript.byteSize] at hap1 hap2 h
      rcases h with h | h
      · rcases hap1 with h' | h' <;> omega
      · rcases hap2 with h' | h' <;> omega
    · omega
    · omega
  · exact hkeep b hb w (by simp only [Hole.Mem, Hole.stop, Ent.ca] at hbl hbh hw ⊢; omega)

/-- **A block in use at the entry** lies in the image's heap, 8-aligned. -/
theorem Ok.blk (O : Ok V L need) {b : Hole} (hb : b ∈ V.live) :
    0x20000000 ≤ b.addr ∧ b.stop ≤ 0x78000000 ∧ b.addr % 8 = 0 := by
  obtain ⟨h, hat, -, -⟩ := O.pre.1.2.2.2.1.2
  obtain ⟨hb0, ht, hc, -⟩ := hat.1
  obtain ⟨-, h8, -, hlo, hhi⟩ := hc.block b hb
  rw [hb0, O.hae] at hlo
  rw [ht, O.hae] at hhi
  simp only [AllocEnv.image] at hlo hhi
  exact ⟨hlo, hhi, Nat.mod_eq_zero_of_dvd h8⟩

/-- The claim's header ends below the stack's top. -/
theorem Ok.ca_lt (O : Ok V L need) : V.ca.toNat + 88 ≤ 0xc0000000 := by
  obtain ⟨-, -, -, -, ⟨-, hst, -⟩, -⟩ := O.vl
  simp only [NextWeights.StableAt, Drop.Claim.HdrAtN, GenF.Layouts.KeccakClaim.byteSize] at hst
  obtain ⟨-, ⟨-, h⟩ | ⟨b, hb, -, -, h⟩⟩ := hst
  · exact h
  · have := O.blk hb; simp only [Ent.ca]; omega

/-- **`mu`'s element `k`**, read through the claim's header at a cut: its limbs, its 16 bytes in a window,
8-aligned. -/
theorem mu_read (O : Ok V L need) {bs : List Hole} {spent : Nat} {r : Reg → Word} {M : MachineState}
    (hB : Base V bs spent r M) {k : Nat} (hk : k < 16) :
    M.getMem (M.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.mu + GenF.Layouts.Vec.ptr)) +
        BitVec.ofNat 64 (16 * k)) = (Model.limbs (V.c.mu.getD k 0)).1 ∧
      M.getMem (M.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.mu + GenF.Layouts.Vec.ptr)) +
        BitVec.ofNat 64 (16 * k + 8)) = (Model.limbs (V.c.mu.getD k 0)).2 ∧
      inWindow (M.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.mu + GenF.Layouts.Vec.ptr)) +
        BitVec.ofNat 64 (16 * k)) 8 = true ∧
      inWindow (M.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.mu + GenF.Layouts.Vec.ptr)) +
        BitVec.ofNat 64 (16 * k + 8)) 8 = true ∧
      (M.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.mu + GenF.Layouts.Vec.ptr)) +
        BitVec.ofNat 64 (16 * k)).toNat % 8 = 0 := by
  obtain ⟨-, -, -, -, ⟨-, hst, -, -, hkc, hcb, -⟩, ⟨-, -, -, -, -, -, -, -, -, hmu, -⟩⟩ := O.vl
  obtain ⟨bm, bp, bw, -, hv, -, -, hcbs⟩ := hkc
  rw [hcbs] at hcb
  have hca := O.ca_lt
  have e : V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.mu + GenF.Layouts.Vec.ptr) =
      V.ca + BitVec.ofNat 64 GenF.Layouts.KeccakClaim.mu + 8#64 := by
    simp [GenF.Layouts.KeccakClaim.mu, GenF.Layouts.Vec.ptr]
  have hP : M.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.mu + GenF.Layouts.Vec.ptr)) =
      V.m.getMem (V.ca + BitVec.ofNat 64 GenF.Layouts.KeccakClaim.mu + 8#64) := by
    rw [hdr_kept_w O hB, e]
    rw [toNat_add_ofNat (by simp only [GenF.Layouts.KeccakClaim.mu, GenF.Layouts.Vec.ptr]; omega)]
    simp only [GenF.Layouts.KeccakClaim.mu, GenF.Layouts.Vec.ptr]; omega
  obtain ⟨-, -, -, -, -, ⟨⟨h, hat, -⟩, -, -, hkeep⟩⟩ := hB
  obtain ⟨h0, h1, b, hb, hba, hbs⟩ := evec_read hv (fun b hb => hcb b (by simp [hb])) hkeep (by rw [hmu]; omega)
  rw [hP]
  have hbl : b ∈ V.live := hcb b (by simp [hb])
  obtain ⟨hlo, hhi, h8⟩ := O.blk hbl
  simp only [Hole.stop] at hhi hbs
  have hba' : (V.m.getMem (V.ca + BitVec.ofNat 64 GenF.Layouts.KeccakClaim.mu + 8#64)).toNat = b.addr := hba.symm
  have ht : (V.m.getMem (V.ca + BitVec.ofNat 64 GenF.Layouts.KeccakClaim.mu + 8#64) +
      BitVec.ofNat 64 (16 * k)).toNat = b.addr + 16 * k := by
    rw [toNat_add_ofNat (by omega), hba']
  have ht8 : (V.m.getMem (V.ca + BitVec.ofNat 64 GenF.Layouts.KeccakClaim.mu + 8#64) +
      BitVec.ofNat 64 (16 * k + 8)).toNat = b.addr + 16 * k + 8 := by
    rw [toNat_add_ofNat (by omega), hba']; omega
  refine ⟨h0, h1, ?_, ?_, ?_⟩
  · rw [inWindow_iff, ht]; omega
  · rw [inWindow_iff, ht8]; omega
  · rw [ht]; omega

end EntryA

/-- **A block in use at a cut lies in the image's heap**, 8-aligned. -/
theorem live_block {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {M : MachineState} (hH : Heap V bs spent M) {b : Hole} (hb : b ∈ V.live) :
    0x20000000 ≤ b.addr ∧ b.addr + b.size ≤ 0x78000000 ∧ b.addr % 8 = 0 := by
  obtain ⟨⟨h, hat, -⟩, -⟩ := hH
  have hk := hat.1.2.2.1.block b (List.mem_append_right _ hb)
  have hbot := hat.1.1
  have htp := hat.1.2.1
  have hae := hO.hae
  rw [hae] at hbot htp
  simp only [AllocEnv.image, Hole.stop] at hbot htp hk
  omega

/-- **A word of a block in use at the entry reads as at the entry.** -/
theorem live_rd {V : Ent} {bs : List Hole} {spent : Nat} {M : MachineState} (hH : Heap V bs spent M) {b : Hole}
    (hb : b ∈ V.live) {a : Word} {n : Nat} (ha : a.toNat = n) (h1 : b.addr ≤ n) (h2 : n < b.addr + b.size) :
    M.getMem a = V.m.getMem a :=
  hH.2.2.2 b hb a ⟨by omega, by simp only [Hole.stop]; omega⟩

/-- **The claim's header words are kept** at a cut: on the caller's stack (above every write but the slot and the
transcript, which it misses) or inside a block in use. -/
theorem hdr_kept {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {r : Reg → Word} {M : MachineState} (hB : Base V bs spent r M)
    {k : Nat} (hk : k + 8 ≤ 88) :
    (V.ca + BitVec.ofNat 64 k).toNat = V.ca.toNat + k ∧ (V.ca.toNat + k) % 8 = k % 8 ∧
      M.getMem (V.ca + BitVec.ofNat 64 k) = V.m.getMem (V.ca + BitVec.ofNat 64 k) ∧
      inWindow (V.ca + BitVec.ofNat 64 k) 8 = true := by
  have hca := hO.ca_lt
  simp only [Ent.ca] at hca ⊢
  obtain ⟨-, -, -, -, ⟨-, hst, -⟩, -⟩ := hO.vl
  have hsl := hO.pre.2.stackLimit_ge
  have h8 : (V.regs .x15).toNat % 8 = 0 := hst.1
  have ht : (V.regs .x15 + BitVec.ofNat 64 k).toNat = (V.regs .x15).toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hlo : 0x10000000 ≤ (V.regs .x15).toNat := by
    rcases hst.2 with ⟨h1, -⟩ | ⟨b, hb, -, h1, -⟩
    · rw [hO.sp0] at h1; have := hO.frame; omega
    · have := hO.blk hb; omega
  refine ⟨ht, by omega, hdr_kept_w hO hB (w := V.regs .x15 + BitVec.ofNat 64 k) ⟨by simp only [Ent.ca]; omega,
    by simp only [Ent.ca]; omega⟩, ?_⟩
  rw [inWindow_iff, ht]
  rcases hst.2 with ⟨h1, -⟩ | ⟨b, hb, -, h1, h2⟩
  · rw [hO.sp0] at h1; have := hO.frame; omega
  · have := hO.blk hb; simp only [Hole.stop, GenF.Layouts.KeccakClaim.byteSize] at h2 this ⊢; omega

/-- **An element of one of the claim's vectors at a cut**: the vector at `ca + off` (its header at the entry an
`EVecAtH` of `xs`, its blocks in use), its pointer `P` as the cut's memory has it; element `z`'s two words at
`P + 16 z` and `P + 16 z + 8`, in a window, as at the entry. -/
theorem claim_vec_rd {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {r : Reg → Word} {M : MachineState} (hB : Base V bs spent r M)
    {off : Nat} (hoff : off + 24 ≤ 88) {xs : List E} {bv : List Hole}
    (hx : EVecAtH V.m (V.ca + BitVec.ofNat 64 off) (xs.map Model.limbs) bv) (hbv : ∀ b ∈ bv, b ∈ V.live)
    {z : Nat} (hz : z < xs.length) :
    let P := M.getMem (V.ca + BitVec.ofNat 64 (off + 8))
    (P + BitVec.ofNat 64 (16 * z)).toNat = P.toNat + 16 * z ∧
      (P + BitVec.ofNat 64 (16 * z + 8)).toNat = P.toNat + 16 * z + 8 ∧ P.toNat % 8 = 0 ∧
      0x20000000 ≤ P.toNat ∧ P.toNat + 16 * xs.length ≤ 0x78000000 ∧
      M.getMem (P + BitVec.ofNat 64 (16 * z)) = (Model.limbs (xs[z]'hz)).1 ∧
      M.getMem (P + BitVec.ofNat 64 (16 * z + 8)) = (Model.limbs (xs[z]'hz)).2 := by
  intro P
  obtain ⟨cap, ptr, buf, ebs, -, hptr, -, hle, hcl, hpc, hbuf, hel, helem, hbv'⟩ := hx
  simp only [List.length_map] at hle hel
  have hP : P = ptr := by
    have e : V.ca + BitVec.ofNat 64 off + BitVec.ofNat 64 Layouts.Vec.ptr = V.ca + BitVec.ofNat 64 (off + 8) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
    rw [e] at hptr
    rw [← hptr]; exact (hdr_kept hO hB (k := off + 8) (by omega)).2.2.1
  obtain ⟨hb0, -⟩ | ⟨-, b, rfl, hba, hbs⟩ := hbuf
  · simp only [GenF.Layouts.E.byteSize] at hb0; omega
  have hbl : b ∈ V.live := hbv b (by rw [hbv']; simp)
  have hlb := live_block hO hB.2.2.2.2.2 hbl
  have hal := Drop.VecVecForm.le_alignSize (GenF.Layouts.E.byteSize * cap)
  simp only [GenF.Layouts.E.byteSize] at hal hbs hpc
  have hpt : P.toNat = ptr.toNat := by rw [hP]
  have e0 : (P + BitVec.ofNat 64 (16 * z)).toNat = P.toNat + 16 * z := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e8 : (P + BitVec.ofNat 64 (16 * z + 8)).toNat = P.toNat + 16 * z + 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨⟨h0, h1⟩, -⟩ := helem z (by simpa using hz) (by omega)
  simp only [List.getElem_map, GenF.Layouts.E.c0, GenF.Layouts.E.c1, GenF.Layouts.E.byteSize] at h0 h1
  rw [BitVec.add_zero] at h0
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat] at h1
  refine ⟨e0, e8, by omega, by omega, by omega, ?_, ?_⟩
  · rw [live_rd hB.2.2.2.2.2 hbl e0 (by omega) (by omega), hP, h0]
  · rw [live_rd hB.2.2.2.2.2 hbl e8 (by omega) (by omega), hP, h1]

/-! ## The Model's prefixes, one step -/

/-- **A sum's limbs, one more term.** -/
theorem limbs_sumRust_snoc (xs : List E) (y : E) :
    Model.limbs (Model.sumRust (xs ++ [y])) = Model.eAdd (Model.limbs (Model.sumRust xs)) (Model.limbs y) := by
  simp [Model.sumRust, Model.eSum, List.foldl_append, Model.limbs_ofLimbsW]

/-- **`rcAcc`, one more position**: the position's weight added where the constant's bit is set. -/
theorem rcAcc_succ (w : List E) (c : Word) (z : Nat) :
    Model.limbs (rcAcc w c (z + 1)) = if Model.bit64 c z then
      Model.eAdd (Model.limbs (rcAcc w c z)) (Model.limbs (w.getD z 0)) else Model.limbs (rcAcc w c z) := by
  unfold rcAcc
  rw [List.range_succ, List.filter_append]
  by_cases h : Model.bit64 c z
  · simp only [h, List.filter_cons, List.filter_nil, ite_true, List.map_append, List.map_cons, List.map_nil]
    exact limbs_sumRust_snoc _ _
  · simp [h]

/-- **The code's bit test** (`(c >> (z & 63)) & 1`) is the Model's `bit64`, for `z < 64`. -/
theorem bit_test (c : Word) {z : Nat} (hz : z < 64) :
    (c >>> (BitVec.ofNat 64 z &&& 63#64).toNat &&& 1#64 = 0#64) ↔ Model.bit64 c z = false := by
  have e : (BitVec.ofNat 64 z &&& 63#64).toNat = z := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    show z &&& (2 ^ 6 - 1) = z
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hz]
  rw [e, Model.bit64]
  have h1 : ((c >>> z &&& 1#64).toNat = 0 ∨ (c >>> z &&& 1#64).toNat = 1) := by
    rw [BitVec.toNat_and]; simp only [BitVec.toNat_ofNat]
    have := Nat.and_le_right (n := (c >>> z).toNat) (m := 1 % 2 ^ 64); omega
  constructor
  · intro h; rw [h]; decide
  · intro h
    rcases h1 with h1 | h1
    · exact BitVec.eq_of_toNat_eq (by simpa using h1)
    · have : c >>> z &&& 1#64 = 1#64 := BitVec.eq_of_toNat_eq (by simpa using h1)
      rw [this] at h; simp at h

/-! ## What a callee or a store into the frame keeps -/

/-- **Only the stack below `top` changed** between `M` and `M'` (a callee's frame, the call's own frame). -/
def KeepHi (V : Ent) (M M' : MachineState) : Prop :=
  ∀ a : Word, ¬ (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.top.toNat) → M'.getMem a = M.getMem a

theorem KeepHi.trans {V : Ent} {M M1 M2 : MachineState} (h1 : KeepHi V M M1) (h2 : KeepHi V M1 M2) :
    KeepHi V M M2 := fun a ha => (h2 a ha).trans (h1 a ha)

/-- A callee entered at `sp` writing only its stack. -/
theorem KeepHi.call {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {M M' : MachineState} (hk : ∀ a, ¬ StackW V.env V.sp (fun _ => False) a → M'.getMem a = M.getMem a) :
    KeepHi V M M' := fun a ha => hk a fun hw => by
  have := hO.frame
  rcases hw with ⟨h1, h2⟩ | h
  · exact ha ⟨h1, by rw [sp_toNat hO] at h2; omega⟩
  · exact h.elim

/-- A store into the call's frame. -/
theorem KeepHi.store {V : Ent} {M : MachineState} {a v : Word} (h1 : V.env.stackLimit.toNat ≤ a.toNat)
    (h2 : a.toNat < V.top.toNat) : KeepHi V M (M.setMem a v) := fun _b hb =>
  MachineState.getMem_setMem_ne fun e => hb (e ▸ ⟨h1, h2⟩)

theorem KeepHi.low {V : Ent} {M M' : MachineState} (h : KeepHi V M M') :
    ∀ a : Word, a.toNat < V.env.stackLimit.toNat → M'.getMem a = M.getMem a := fun a ha => h a fun h' => by omega

/-- **The heap at a cut is kept.** -/
theorem heap_keep {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {M M' : MachineState} (hH : Heap V bs spent M) (h : KeepHi V M M') :
    Heap V bs spent M' := by
  have hsl := hO.pre.2.stackLimit_ge
  obtain ⟨⟨hh, hat, hhi⟩, hnd, hfr, hlv⟩ := id hH
  refine ⟨⟨hh, Drop.VecVecForm.allocAt_above hat h.low, hhi⟩, hnd, hfr, fun b hb a ha => ?_⟩
  have hl := live_block hO hH hb
  rw [h a fun h' => by simp only [Hole.Mem, Hole.stop] at ha; omega]
  exact hlv b hb a ha

/-- **Every cut's common part is kept**, given the new memory's static data, code and saved registers. -/
theorem base_keep {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {r r' : Reg → Word} {M M' : MachineState} (hB : Base V bs spent r M)
    (h : KeepHi V M M') (hs : V.env.Static M') (hc : M'.code = M.code) (hsv : Saved V M') (h2 : r' .x2 = V.sp) :
    Base V bs spent r' M' :=
  ⟨h2, hsv, fun a ha => (h a fun hst => ha (Or.inl ⟨hst.1, by rw [hO.sp0]; exact hst.2⟩)).trans (hB.2.2.1 a ha),
    hs, hc.trans hB.2.2.2.2.1, heap_keep hO hB.2.2.2.2.2 h⟩

/-- `[x, x + n)` where `HdrAtN` puts it, below `stackLimit` or at or above `top`: outside the call's stack. -/
theorem hdr_out {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {M : MachineState} (hH : Heap V bs spent M) {x n : Nat}
    (h : Drop.Claim.HdrAtN V.live [] V.top x n) {w : Word} (hw1 : x ≤ w.toNat) (hw2 : w.toNat < x + n) :
    ¬ (V.env.stackLimit.toNat ≤ w.toNat ∧ w.toNat < V.top.toNat) := by
  have hsl := hO.pre.2.stackLimit_ge
  rcases h.2 with ⟨h1, -⟩ | ⟨b, hb, -, h1, h2⟩
  · omega
  · have := live_block hO hH hb; simp only [Hole.stop] at h2; omega

/-- **T's announced `TranscriptAtH.keep`** (`Shared/Lemmas/Transcript.lean`, not landed yet), as a hypothesis
(WFcommon 7: no private copy): a transcript is kept under a frame `W` that misses its 360 bytes, its `Proof`'s 48
bytes and the blocks the proof owns (each from its address rounded down to a doubleword). -/
def TrKeepT : Prop :=
  ∀ (env : EnvH) (M M' : MachineState) (a : Word) (t : Model.TState) (bs : List Hole) (W : Word → Prop),
    TranscriptAtH env M a t bs → FrameW W M M' →
    (∀ x : Word, a.toNat ≤ x.toNat → x.toNat < a.toNat + GenF.Layouts.Transcript.byteSize → ¬ W x) →
    (∀ x : Word, (proofAddr M a).toNat / 8 * 8 ≤ x.toNat →
      x.toNat < (proofAddr M a).toNat + GenF.Layouts.Proof.byteSize → ¬ W x) →
    (∀ b ∈ bs, ∀ x : Word, b.addr / 8 * 8 ≤ x.toNat → x.toNat < b.addr + b.size → ¬ W x) →
    TranscriptAtH env M' a t bs

/-- **The transcript at a cut is kept** where only the stack below `top` changed: it is on the caller's stack, its
`Proof` off the call's stack (`ReadOk`), its blocks in the heap. -/
theorem tr_keep (hTK : TrKeepT) {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat}
    (hO : Ok V L need) {bs : List Hole} {tk : Model.TState} {M M' : MachineState} (hT : Tr V bs tk M)
    (h : KeepHi V M M') : Tr V bs tk M' := by
  obtain ⟨-, -, ⟨-, ⟨-, -, hrq, -⟩, -⟩, ⟨htr1, htr2⟩, -, -⟩ := hO.vl
  rw [hO.sp0] at htr1 hrq
  have hfr := hO.frame
  have hwf := hO.pre.2.winFacts
  unfold WinFacts at hwf
  obtain ⟨hT1, hq⟩ := hT
  simp only [Ent.tr] at hq ⊢
  rw [← hq] at hrq
  unfold BytecodeNew.ReadOk at hrq
  simp only [GenF.Layouts.Proof.byteSize, GenF.Layouts.Transcript.byteSize] at hrq htr2
  have hW : FrameW (fun a => V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.top.toNat) M M' := h
  have hpq : proofAddr M' (V.regs .x11) = proofAddr M (V.regs .x11) := by
    unfold proofAddr
    refine h _ fun hx => ?_
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hx
    simp only [GenF.Layouts.Transcript.proof] at hx; omega
  refine ⟨hTK _ _ _ _ _ _ _ hT1 hW (fun x h1 h2 hx => ?_) (fun x h1 h2 hx => ?_) (fun b hb x h1 h2 hx => ?_),
    hpq.trans hq⟩
  · simp only [GenF.Layouts.Transcript.byteSize, Ent.tr] at h1 h2; omega
  · simp only [GenF.Layouts.Proof.byteSize, Ent.tr] at h1 h2
    rcases hrq with h0 | ⟨hw, h3 | h3⟩
    · simp at h0
    · omega
    · omega
  · have := (hT1.proof.heap b hb)
    unfold InHeapB at this; omega

/-- **A block the call owns at a cut lies in the image's heap.** -/
theorem own_block {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {M : MachineState} (hH : Heap V bs spent M) {b : Hole} (hb : b ∈ bs) :
    0x20000000 ≤ b.addr ∧ b.addr + b.size ≤ 0x78000000 ∧ b.addr % 8 = 0 := by
  obtain ⟨⟨h, hat, -⟩, -⟩ := hH
  have hk := hat.1.2.2.1.block b (List.mem_append_left _ hb)
  have hbot := hat.1.1
  have htp := hat.1.2.1
  have hae := hO.hae
  rw [hae] at hbot htp
  simp only [AllocEnv.image, Hole.stop] at hbot htp hk
  omega

/-- **The static data are kept.** -/
theorem static_keep {V : Ent} {M M' : MachineState} (hs : V.env.Static M) (h : KeepHi V M M') : V.env.Static M' :=
  V.env.static_frame M M' (fun a _ ha => h.low a (by have := V.env.layout; omega)) hs

/-- **A buffer of `E`s in a block the call owns is kept.** -/
theorem ebuf_keep {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {M M' : MachineState} (hH : Heap V bs spent M) (h : KeepHi V M M')
    {ptr : Word} {cap : Nat} {xs : List E} {b : List Hole} (hE : EBuf M ptr cap xs b) (hb : ∀ c ∈ b, c ∈ bs) :
    EBuf M' ptr cap xs b := by
  obtain ⟨hbuf, hle, hlt, hl, he⟩ := hE
  refine ⟨hbuf, hle, hlt, hl, fun k hk => ?_⟩
  have hsl := hO.pre.2.stackLimit_ge
  simp only [List.length_map] at hk
  obtain ⟨h0, h1⟩ := he k (by simpa using hk)
  rcases hbuf with ⟨h0c, -⟩ | ⟨-, c, rfl, hca, hcs⟩
  · simp only [GenF.Layouts.E.byteSize] at h0c; omega
  have hcb := own_block hO hH (hb c (by simp))
  have hal := Drop.VecVecForm.le_alignSize (GenF.Layouts.E.byteSize * cap)
  simp only [GenF.Layouts.E.byteSize] at hal hcs hlt
  refine ⟨(h _ fun hw => ?_).trans h0, (h _ fun hw => ?_).trans h1⟩
  · simp only [Layouts.E.c0, Layouts.E.byteSize, BitVec.add_zero, BitVec.toNat_add,
      BitVec.toNat_ofNat] at hw
    omega
  · simp only [Layouts.E.c1, Layouts.E.byteSize, BitVec.toNat_add, BitVec.toNat_ofNat] at hw
    omega

/-! ## `iota`'s segments -/

/-- **A segment's round constant is in the table**: for `seg < segments` at `1 ≤ depth ≤ 24`,
`(seg + 1) · depth ≤ 24`. -/
theorem seg_depth_le {l d seg : Nat} (h1 : 1 ≤ d) (h24 : d ≤ 24)
    (hs : seg < (⟨l, d⟩ : Model.KeccakShape).segments) : (seg + 1) * d ≤ 24 := by
  rw [Segments.segments_cases _ _ (by omega)] at hs
  interval_cases d <;> simp at hs <;> omega

/-- **The eq kernel's length**, below 64 coordinates. -/
theorem eqKernelRust_length {xs : List E} (h : xs.length < 64) : (Model.eqKernelRust xs).length = 2 ^ xs.length := by
  rw [Model.eqKernelRust_eq _ h, Model.eqKernel_length]

/-- **`iota` over the segments it visits is the Model's**: `zip`'s `take` stops at the kernel's length. -/
theorem iotaAcc_nseg (V : Ent) (h : V.c.point.length - V.pb < 64) :
    iotaAcc V.shape V.step V.c V.nseg = Model.iotaRust V.shape V.step V.c := by
  have hl : (Model.eqKernelRust (V.c.point.drop V.shape.packBits)).zipIdx.length =
      2 ^ (V.c.point.length - V.shape.packBits) := by
    rw [List.length_zipIdx, eqKernelRust_length (by simpa using (show V.c.point.length - V.shape.packBits < 64 from h)),
      List.length_drop]
  unfold iotaAcc Model.iotaRust Ent.nseg Ent.pb
  rw [show V.shape.logSteps - 4 = V.shape.packBits from rfl, ← hl, ← List.take_take, List.take_length]
  rfl

/-- The frame slots `Io` reads. -/
def ioSlots : List Nat :=
  [0x40, 0x48, 0x60, 0x1f8, 0x208, 0x50, 0x58, 0x238, 0x2b0, 0x210, 0x258, 0x1f0, 0x200, 0x228, 0x218, 0x220, 0x230]

/-- **`iota`'s state kept**, given its slots and the weights' pointer word kept, and only the stack below `top`
changed (its buffers are blocks the call owns, the round constants' table is below `stackLimit`). -/
theorem io_keep {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {product : List E} {t1 : Model.TState} {pcap : Nat} {pptr : Word} {bP bS : List Hole} {sptr : Word}
    {spent : Nat} {M M' : MachineState} (hH : Heap V (bP ++ bS) spent M) (hK : KeepHi V M M')
    (hio : Io V product t1 pcap pptr bP bS sptr M)
    (hsl : ∀ off ∈ ioSlots, M'.getMem (V.sl off) = M.getMem (V.sl off))
    (hca : M'.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.weights + GenF.Layouts.Vec.ptr)) =
      M.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.weights + GenF.Layouts.Vec.ptr))) :
    Io V product t1 pcap pptr bP bS sptr M' := by
  obtain ⟨⟨hp1, hp2, hp3⟩, ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, hck, ⟨scap, h2b0, hEB⟩, h210, h258, h1f0, h200, h228,
    ⟨r1, r2, r3, r4⟩, h220, h230⟩ := hio
  have k : ∀ off ∈ ioSlots, M'.getMem (V.sl off) = M.getMem (V.sl off) := hsl
  simp only [ioSlots, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at k
  obtain ⟨k40, k48, k60, k1f8, k208, k50, k58, k238, k2b0, k210, k258, k1f0, k200, k228, k218, k220, k230⟩ := k
  refine ⟨⟨hp1, hp2, ebuf_keep hO hH hK hp3 fun c hc => List.mem_append_left _ hc⟩,
    ⟨k40.trans a1, k48.trans a2, k60.trans a3, k1f8.trans a4, k208.trans a5, k50.trans a6, k58.trans a7,
      k238.trans a8⟩, hck, ⟨scap, k2b0.trans h2b0, ebuf_keep hO hH hK hEB fun c hc => List.mem_append_right _ hc⟩,
    k210.trans h210, k258.trans h258, k1f0.trans h1f0, k200.trans h200, k228.trans h228, ?_, ?_, k230.trans h230⟩
  · rw [k218]
    refine ⟨r1, r2, r3, fun j hj => (hK.low _ ?_).trans (r4 j hj)⟩
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · rw [k220, h220, hca]

end Rv64mc.ProofF.Keccak.VerifyLayer
