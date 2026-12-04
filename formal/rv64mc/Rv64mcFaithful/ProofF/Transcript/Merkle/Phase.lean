/-
  Rv64mcFaithful.ProofF.Transcript.Merkle.Phase

  **The phase `merkle` reads, in memory.** Element `k` of a `Vec` lies inside its buffer's block, one of the blocks
  the `Vec` owns, with the blocks it owns among them (`VecAtH.elemBlk`); so the phase's header (`hdr_facts`) and each
  path (`path_facts`) lie inside blocks of the proof, which no part writes (`blk_keep`: every word of a proof block is
  the entry's at every cut).

  ## Main results

  * `VecAtH.elemBlk`, `blk_keep`, `hdr_facts`, `path_facts`, `hdr_keep`
-/

import Rv64mcFaithful.ProofF.Transcript.Merkle.Keep

namespace Rv64mc.ProofF.Transcript.Merkle

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.ProofF.Transcript.NextScalars (Cx)

/-- **Element `k` of a `Vec`** at the header's pointer plus `sz k`, inside the buffer's block (one of the blocks the
`Vec` owns), the blocks the element owns among them. -/
theorem VecAtH.elemBlk {α : Type} {sz : Nat} {El : MachineState → Word → α → List Hole → Prop} {M : MachineState}
    {a : Word} {xs : List α} {bs : List Hole} (h : VecAtH sz El M a xs bs) {k : Nat} (hk : k < xs.length)
    (hsz : 0 < sz) :
    ∃ b ∈ bs, ∃ eb, (∀ c ∈ eb, c ∈ bs) ∧
      El M (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) + BitVec.ofNat 64 (sz * k)) xs[k] eb ∧
      b.addr = (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr)).toNat ∧
      (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr)).toNat + sz * (k + 1) ≤ b.addr + b.size ∧
      (M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr)).toNat + sz * xs.length < 2 ^ 64 := by
  obtain ⟨cap, ptr, buf, ebs, -, hp, -, hle, -, hw, hb, hlen, he, rfl⟩ := h
  rw [hp]
  rcases hb with ⟨h0, -⟩ | ⟨-, b, rfl, ha, hs⟩
  · rcases Nat.mul_eq_zero.1 h0 with h | h <;> omega
  have hal := le_alignSize (sz * cap)
  refine ⟨b, List.mem_cons_self .., ebs[k]'(by omega), fun c hc => ?_, he k hk (by omega), ha, ?_, ?_⟩
  · exact List.mem_cons_of_mem _ (List.mem_flatten.2 ⟨_, List.getElem_mem _, hc⟩)
  · rw [hs, ha]
    have : sz * (k + 1) ≤ sz * cap := Nat.mul_le_mul_left _ (by omega)
    omega
  · have : sz * xs.length ≤ sz * cap := Nat.mul_le_mul_left _ hle
    omega

variable {X : Ctx} {need : Nat}

/-- **A proof block is the entry's at every cut**: in use, inside the heap, apart from the slot and the transcript,
so outside the entry's write set. -/
theorem blk_keep (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {r : Reg → Word} {M : MachineState}
    (F : Fr X r M) {b : Hole} (hb : b ∈ X.bs) {y : Word} (h1 : b.addr ≤ y.toNat) (h2 : y.toNat < b.addr + b.size) :
    M.getMem y = X.m.getMem y := by
  refine F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 y fun hw => ?_
  have hw' := O.win.winFacts
  unfold WinFacts at hw'
  obtain ⟨hb1, hb2, -⟩ := F.1.2.1.2.1.1.proof.heap b hb
  have hba := C.bsa b hb
  rcases hw with ⟨hs1, -⟩ | hw | ⟨hs1, hs2⟩ | ⟨-, -, hp⟩
  · omega
  · rcases hw with ⟨ho1, ho2⟩ | ⟨ho1, ho2⟩
    · simp only [GenF.Layouts.ResultVecE.byteSize] at ho2; omega
    · simp only [GenF.Layouts.Transcript.byteSize] at ho2; omega
  · omega
  · exact hp ⟨b, C.bl b hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **The phase's header** (labels 23 to 29) inside a proof block, the phase there owning blocks of the proof. -/
theorem hdr_facts (hT : TranscriptAtH X.env X.m (X.regs .x11) X.t X.bs)
    (hph : X.t.proof.openings[X.t.openingOffset]? = some X.phase) :
    (∃ b ∈ X.bs, b.addr ≤ X.hdr.toNat ∧ X.hdr.toNat + 24 ≤ b.addr + b.size ∧ X.hdr.toNat % 8 = 0) ∧
      ∃ eb, (∀ c ∈ eb, c ∈ X.bs) ∧ PhaseAtH X.m X.hdr X.phase eb := by
  obtain ⟨bst, bop, -, hop, hbs⟩ := hT.proof.parts
  have hlt := (List.getElem?_eq_some_iff.1 hph).1
  have hel := (List.getElem?_eq_some_iff.1 hph).2
  obtain ⟨b, hb, eb, heb, hE, hba, hbe, hnw⟩ := VecAtH.elemBlk hop hlt (by decide)
  have e : proofAddr X.m (X.regs .x11) + BitVec.ofNat 64 GenF.Layouts.Proof.merkle_openings +
      BitVec.ofNat 64 GenF.Layouts.Vec.ptr = X.q + 32#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [e, hel] at hE
  rw [e] at hba hbe hnw
  simp only [GenF.Layouts.Vec.byteSize] at hbe hnw
  have hq := hT.proof.nowrap
  have hw : X.hdr.toNat = (X.m.getMem (X.q + 32#64)).toNat + 24 * X.t.openingOffset := by
    unfold Ctx.hdr; rw [toNat_add_lt (by omega)]
  have hb' : b ∈ X.bs := hbs ▸ List.mem_append_right _ hb
  have := (hT.proof.heap b hb').2.2
  refine ⟨⟨b, hb', by omega, by rw [hw]; omega, by rw [hw]; omega⟩, eb,
    fun c hc => hbs ▸ List.mem_append_right _ (heb c hc), hE⟩

/-- **The phase's count and paths** (labels 28, 29; path `k` at `pp + 56 k`, inside a proof block, owning blocks of
the proof). -/
theorem path_facts (hT : TranscriptAtH X.env X.m (X.regs .x11) X.t X.bs)
    (hph : X.t.proof.openings[X.t.openingOffset]? = some X.phase) :
    X.m.getMem (X.hdr + 16#64) = BitVec.ofNat 64 X.n ∧ X.pp.toNat + 56 * X.n < 2 ^ 64 ∧
      ∀ k (hk : k < X.n), (∃ b ∈ X.bs, b.addr ≤ (X.path k).toNat ∧ (X.path k).toNat + 56 ≤ b.addr + b.size) ∧
        (X.path k).toNat = X.pp.toNat + 56 * k ∧
        ∃ pb, (∀ c ∈ pb, c ∈ X.bs) ∧ PathAtH X.m (X.path k) (X.phase[k]'(by simpa [Ctx.n, Ctx.paths] using hk)) pb := by
  obtain ⟨-, eb, heb, hP⟩ := hdr_facts hT hph
  have hn : X.n = X.phase.length := by simp [Ctx.n, Ctx.paths]
  refine ⟨by rw [hn]; exact hP.len_eq, ?_, fun k hk => ?_⟩
  · rcases Nat.eq_zero_or_pos X.n with h0 | h0
    · rw [h0]; exact X.pp.isLt
    · obtain ⟨-, -, -, -, -, -, -, hnw⟩ := VecAtH.elemBlk hP (k := 0) (by omega) (by decide)
      rw [hn]; exact hnw
  · rw [hn] at hk
    obtain ⟨b, hb, pb, hpb, hE, hba, hbe, hnw⟩ := VecAtH.elemBlk hP hk (by decide)
    have epp : X.m.getMem (X.hdr + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = X.pp := rfl
    simp only [GenF.Layouts.MerklePath.byteSize, epp] at hbe hnw hE hba
    have e : (X.path k).toNat = X.pp.toNat + 56 * k := by
      unfold Ctx.path; rw [toNat_add_lt (by have : 56 * k ≤ 56 * X.phase.length := Nat.mul_le_mul_left _ hk.le; omega)]
    refine ⟨⟨b, heb b hb, by omega, by omega⟩, e, pb, fun c hc => heb c (hpb c hc), hE⟩

/-- **The phase's header at a cut**: the paths' buffer and count are the entry's (the header lies in a proof
block). -/
theorem hdr_keep (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {r : Reg → Word} {M : MachineState}
    (F : Fr X r M) (hph : X.t.proof.openings[X.t.openingOffset]? = some X.phase) :
    M.getMem (X.hdr + 8#64) = X.pp ∧ M.getMem (X.hdr + 16#64) = BitVec.ofNat 64 X.n ∧
      X.pp.toNat + 56 * X.n < 2 ^ 64 ∧ X.hdr.toNat % 8 = 0 ∧ X.env.alloc.bottom ≤ X.hdr.toNat ∧
      X.hdr.toNat + 24 ≤ X.env.alloc.top := by
  have hT := F.1.2.1.2.1.1
  obtain ⟨⟨b, hb, h1, h2, h8⟩, -⟩ := hdr_facts hT hph
  obtain ⟨hl, hnw, -⟩ := path_facts hT hph
  obtain ⟨hb1, hb2, -⟩ := hT.proof.heap b hb
  have hw' := O.win.winFacts
  unfold WinFacts at hw'
  refine ⟨(blk_keep O C F hb (by rw [toNat_add_lt (by omega)]; omega) (by rw [toNat_add_lt (by omega)]; omega)),
    (blk_keep O C F hb (by rw [toNat_add_lt (by omega)]; omega) (by rw [toNat_add_lt (by omega)]; omega)).trans hl,
    hnw, h8, by omega, by omega⟩

end Rv64mc.ProofF.Transcript.Merkle
