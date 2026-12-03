/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PR

  **V-R of `verify_layer`** (`GR`, labels 300 to 360 and 1737 to 1745): `segments = eq_kernel(&point[pack_bits..])`,
  the inlined `KeccakShape::segments()` (a cascade of comparisons on `depth`, `Segments.segments_cases`), and the
  frame stores that set up `iota`'s loop (`Io`). Cut in three: the call (labels 300 to 313, to `R314`), the
  cascade (314 to 341, to `R342`), the stores (342 to 360, to `C421` at segment 0). The transcript is kept across
  `eq_kernel` by T's announced `TranscriptAtH.keep` (`TrKeepT`).

  ## Main definitions

  * `R314`, `R342`

  ## Main results

  * `point_slice`, `r1`, `r2`, `r3`, `gR_of`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PZ
import Rv64mcFaithful.ProofF.Keccak.Segments

namespace Rv64mc.ProofF.Keccak.VerifyLayer

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap

/-- **Label 314, `eq_kernel`'s return**: its vector at the scratch slot `0x2b0` (block `bS`), the projected value's
high limb spilled at `0x200` (label 306), its low limb still in `x8`. -/
def R314 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP bS, Base V (bP ++ bS) (nsD 47 + ekD (V.c.point.length - V.pb)) r M ∧
    Tr V (bP ++ bS) t1 M ∧ Prod V product t1 pcap pptr bP M ∧ Sl1 V M pcap pptr ∧ V.t.checked ∧
    M.getMem (V.sl 0x258) = 16#64 ∧ r .x21 = muPtr V M ∧
    r .x8 = (Model.limbs (Model.projectedRust V.c.mu product)).1 ∧
    M.getMem (V.sl 0x200) = (Model.limbs (Model.projectedRust V.c.mu product)).2 ∧
    EVecAtH M (V.sl 0x2b0) ((Model.eqKernelRust (V.c.point.drop V.pb)).map Model.limbs) bS

/-- **The claim's point and weights headers** at a cut: the point's length and pointer words, the weights' pointer
and length words, each in a window and 8-aligned. -/
theorem claim_hdr {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {r : Reg → Word} {M : MachineState} (hB : Base V bs spent r M) :
    M.getMem (V.ca + 40#64) = BitVec.ofNat 64 V.c.point.length ∧
      M.getMem (V.ca + 64#64) = BitVec.ofNat 64 V.c.weights.length ∧
      inWindow (V.ca + 32#64) 8 = true ∧ (V.ca + 32#64).toNat % 8 = 0 ∧
      inWindow (V.ca + 40#64) 8 = true ∧ (V.ca + 40#64).toNat % 8 = 0 ∧
      inWindow (V.ca + 56#64) 8 = true ∧ (V.ca + 56#64).toNat % 8 = 0 ∧
      inWindow (V.ca + 64#64) 8 = true ∧ (V.ca + 64#64).toNat % 8 = 0 := by
  obtain ⟨t32, a32, -, w32⟩ := hdr_kept hO hB (k := 32) (by decide)
  obtain ⟨t40, a40, k40, w40⟩ := hdr_kept hO hB (k := 40) (by decide)
  obtain ⟨t56, a56, -, w56⟩ := hdr_kept hO hB (k := 56) (by decide)
  obtain ⟨t64, a64, k64, w64⟩ := hdr_kept hO hB (k := 64) (by decide)
  obtain ⟨-, -, -, -, ⟨-, -, -, -, hkc, -, -⟩, -⟩ := hO.vl
  obtain ⟨bm, bp, bw, -, -, hpv, hwv, -⟩ := hkc
  obtain ⟨-, -, -, -, -, hpl, -⟩ := evec_elems hpv
  obtain ⟨-, -, -, -, -, hwl, -⟩ := evec_elems hwv
  simp only [List.length_map, GenF.Layouts.KeccakClaim.point, GenF.Layouts.KeccakClaim.weights,
    GenF.Layouts.Vec.len, BitVec.add_assoc, BitVec.ofNat_add_ofNat] at hpl hwl
  have h8 : V.ca.toNat % 8 = 0 := by have := a32; omega
  exact ⟨k40.trans hpl, k64.trans hwl, w32, by rw [t32]; omega, w40, by rw [t40]; omega, w56, by rw [t56]; omega,
    w64, by rw [t64]; omega⟩

/-- **The point's tail as `eq_kernel`'s slice**: `point[pack_bits..]` at `ptr + 16 pack_bits`, in a memory keeping
every word below the stack limit, kept by a callee that protects the entry's blocks. -/
theorem point_slice {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {r : Reg → Word} {M M1 : MachineState} (hB : Base V bs spent r M)
    (hM1 : ∀ a : Word, a.toNat < V.env.stackLimit.toNat → M1.getMem a = M.getMem a) (sp' : Word)
    {lv : List Hole} (hlv : ∀ b ∈ V.live, b ∈ lv) :
    ESliceH V.env sp' (M.getMem (V.ca + 32#64) + BitVec.ofNat 64 (16 * V.pb))
        (BitVec.ofNat 64 (V.c.point.length - V.pb)) (V.c.point.drop V.pb) M1 ∧
      KeptH V.env lv [] sp' (M.getMem (V.ca + 32#64) + BitVec.ofNat 64 (16 * V.pb))
        (GenF.Layouts.E.byteSize * (V.c.point.drop V.pb).length) ∧
      (V.c.point.drop V.pb = [] ∨ 0x20000000 ≤ (M.getMem (V.ca + 32#64)).toNat + 16 * V.pb ∧
        (M.getMem (V.ca + 32#64)).toNat + 16 * V.c.point.length ≤ 0x78000000 ∧
        (M.getMem (V.ca + 32#64) + BitVec.ofNat 64 (16 * V.pb)).toNat = (M.getMem (V.ca + 32#64)).toNat + 16 * V.pb)
    := by
  obtain ⟨-, -, -, -, ⟨-, -, -, -, hkc, hcb, -⟩, hva⟩ := hO.vl
  obtain ⟨bm, bp, bw, -, -, hpv, -, hbs⟩ := hkc
  have hbv : ∀ b ∈ bp, b ∈ V.live := fun b hb => hcb b (by rw [hbs]; simp [hb])
  have hsl := hO.pre.2.stackLimit_ge
  obtain ⟨-, -, -, -, -, -, hle, -⟩ := hva
  simp only [List.length_drop]
  by_cases hn : V.c.point.length - V.pb = 0
  · have hd : V.c.point.drop V.pb = [] := List.drop_eq_nil_of_le (by simp only [Ent.pb] at hn ⊢; omega)
    rw [hd, hn]
    refine ⟨⟨by simp, ⟨?_, fun k hk => by simp at hk⟩, .inl rfl⟩, fun x h1 h2 => ?_, .inl rfl⟩
    · simp only [List.map_nil, List.length_nil, Nat.mul_zero, Nat.add_zero]; exact BitVec.isLt _
    · simp only [Nat.mul_zero, Nat.add_zero] at h2; omega
  have hz := claim_vec_rd hO hB (off := 24) (by decide)
    (show EVecAtH V.m (V.ca + BitVec.ofNat 64 24) _ bp from hpv) hbv (z := V.pb) (by omega)
  dsimp only at hz
  obtain ⟨e0, -, hal, hlo, hhi, -, -⟩ := hz
  have e32 : V.ca + BitVec.ofNat 64 (24 + 8) = V.ca + 32#64 := rfl
  rw [e32] at e0 hal hlo hhi
  generalize hP : M.getMem (V.ca + 32#64) = P at e0 hal hlo hhi
  have hPk : ∀ k, k < V.c.point.length - V.pb →
      (P + BitVec.ofNat 64 (16 * V.pb) + BitVec.ofNat 64 (16 * k)).toNat = P.toNat + 16 * (V.pb + k) := fun k hk => by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, toNat_add_ofNat (by omega)]; ring
  refine ⟨⟨by simp, ⟨by rw [e0, List.length_map, List.length_drop]; simp only [GenF.Layouts.E.byteSize]; omega,
    fun k hk => ?_⟩, .inr ⟨by rw [e0]; omega, ?_,
      .inl (by rw [e0]; simp only [List.length_drop, GenF.Layouts.E.byteSize]; omega)⟩⟩,
    fun x h1 h2 hw => ?_, .inr ⟨by omega, by omega, e0⟩⟩
  · simp only [List.length_map, List.length_drop] at hk
    have hz := claim_vec_rd hO hB (off := 24) (by decide)
      (show EVecAtH V.m (V.ca + BitVec.ofNat 64 24) _ bp from hpv) hbv (z := V.pb + k) (by omega)
    dsimp only at hz
    obtain ⟨-, -, -, -, -, v0, v1⟩ := hz
    rw [e32, hP] at v0 v1
    have q0 : P + BitVec.ofNat 64 (16 * V.pb) + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k) +
        BitVec.ofNat 64 GenF.Layouts.E.c0 = P + BitVec.ofNat 64 (16 * (V.pb + k)) := by
      simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c0, BitVec.add_zero, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      congr 2; ring
    have q1 : P + BitVec.ofNat 64 (16 * V.pb) + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k) +
        BitVec.ofNat 64 GenF.Layouts.E.c1 = P + BitVec.ofNat 64 (16 * (V.pb + k) + 8) := by
      simp only [GenF.Layouts.E.byteSize, GenF.Layouts.E.c1, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      congr 2; ring
    have t0 : (P + BitVec.ofNat 64 (16 * (V.pb + k))).toNat = P.toNat + 16 * (V.pb + k) :=
      toNat_add_ofNat (by omega)
    have t1 : (P + BitVec.ofNat 64 (16 * (V.pb + k) + 8)).toNat = P.toNat + 16 * (V.pb + k) + 8 :=
      toNat_add_ofNat (by omega)
    simp only [List.getElem_map, List.getElem_drop]
    exact ⟨by rw [q0, hM1 _ (by omega), v0], by rw [q1, hM1 _ (by omega), v1]⟩
  · rw [inWindow_iff, e0]; left; simp only [List.length_drop, GenF.Layouts.E.byteSize]; omega
  · simp only [GenF.Layouts.E.byteSize] at h2
    rw [e0] at h1 h2
    obtain ⟨cap, ptr, buf, ebs, -, hptr, -, hle', hcl, hpc, hbuf, hel, -, hbv'⟩ := hpv
    simp only [List.length_map] at hle' hel
    simp only [GenF.Layouts.KeccakClaim.point, Layouts.Vec.ptr, BitVec.add_assoc, BitVec.ofNat_add_ofNat,
      Nat.reduceAdd] at hptr
    have hpt : P.toNat = ptr.toNat := by
      rw [← hP, (hdr_kept hO hB (k := 32) (by decide)).2.2.1]; exact congrArg BitVec.toNat hptr
    obtain ⟨hb0, -⟩ | ⟨-, b, rfl, hba, hbsz⟩ := hbuf
    · simp only [GenF.Layouts.E.byteSize] at hb0; omega
    have hbl : b ∈ V.live := hbv b (by rw [hbv']; simp)
    have hal' := Drop.VecVecForm.le_alignSize (GenF.Layouts.E.byteSize * cap)
    simp only [GenF.Layouts.E.byteSize] at hal' hbsz
    have hlb := live_block hO hB.2.2.2.2.2 hbl
    have hmem : b.Mem x.toNat := by simp only [Hole.Mem, Hole.stop]; omega
    rcases hw with ⟨hw1, -⟩ | hw | ⟨hw1, hw2⟩ | ⟨-, -, hw⟩
    · omega
    · exact hw
    · obtain ⟨i1, -⟩ := imgFacts hO.hae
      rw [i1] at hw1; omega
    · exact hw ⟨b, hlv b hbl, by simp, hmem⟩

/-- The write set of `eq_kernel` entered at `sp` with its slot at `sp + 0x2b0`. -/
abbrev EkW (V : Ent) (live : List Hole) (M : MachineState) : Word → Prop :=
  HeapW V.env live [] (fun _ _ a => (V.sl 0x2b0).toNat ≤ a.toNat ∧ a.toNat < (V.sl 0x2b0).toNat + 24)
    (fun _ => V.sp) M

/-- **Label 314 from `eq_kernel`'s return**: `C300`'s facts at `M`, the spill of label 306, and the callee's frame,
heap post and result. -/
theorem r1_post (hTK : TrKeepT) {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat}
    (hO : Ok V L need) {product : List E} {t1 : Model.TState} {pcap : Nat} {pptr : Word} {bP : List Hole}
    {r r' : Reg → Word} {M m1 : MachineState} (hB : Base V bP (nsD 47) r M) (hTr : Tr V bP t1 M)
    (hPr : Prod V product t1 pcap pptr bP M) (hS1 : Sl1 V M pcap pptr) (hck : V.t.checked)
    (s258 : M.getMem (V.sl 0x258) = 16#64) (h21 : r .x21 = muPtr V M)
    (hproj : LimbsIn (r .x8) (r .x24) (Model.projectedRust V.c.mu product))
    (hF : FrameW (EkW V (bP ++ V.live) (M.setMem (V.sl 0x200) (r .x24))) (M.setMem (V.sl 0x200) (r .x24)) m1)
    (hS : V.env.Static m1) (hc : m1.code = M.code) {h' : LHeap} {live' : List Hole}
    (hA' : AllocAt V.env.alloc m1 h' live')
    (hr : PostRel (bP ++ V.live) [] (V.τ + nsD 47) (ekD (V.c.point.length - V.pb)) live')
    (hm : ∃ bufs, FreshBufs (bP ++ V.live) [] bufs live' ∧
      EVecAtH m1 (V.sl 0x2b0) ((Model.eqKernelRust (V.c.point.drop V.pb)).map Model.limbs) bufs)
    (h2 : r' .x2 = V.sp) (h8 : r' .x8 = r .x8) (h21' : r' .x21 = r .x21) : R314 V r' m1 := by
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hsl := hO.pre.2.stackLimit_ge
  have hss := V.env.stat_le_stack
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, i11, i12⟩ := imgFacts hO.hae
  have hH := hB.2.2.2.2.2
  have t200 : (V.sl 0x200).toNat = V.top.toNat - 0x4e0 + 0x200 := sl_toNat hO (by decide)
  have t2b0 : (V.sl 0x2b0).toNat = V.top.toNat - 0x4e0 + 0x2b0 := sl_toNat hO (by decide)
  have hK0 : KeepHi V M (M.setMem (V.sl 0x200) (r .x24)) := KeepHi.store (by omega) (by omega)
  -- what the call keeps: the frame outside its slot and the spill, the words below the stack limit in use
  have hsk : ∀ off, off < 0x4e0 → off ≠ 0x200 → (off + 8 ≤ 0x2b0 ∨ 0x2c8 ≤ off) →
      m1.getMem (V.sl off) = M.getMem (V.sl off) := fun off ho hne h => by
    have t : (V.sl off).toNat = _ := sl_toNat hO ho
    rw [hF _ fun hw => by
      rcases hw with ⟨-, h1⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, -⟩
      · simp only at h1; omega
      · omega
      · rw [i1] at h2; omega
      · rw [i12] at h2; omega]
    exact MachineState.getMem_setMem_ne (sl_ne hO ho (by decide) hne)
  have hsv : Saved V m1 := fun k hk => by
    have hk' : k < 13 := by simpa [savedRegs] using hk
    rw [hsk _ (by omega) (by omega) (by omega)]; exact hB.2.1 k hk
  have hB1 : Base V bP (nsD 47) r (M.setMem (V.sl 0x200) (r .x24)) :=
    base_keep hO hB hK0 (static_keep hB.2.2.2.1 hK0) (by simp only [MachineState.code_setMem])
      (fun k hk => by
        have hk' : k < 13 := by simpa [savedRegs] using hk
        rw [MachineState.getMem_setMem_ne (sl_ne hO (by omega) (by decide) (by omega))]; exact hB.2.1 k hk) hB.1
  have hOW : ∀ a : Word, ((V.sl 0x2b0).toNat ≤ a.toNat ∧ a.toNat < (V.sl 0x2b0).toNat + 24) → Wr V a :=
    fun a ha => Or.inl ⟨by omega, by rw [hO.sp0]; omega⟩
  have hOL : ∀ b ∈ V.live, ∀ a : Word, b.Mem a.toNat →
      ¬ ((V.sl 0x2b0).toNat ≤ a.toNat ∧ a.toNat < (V.sl 0x2b0).toNat + 24) := fun b hb a ha hw => by
    have := live_block hO hH hb
    simp only [Hole.Mem, Hole.stop] at ha; omega
  -- the step from `M` to `m1`, within the stack below `top` and the heap outside the blocks in use
  have hFs : FrameW (StepW V.env (bP ++ V.live) V.top) M m1 := by
    refine FrameW.trans (W' := StepW V.env (bP ++ V.live) V.top) (fun a ha => hK0 a fun h => ha (.inl h))
      (hF.mono fun a hw => ?_) fun _ h => h
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h | h
    · exact .inl ⟨h1, by simp only at h2; omega⟩
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  have hlvE : ∀ c ∈ V.live, c ∈ bP ++ V.live := fun c hc => List.mem_append_right _ hc
  obtain ⟨bufs, ⟨hp, hfr'⟩, hev⟩ := hm
  rw [List.diff_nil] at hp
  have hB' := base_call hO hB1 (regs := fun _ => V.sp) rfl hA' hr hp
    (fun b hb => (hfr' b hb).resolve_right (by simp)) hF hOW hOL hsv hS
    (by rw [hc]; simp only [MachineState.code_setMem]) h2
  have hmu : muPtr V m1 = muPtr V M := by
    have hw8 := hdr_kept hO hB (k := 8) (by decide)
    have e8 : (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.mu + GenF.Layouts.Vec.ptr)).toNat =
      V.ca.toNat + 8 := hw8.1
    exact (hdr_kept_w hO hB' ⟨by rw [e8]; omega, by rw [e8]; omega⟩).trans
      (hdr_kept_w hO hB ⟨by rw [e8]; omega, by rw [e8]; omega⟩).symm
  obtain ⟨a40, a48, a60, a1f8, a208, a50, a58, a238⟩ := hS1
  refine ⟨product, t1, pcap, pptr, bP, bufs, hB', tr_stepT hTK hO hTr hFs hlvE,
    ⟨hPr.1, hPr.2.1, ebuf_step hO hH hFs hPr.2.2 fun c hc => ⟨hc, List.mem_append_left _ hc⟩⟩,
    ⟨(hsk _ (by decide) (by decide) (by decide)).trans a40, (hsk _ (by decide) (by decide) (by decide)).trans a48,
      (hsk _ (by decide) (by decide) (by decide)).trans a60, (hsk _ (by decide) (by decide) (by decide)).trans a1f8,
      (hsk _ (by decide) (by decide) (by decide)).trans a208, (hsk _ (by decide) (by decide) (by decide)).trans a50,
      (hsk _ (by decide) (by decide) (by decide)).trans a58, (hsk _ (by decide) (by decide) (by decide)).trans a238⟩,
    hck, (hsk _ (by decide) (by decide) (by decide)).trans s258, by rw [h21', hmu]; exact h21,
    by rw [h8]; exact hproj.1,
    ?_, hev⟩
  rw [hF _ fun hw => by
    rcases hw with ⟨-, h1⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, -⟩
    · simp only at h1; omega
    · omega
    · rw [i1] at h2; omega
    · rw [i12] at h2; omega]
  rw [MachineState.getMem_setMem_eq]; exact hproj.2

/-- **The peak covers `eq_kernel`'s**: the product's charge and the kernel's peak. -/
theorem vlPR_ge_ek {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need) :
    nsD 47 + ekP (V.c.point.length - V.pb) ≤ vlPR V.regs V.m := by
  obtain ⟨-, -, -, -, ⟨-, -, -, -, hkc, -⟩, hva⟩ := hO.vl
  obtain ⟨h12, -, -, -, -, h4, hle, h59, -⟩ := hva
  obtain ⟨bm, bp, bw, -, -, hpv, -, -⟩ := hkc
  obtain ⟨cp, pp, -, -, hlen, -, -⟩ := evec_ebuf hpv
  have e : V.regs .x15 + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.point + GenF.Layouts.Vec.len) =
      V.regs .x15 + BitVec.ofNat 64 GenF.Layouts.KeccakClaim.point + BitVec.ofNat 64 GenF.Layouts.Vec.len := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  unfold vlPR vlP
  rw [e, hlen, h12, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show V.shape.logSteps < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show V.c.point.length < 2 ^ 64 by omega)]
  simp only [Ent.pb]
  have e47 : nsD 47 = nsP 47 := rfl
  omega

set_option maxHeartbeats 680000 in
-- one executor run: 14 instructions and `eq_kernel`, its pre's slice conjuncts closed from the claim's header
set_option rv_sym.heap true in
/-- **V-R, the call** (labels 300 to 313): `eq_kernel(&point[pack_bits..])`; to its return (`R314`). -/
theorem r1 (hTK : TrKeepT) : ∀ V L need r M, Ok V L need → C300 V r M →
    (∀ r' M', R314 V r' M' → At V 628 r' M') → At V 600 r M := by
  intro V L need r M hO hC hk
  obtain ⟨product, t1, pcap, pptr, bP, hB, hTr, hPr, hS1, s200, hck, s258, h21, hproj⟩ := hC
  have hp := hO.hp
  have hL := hO.hL
  obtain ⟨nK, hEK, hnK⟩ := hO.callees.2.2.1
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hst := hO.pre.1.2.1
  have hstkK : V.env.stackLimit.toNat + nK ≤ V.sp.toNat := by omega
  have hWs : WindowsH V.env V.sp M := hW.callee (by omega)
  have hal16 : V.sp.toNat % 16 = 0 := by omega
  have hsl := hO.pre.2.stackLimit_ge
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hB.2.2.2.2.2
  have hca60 : M.getMem (V.sp + 96#64) = V.ca := hS1.2.2.1
  obtain ⟨-, -, -, -, -, hva⟩ := hO.vl
  obtain ⟨-, -, -, -, -, h4, hle, h59, h59', -⟩ := hva
  have hhd := claim_hdr hO hB
  have t512 : (V.sp + 512#64).toNat = V.top.toNat - 0x4e0 + 512 := sl_toNat hO (off := 512) (by decide)
  have t688 : (V.sp + 688#64).toNat = V.top.toNat - 0x4e0 + 688 := sl_toNat hO (off := 688) (by decide)
  have eLS : M.getMem (V.sp + 512#64) + 18446744073709551612#64 = BitVec.ofNat 64 V.pb := by
    rw [show M.getMem (V.sp + 512#64) = BitVec.ofNat 64 V.shape.logSteps from s200,
      show (18446744073709551612#64 : Word) = -(4#64) from rfl, ← BitVec.sub_eq_add_neg]
    exact BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) h4
  have eSh : BitVec.ofNat 64 V.pb <<< 4 = BitVec.ofNat 64 (16 * V.pb) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have eSub : BitVec.ofNat 64 V.c.point.length - BitVec.ofNat 64 V.pb = BitVec.ofNat 64 (V.c.point.length - V.pb) :=
    BitVec.ofNat_sub_ofNat_of_le _ _ (by simp only [Ent.pb]; omega) (by simp only [Ent.pb]; omega)
  have hM1 : ∀ a : Word, a.toNat < V.env.stackLimit.toNat →
      (M.setMem (V.sp + 512#64) (r .x24)).getMem a = M.getMem a := fun a ha =>
    MachineState.getMem_setMem_ne fun e => by subst e; omega
  have hK0 : KeepHi V M (M.setMem (V.sp + 512#64) (r .x24)) := KeepHi.store (by omega) (by omega)
  have hB1 : Base V bP (nsD 47) r (M.setMem (V.sp + 512#64) (r .x24)) :=
    base_keep hO hB hK0 (static_keep hB.2.2.2.1 hK0) (by simp only [MachineState.code_setMem])
      (fun k hk => by
        have hk' : k < 13 := by simpa [savedRegs] using hk
        exact (MachineState.getMem_setMem_ne (a := V.sp + 512#64) (sl_ne hO (by omega) (by decide)
          (by omega))).trans (hB.2.1 k hk)) hB.1
  have eP1 : (M.setMem (V.sp + 512#64) (r .x24)).getMem (V.ca + 32#64) = M.getMem (V.ca + 32#64) := by
    obtain ⟨t32, -, -, -⟩ := hdr_kept hO hB (k := 32) (by decide)
    have hca := hO.ca_lt
    exact (hdr_kept_w hO hB1 ⟨by rw [t32]; omega, by rw [t32]; omega⟩).trans
      (hdr_kept_w hO hB ⟨by rw [t32]; omega, by rw [t32]; omega⟩).symm
  have hsl1 := fun (_ : True) => point_slice hO hB hM1 V.sp (lv := bP ++ V.live) fun c hc => List.mem_append_right _ hc
  have hR := hB.1
  unfold At
  rv_introT hR
  rv_symTH hp stop [628] with [hL, hnK] using [hEK (V.c.point.drop V.pb) (bP ++ V.live) [] (V.τ + nsD 47)]
  all_goals try rw [hca60]
  · exact hhd.2.2.2.2.1
  · exact hhd.2.2.1
  · exact static_keep hB.2.2.2.1 hK0
  · exact .inl ⟨by omega, by simp only [GenF.Layouts.Vec.byteSize]; omega⟩
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    rw [hhd.1, eLS, eSub, List.length_drop]
  · rw [eP1, eLS, eSh]; exact (hsl1 trivial).1.2.1.1
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    rw [eP1, eLS, eSh]; exact (hsl1 trivial).1.2.1.2
  · rw [eP1, eLS, eSh]; exact (hsl1 trivial).1.2.2
  · rw [eP1, eLS, eSh]; exact (hsl1 trivial).2.1
  · rw [eP1, eLS, eSh]
    rcases (hsl1 trivial).2.2 with h | ⟨h1, h2, h3⟩
    · exact .inl h
    · have hpb : V.pb ≤ V.c.point.length := by simp only [Ent.pb]; omega
      right; right; rw [h3, List.length_drop]; simp only [GenF.Layouts.E.byteSize]; omega
  · rw [List.length_drop]; simp only [Ent.pb]; omega
  · exact ⟨g, Drop.VecVecForm.allocAt_above hat hM1, by simp, hhi⟩
  · intro fr st r' m' hs ha
    refine hO.hstop fr st r' m' ⟨hs.1, .inl fun hroom => hs.2 ?_⟩ ha
    have := vlPR_ge_ek hO
    simp only [ekP] at this
    unfold Room at hroom ⊢
    rw [List.length_drop]; omega
  · obtain ⟨h', live', hA', hr, hm⟩ := hret1_16
    rw [List.length_drop] at hr
    simp only [EqKernelPost, updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hm
    have hF : FrameW (EkW V (bP ++ V.live) (M.setMem (V.sl 0x200) (r .x24))) (M.setMem (V.sl 0x200) (r .x24)) m1 :=
      fun a ha => hret1_14 a fun hw => ha (by
        simp only [HeapW, updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hw
        exact hw)
    exact hk _ _ (r1_post hTK hO hB hTr hPr hS1 hck s258 h21 hproj hF hret1_15
      (hret1_17.trans (by simp only [MachineState.code_setMem])) hA' hr hm.1 (Tactic.rf_get_x2 ..)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x21 ..))
  · exfalso
    rw [hca60, hhd.1, eLS, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by simp only [Ent.pb]; omega)] at hc
    simp only [Ent.pb] at hc; omega


/-- **`Io`'s first part**: everything but the four slots labels 349 to 358 store. -/
def IoA (V : Ent) (product : List E) (t1 : Model.TState) (pcap : Nat) (pptr : Word) (bP bS : List Hole)
    (sptr : Word) (M : MachineState) : Prop :=
  Prod V product t1 pcap pptr bP M ∧ Sl1 V M pcap pptr ∧ V.t.checked ∧
    (∃ scap, M.getMem (V.sl 0x2b0) = BitVec.ofNat 64 scap ∧
      EBuf M sptr scap (Model.eqKernelRust (V.c.point.drop V.pb)) bS) ∧
    M.getMem (V.sl 0x210) = sptr ∧ M.getMem (V.sl 0x258) = 16#64 ∧
    M.getMem (V.sl 0x1f0) = (Model.limbs (Model.projectedRust V.c.mu product)).1 ∧
    M.getMem (V.sl 0x200) = (Model.limbs (Model.projectedRust V.c.mu product)).2

/-- **Label 321, before `segments()`'s comparisons**: `IoA`, the segments' end offset `16 · 2^(point.len -
pack_bits)` in `x10`, `depth` in `x15`. -/
def R321 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP bS sptr, Base V (bP ++ bS) (nsD 47 + ekD (V.c.point.length - V.pb)) r M ∧
    Tr V (bP ++ bS) t1 M ∧ IoA V product t1 pcap pptr bP bS sptr M ∧ r .x21 = muPtr V M ∧
    r .x10 = BitVec.ofNat 64 (16 * 2 ^ (V.c.point.length - V.pb)) ∧ r .x15 = BitVec.ofNat 64 V.shape.depth

/-- `R321` depends on the registers only through `sp`, `x10`, `x15`, `x21`. -/
theorem R321.regs {V : Ent} {r r' : Reg → Word} {M : MachineState} (h : R321 V r M) (h2 : r' .x2 = V.sp)
    (h10 : r' .x10 = r .x10) (h15 : r' .x15 = r .x15) (h21 : r' .x21 = r .x21) : R321 V r' M := by
  obtain ⟨product, t1, pcap, pptr, bP, bS, sptr, hB, hT, hI, a21, a10, a15⟩ := h
  exact ⟨product, t1, pcap, pptr, bP, bS, sptr, ⟨h2, hB.2⟩, hT, hI, h21.trans a21, h10.trans a10, h15.trans a15⟩

set_option rv_sym.heap true in
/-- **V-R, the vector's header** (labels 314 to 320): its pointer to `0x210`, the projected value's low limb to
`0x1f0`, `depth` loaded; to `R321`. -/
theorem r2a (hTK : TrKeepT) : ∀ V L need r M, Ok V L need → R314 V r M →
    (∀ r' M', R321 V r' M' ∧ r' .x11 = 12#64 → At V 642 r' M') → At V 628 r M := by
  intro V L need r M hO hC hk
  obtain ⟨product, t1, pcap, pptr, bP, bS, hB, hTr, hPr, hS1, hck, s258, h21, h8, s200, hev⟩ := hC
  have hp := hO.hp
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hal16 : V.sp.toNat % 16 = 0 := by omega
  have hsl := hO.pre.2.stackLimit_ge
  obtain ⟨-, -, -, -, -, hva⟩ := hO.vl
  obtain ⟨-, -, -, -, -, -, -, -, h59', -⟩ := hva
  obtain ⟨scap, sptr, hcap, hptr, hlen, hclt, hE⟩ := evec_ebuf hev
  have hn : (V.c.point.drop V.pb).length < 64 := by rw [List.length_drop]; simp only [Ent.pb]; omega
  have ekl := eqKernelRust_length hn
  rw [List.length_drop] at ekl
  have t528 : (V.sp + 528#64).toNat = V.top.toNat - 0x4e0 + 528 := sl_toNat hO (off := 528) (by decide)
  have t496 : (V.sp + 496#64).toNat = V.top.toNat - 0x4e0 + 496 := sl_toNat hO (off := 496) (by decide)
  have hR := And.intro hB.1 h8
  unfold At
  rv_introT hR
  rv_symTH hp stop [642]
  set M' := (M.setMem (V.sp + 528#64) (M.getMem (V.sp + 696#64))).setMem (V.sp + 496#64)
    ((Model.limbs (Model.projectedRust V.c.mu product)).1) with hM'
  have hK : KeepHi V M M' := (KeepHi.store (by omega) (by omega)).trans (KeepHi.store (by omega) (by omega))
  have hsk : ∀ off, off < 0x4e0 → off ≠ 0x210 → off ≠ 0x1f0 → M'.getMem (V.sl off) = M.getMem (V.sl off) :=
    fun off ho h1 h2 => (MachineState.getMem_setMem_ne (a := V.sp + 496#64) (sl_ne hO ho (by decide) h2)).trans
      (MachineState.getMem_setMem_ne (a := V.sp + 528#64) (sl_ne hO ho (by decide) h1))
  have hsv : Saved V M' := fun k hk => by
    have hk' : k < 13 := by simpa [savedRegs] using hk
    rw [hsk _ (by omega) (by omega) (by omega)]; exact hB.2.1 k hk
  have hB' := base_keep hO hB hK (static_keep hB.2.2.2.1 hK) (by simp only [hM', MachineState.code_setMem]) hsv
    (r' := fun _ => V.sp) rfl
  have hmu : muPtr V M' = muPtr V M := by
    have hw8 := hdr_kept hO hB (k := 8) (by decide)
    have e8 : (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.mu + GenF.Layouts.Vec.ptr)).toNat =
      V.ca.toNat + 8 := hw8.1
    exact (hdr_kept_w hO hB' ⟨by rw [e8]; omega, by rw [e8]; omega⟩).trans
      (hdr_kept_w hO hB ⟨by rw [e8]; omega, by rw [e8]; omega⟩).symm
  simp only [Ent.sl, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, BitVec.add_zero,
    BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.reduceAdd] at hcap hptr hlen
  obtain ⟨a40, a48, a60, a1f8, a208, a50, a58, a238⟩ := hS1
  refine hk _ _ ⟨⟨product, t1, pcap, pptr, bP, bS, sptr, ⟨Tactic.rf_get_x2 .., hB'.2⟩, tr_keep hTK hO hTr hK,
    ⟨⟨hPr.1, hPr.2.1, ebuf_keep hO hB.2.2.2.2.2 hK hPr.2.2 fun c hc => List.mem_append_left _ hc⟩,
      ⟨(hsk _ (by decide) (by decide) (by decide)).trans a40, (hsk _ (by decide) (by decide) (by decide)).trans a48,
        (hsk _ (by decide) (by decide) (by decide)).trans a60, (hsk _ (by decide) (by decide) (by decide)).trans a1f8,
        (hsk _ (by decide) (by decide) (by decide)).trans a208, (hsk _ (by decide) (by decide) (by decide)).trans a50,
        (hsk _ (by decide) (by decide) (by decide)).trans a58, (hsk _ (by decide) (by decide) (by decide)).trans a238⟩,
      hck, ⟨scap, (hsk _ (by decide) (by decide) (by decide)).trans hcap,
        ebuf_keep hO hB.2.2.2.2.2 hK hE fun c hc => List.mem_append_right _ hc⟩, ?_, (hsk _ (by decide) (by decide)
        (by decide)).trans s258, MachineState.getMem_setMem_eq, (hsk _ (by decide) (by decide) (by decide)).trans s200⟩,
    by rw [Tactic.rf_get_x21, hmu]; exact h21, ?_, ?_⟩, Tactic.rf_get_x11 ..⟩
  · exact (MachineState.getMem_setMem_ne (a := V.sp + 496#64) (sl_ne hO (a := 0x210) (b := 0x1f0) (by decide)
      (by decide) (by decide))).trans (MachineState.getMem_setMem_eq.trans hptr)
  · rw [Tactic.rf_get_x10, hlen, ekl]
    apply BitVec.eq_of_toNat_eq
    have : 2 ^ (V.c.point.length - V.pb) < 2 ^ 59 := Nat.pow_lt_pow_right (by decide) (by simp only [Ent.pb]; omega)
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  · rw [Tactic.rf_get_x15]; exact a208


/-- **Label 342, `segments()` computed**: `R321` and the segments in `x14`. -/
def R342 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  R321 V r M ∧ r .x14 = BitVec.ofNat 64 V.shape.segments

/-- **The Model's segments for `1 ≤ depth ≤ 24`**, by the comparisons the inlined `segments()` makes. -/
theorem seg_eq (s : Model.KeccakShape) (h24 : s.depth ≤ 24) : s.segments =
    if 12 < s.depth then 1 else if 8 < s.depth then 2 else if 6 < s.depth then 3 else if 4 < s.depth then 4
    else if s.depth = 4 then 6 else if 2 < s.depth then 8 else if s.depth = 2 then 12 else 24 := by
  obtain ⟨l, d⟩ := s
  simp only at h24 ⊢
  rw [Segments.segments_cases l d (by omega)]
  simp only [show ¬ 24 < d from by omega, ↓reduceIte]

set_option maxHeartbeats 260000 in
-- one executor run over eight paths, each comparison on `depth` turned to numbers
set_option rv_sym.heap true in
/-- **V-R, `segments()`** (labels 321 to 341, 1737 to 1745): the comparisons on `depth`; to `R342`. -/
theorem r2b : ∀ V L need r M, Ok V L need → R321 V r M ∧ r .x11 = 12#64 →
    (∀ r' M', R342 V r' M' → At V 684 r' M') → At V 642 r M := by
  intro V L need r M hO ⟨hC, h11⟩ hk
  have hp := hO.hp
  have h2 : r .x2 = V.sp := hC.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1.1
  have h15 : r .x15 = BitVec.ofNat 64 V.shape.depth :=
    hC.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2
  obtain ⟨-, -, -, -, -, hva⟩ := hO.vl
  obtain ⟨-, -, -, h24, hst, -⟩ := hva
  have hR := And.intro h2 (And.intro h15 h11)
  unfold At
  rv_introT hR
  rv_symTH hp stop [684]
  all_goals
    refine hk _ _ ⟨R321.regs hC (Tactic.rf_get_x2 ..) (Tactic.rf_get_x10 ..) ((Tactic.rf_get_x15 ..).trans h15.symm)
      (Tactic.rf_get_x21 ..), ?_⟩
    rw [Tactic.rf_get_x14, seg_eq _ h24]
    clear hk hC
    have hd : V.shape.depth < 2 ^ 64 := by omega
    have hx : (r .x15).toNat = V.shape.depth := by rw [h15, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd]
    split_ifs <;> first
      | rfl
      | (exfalso
         simp only [BitVec.lt_def, BitVec.le_def, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
           ← BitVec.toNat_inj] at *
         omega)


/-- **A word of the static data lies in the static range**: `Static` reads only `[staticLo, staticHi)` and holds
every word of `data`, so a data word outside it could be changed while `Static` still held. -/
theorem data_in_static {env : EnvH} {M : MachineState} (hS : env.Static M) {q : Word × Word} (hq : q ∈ env.data) :
    env.staticLo.toNat ≤ q.1.toNat ∧ q.1.toNat < env.staticHi.toNat := by
  by_contra h
  have hS' : env.Static (M.setMem q.1 (q.2 + 1#64)) := env.static_frame M _ (fun a h1 h2 =>
    MachineState.getMem_setMem_ne fun e => h (e ▸ ⟨h1, h2⟩)) hS
  have := env.static_data _ hS' q hq
  rw [MachineState.getMem_setMem_eq] at this
  have e := congrArg BitVec.toNat this
  rw [BitVec.toNat_add] at e
  have := q.2.isLt
  simp only [show (1#64 : Word).toNat = 1 from rfl] at e
  omega

/-- **The claim's header is off the call's stack**: on the caller's stack, or inside a block in use. -/
theorem ca_off {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need) :
    V.top.toNat ≤ V.ca.toNat ∨ V.ca.toNat + 88 ≤ 0x78000000 := by
  obtain ⟨-, -, -, -, ⟨-, hst, -⟩, -⟩ := hO.vl
  simp only [NextWeights.StableAt, Drop.Claim.HdrAtN, GenF.Layouts.KeccakClaim.byteSize] at hst
  obtain ⟨-, ⟨h, -⟩ | ⟨b, hb, -, -, h⟩⟩ := hst
  · left; rw [hO.sp0] at h; exact h
  · have := hO.blk hb; simp only [Ent.ca, Hole.stop] at h this ⊢; omega

/-- The round constants' words of the link are the Model's. -/
theorem rc_word : ∀ k (hk : k < TV.d_c192_f8e6964a_words.length),
    TV.d_c192_f8e6964a_words[k] = Model.keccakRCRust.getD k 0#64 := by decide

/-- **The last round constant lies below the stack limit**: its 24 words lie in the static range, which ends at or
below the stack limit; `RcTab`'s bound. -/
theorem rc_lt_stack {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {M : MachineState} (hS : V.env.Static M) : L.d_c192_f8e6964a.addr.toNat + 184 < V.env.stackLimit.toNat := by
  have hd := hO.data.2.2.2.2.2.2.2.2.2.2.2.2.1
  have q0 := hO.pre.2.data_ok _ (hd 0 (by decide))
  simp only [Nat.mul_zero, BitVec.add_zero] at q0
  have hlt : L.d_c192_f8e6964a.addr.toNat ≤ 0xc0000000 := by have := inWindow_iff.1 q0.1; omega
  have t23 : (L.d_c192_f8e6964a.addr + BitVec.ofNat 64 (8 * 23)).toNat = L.d_c192_f8e6964a.addr.toNat + 184 :=
    toNat_add_ofNat (by omega)
  have h23 : (L.d_c192_f8e6964a.addr + BitVec.ofNat 64 (8 * 23)).toNat < V.env.staticHi.toNat :=
    (data_in_static hS (hd 23 (by decide))).2
  have := V.env.layout
  omega

/-- **The round constants' table** at the link's address, below the stack limit. -/
theorem rc_tab {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {M : MachineState} (hS : V.env.Static M) :
    RcTab V.env.stackLimit M L.d_c192_f8e6964a.addr := by
  have hd := hO.data.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hl : TV.d_c192_f8e6964a_words.length = 24 := rfl
  have q0 := hO.pre.2.data_ok _ (hd 0 (by omega))
  have q23 := hO.pre.2.data_ok _ (hd 23 (by omega))
  simp only [Nat.mul_zero, BitVec.add_zero] at q0 q23
  have hlt : L.d_c192_f8e6964a.addr.toNat ≤ 0xc0000000 := by have := inWindow_iff.1 q0.1; omega
  have t23 : (L.d_c192_f8e6964a.addr + BitVec.ofNat 64 (8 * 23)).toNat = L.d_c192_f8e6964a.addr.toNat + 184 :=
    toNat_add_ofNat (by omega)
  refine ⟨q0.2, ?_, rc_lt_stack hO hS, fun k hk => ?_⟩
  · have w0 := inWindow_iff.1 q0.1
    have w23 := inWindow_iff.1 q23.1
    rw [t23] at w23
    rw [inWindow_iff]; omega
  · rw [V.env.static_data M hS _ (hd k (by omega))]
    exact rc_word k (by omega)

set_option rv_sym.heap true in
/-- **V-R, `iota`'s set-up** (labels 342 to 360): the segment counters, the segments' end, `!step`, the weights'
cursor, the round constants' table; to `C421` at segment 0. -/
theorem r3 (hTK : TrKeepT) :
    ∀ V L need r M, Ok V L need → R342 V r M → (∀ r' M', C421 V 0 r' M' → At V 842 r' M') → At V 684 r M := by
  intro V L need r M hO ⟨hC, h14⟩ hk
  obtain ⟨product, t1, pcap, pptr, bP, bS, sptr, hB, hTr, hIo, h21, h10, h15⟩ := hC
  obtain ⟨hPr, hS1, hck, ⟨scap, s2b0, hE⟩, s210, s258, s1f0, s200⟩ := hIo
  have hp := hO.hp
  have hL := hO.hL
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hal16 : V.sp.toNat % 16 = 0 := by omega
  have hsl := hO.pre.2.stackLimit_ge
  have hca60 : M.getMem (V.sp + 96#64) = V.ca := hS1.2.2.1
  have hhd := claim_hdr hO hB
  obtain ⟨-, -, -, -, -, hva⟩ := hO.vl
  obtain ⟨-, -, -, h24, hst, -⟩ := hva
  have hR := And.intro hB.1 (And.intro h10 (And.intro h14 (And.intro h15 h21)))
  unfold At
  rv_introT hR
  rv_symTH hp stop [842]
  · rw [hca60]; exact hhd.2.2.2.2.2.2.1
  · rw [hca60]; exact hhd.2.2.2.2.2.2.2.2.1
  have hca := hO.ca_lt
  have hcoff := ca_off hO
  have t56 : (V.ca + 56#64).toNat = V.ca.toNat + 56 := (hdr_kept hO hB (k := 56) (by decide)).1
  have t64 : (V.ca + 64#64).toNat = V.ca.toNat + 64 := (hdr_kept hO hB (k := 64) (by decide)).1
  have tsl : ∀ off, off < 0x4e0 → (V.sp + BitVec.ofNat 64 off).toNat = V.top.toNat - 0x4e0 + off :=
    fun off ho => sl_toNat hO ho
  have nh : ∀ k off, k ≤ 80 → off < 0x4e0 → (V.ca + BitVec.ofNat 64 k).toNat = V.ca.toNat + k →
      V.ca + BitVec.ofNat 64 k ≠ V.sp + BitVec.ofNat 64 off := fun k off hk ho ht e => by
    have := congrArg BitVec.toNat e; rw [ht, tsl off ho] at this; omega
  have e64 : ((M.setMem (V.sp + 560#64) (M.getMem (V.sp + 528#64) +
      BitVec.ofNat 64 (16 * 2 ^ (V.c.point.length - V.pb)))).setMem (V.sp + 552#64)
      (M.getMem (V.sp + 504#64) ^^^ 18446744073709551615#64)).getMem (V.ca + 64#64) =
      BitVec.ofNat 64 V.c.weights.length := by
    rw [MachineState.getMem_setMem_ne (nh 64 552 (by decide) (by decide) t64),
      MachineState.getMem_setMem_ne (nh 64 560 (by decide) (by decide) t64)]; exact hhd.2.1
  rw [hca60]
  generalize hM' : (((M.setMem (V.sp + 560#64) (M.getMem (V.sp + 528#64) +
      BitVec.ofNat 64 (16 * 2 ^ (V.c.point.length - V.pb)))).setMem (V.sp + 552#64)
      (M.getMem (V.sp + 504#64) ^^^ 18446744073709551615#64)).setMem (V.sp + 544#64)
      (M.getMem (V.ca + 56#64) + 8#64)).setMem (V.sp + 536#64) (L.d_c192_f8e6964a.hi + L.d_c192_f8e6964a.lo) = M'
  have hK : KeepHi V M M' := by
    rw [← hM']
    exact (((KeepHi.store (by rw [tsl 560 (by decide)]; omega) (by rw [tsl 560 (by decide)]; omega)).trans
      (KeepHi.store (by rw [tsl 552 (by decide)]; omega) (by rw [tsl 552 (by decide)]; omega))).trans
      (KeepHi.store (by rw [tsl 544 (by decide)]; omega) (by rw [tsl 544 (by decide)]; omega))).trans
      (KeepHi.store (by rw [tsl 536 (by decide)]; omega) (by rw [tsl 536 (by decide)]; omega))
  have hsk : ∀ off, off < 0x4e0 → off ≠ 0x230 → off ≠ 0x228 → off ≠ 0x220 → off ≠ 0x218 →
      M'.getMem (V.sl off) = M.getMem (V.sl off) := fun off ho a1 a2 a3 a4 => by
    rw [← hM']
    exact (MachineState.getMem_setMem_ne (a := V.sp + 536#64) (sl_ne hO ho (by decide) a4)).trans
      ((MachineState.getMem_setMem_ne (a := V.sp + 544#64) (sl_ne hO ho (by decide) a3)).trans
      ((MachineState.getMem_setMem_ne (a := V.sp + 552#64) (sl_ne hO ho (by decide) a2)).trans
      (MachineState.getMem_setMem_ne (a := V.sp + 560#64) (sl_ne hO ho (by decide) a1))))
  have hsv : Saved V M' := fun k hk => by
    have hk' : k < 13 := by simpa [savedRegs] using hk
    rw [hsk _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hB.2.1 k hk
  have hS' := static_keep hB.2.2.2.1 hK
  have hB' := base_keep hO hB hK hS' (by rw [← hM']; simp only [MachineState.code_setMem]) hsv
    (r' := fun _ => V.sp) rfl
  have hca56 : M'.getMem (V.ca + 56#64) = M.getMem (V.ca + 56#64) :=
    (hdr_kept_w hO hB' ⟨by rw [t56]; omega, by rw [t56]; omega⟩).trans
      (hdr_kept_w hO hB ⟨by rw [t56]; omega, by rw [t56]; omega⟩).symm
  have hmu : muPtr V M' = muPtr V M := by
    have hw8 := hdr_kept hO hB (k := 8) (by decide)
    have e8 : (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.mu + GenF.Layouts.Vec.ptr)).toNat =
      V.ca.toNat + 8 := hw8.1
    exact (hdr_kept_w hO hB' ⟨by rw [e8]; omega, by rw [e8]; omega⟩).trans
      (hdr_kept_w hO hB ⟨by rw [e8]; omega, by rw [e8]; omega⟩).symm
  have hseg : 0 < V.shape.segments := by rw [seg_eq _ h24]; split_ifs <;> omega
  have s230 : M'.getMem (V.sl 0x230) = sptr + BitVec.ofNat 64 (16 * 2 ^ (V.c.point.length - V.pb)) := by
    rw [← hM']
    rw [MachineState.getMem_setMem_ne (a := V.sp + 536#64) (a' := V.sl 0x230)
        (sl_ne hO (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (a := V.sp + 544#64) (a' := V.sl 0x230)
        (sl_ne hO (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (a := V.sp + 552#64) (a' := V.sl 0x230)
        (sl_ne hO (by decide) (by decide) (by decide))]
    exact MachineState.getMem_setMem_eq.trans (by rw [show M.getMem (V.sp + 528#64) = sptr from s210])
  have s228 : M'.getMem (V.sl 0x228) = ~~~(BitVec.ofNat 64 V.step) := by
    rw [← hM']
    rw [MachineState.getMem_setMem_ne (a := V.sp + 536#64) (a' := V.sl 0x228)
        (sl_ne hO (by decide) (by decide) (by decide)),
      MachineState.getMem_setMem_ne (a := V.sp + 544#64) (a' := V.sl 0x228)
        (sl_ne hO (by decide) (by decide) (by decide))]
    exact MachineState.getMem_setMem_eq.trans (by
      rw [show M.getMem (V.sp + 504#64) = BitVec.ofNat 64 V.step from hS1.2.2.2.1,
        show (18446744073709551615#64 : Word) = BitVec.allOnes 64 from rfl, BitVec.xor_allOnes])
  have s220 : M'.getMem (V.sl 0x220) = M'.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.weights +
      GenF.Layouts.Vec.ptr)) + 8#64 := by
    rw [show V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.weights + GenF.Layouts.Vec.ptr) = V.ca + 56#64 from rfl,
      hca56, ← hM']
    rw [MachineState.getMem_setMem_ne (a := V.sp + 536#64) (a' := V.sl 0x220)
        (sl_ne hO (by decide) (by decide) (by decide))]
    exact MachineState.getMem_setMem_eq
  have s218 : M'.getMem (V.sl 0x218) = L.d_c192_f8e6964a.addr := by
    rw [← hM', ← hL.d_c192_f8e6964a]; exact MachineState.getMem_setMem_eq
  obtain ⟨a40, a48, a60, a1f8, a208, a50, a58, a238⟩ := hS1
  refine hk _ _ ⟨product, t1, pcap, pptr, bP, bS, sptr, Nat.zero_le _, hseg, ⟨Tactic.rf_get_x2 .., hB'.2⟩,
    tr_keep hTK hO hTr hK,
    ⟨⟨hPr.1, hPr.2.1, ebuf_keep hO hB.2.2.2.2.2 hK hPr.2.2 fun c hc => List.mem_append_left _ hc⟩,
      ⟨(hsk _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans a40,
        (hsk _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans a48,
        (hsk _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans a60,
        (hsk _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans a1f8,
        (hsk _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans a208,
        (hsk _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans a50,
        (hsk _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans a58,
        (hsk _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans a238⟩,
      hck, ⟨scap, (hsk _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans s2b0,
        ebuf_keep hO hB.2.2.2.2.2 hK hE fun c hc => List.mem_append_right _ hc⟩,
      (hsk _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans s210,
      (hsk _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans s258,
      (hsk _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans s1f0,
      (hsk _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans s200, s228,
      by rw [s218]; exact rc_tab hO hS', s220, s230⟩,
    Tactic.rf_get_x25 .., ?_, Tactic.rf_get_x15 .., Tactic.rf_get_x26 .., (Tactic.rf_get_x23 ..).trans e64,
    Tactic.rf_get_x14 .., by rw [Tactic.rf_get_x21, hmu], ?_⟩
  · rw [Tactic.rf_get_x16, show M.getMem (V.sp + 528#64) = sptr from s210, Nat.mul_zero, BitVec.add_zero]
  · rw [Tactic.rf_get_x24, Tactic.rf_get_x20]
    simp [iotaAcc, LimbsIn, Model.limbs_zero, Model.eZero]


/-- **V-R** (`GR`, labels 300 to 360, 1737 to 1745), from T's announced `TranscriptAtH.keep`. -/
theorem gR_of (hTK : TrKeepT) : GR :=
  fun V L need r M hO hC hk =>
    r1 hTK V L need r M hO hC fun ra Ma ha => r2a hTK V L need ra Ma hO ha fun rb Mb hb =>
      r2b V L need rb Mb hO hb fun rc Mc hc => r3 hTK V L need rc Mc hO hc hk

end Rv64mc.ProofF.Keccak.VerifyLayer

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.gR_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.gR_of

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.rc_lt_stack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.rc_lt_stack
