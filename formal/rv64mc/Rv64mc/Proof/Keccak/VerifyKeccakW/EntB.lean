/-
  Rv64mc.Proof.Keccak.VerifyKeccakW.EntB

  `VerifyKeccakT.p81` with values (labels 81 to 103, `p81W`): `samples(64 - s0)`, the model's `samples(segment_bits)`
  (which always succeeds, `Model.samples_some`), into `sp + 0x50` through `Ent.saW`, then
  `concat(instance[4..], segment)` into `sp + 0x68` through `Ent.ccW`, each slice read from the array the code builds
  (`slice_inst`, `slice_seg`); to `J103W`, what is left `afterSegment segment`.

  ## Main definitions

  * `J103W`

  ## Main results

  * `p81W`, `slice_inst`, `slice_seg`, `muW_hdr`, `seg_le5`, `sub64`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakW.EntA

namespace Rv64mc.Proof.Keccak.VerifyKeccakW.Ent

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-- After the point's `concat` (label 103) with values: `J103`, the segment's challenges at `sp + 0x50`, the point
    `instance[4..] ++ segment` at `sp + 0x68`, what is left `afterSegment`. -/
def J103W (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (t : Model.TState)
    (inst output : List E) (R : Reg → Word) (M : MachineState) : Prop :=
  J103 env ret top regs m R M ∧ ∃ (segment : List E) (tk : Model.TState),
    Rest env M regs t inst output (afterSegment (shOf regs) inst output segment) tk ∧
    segment.length = segBits (shOf regs) ∧ MuW env M (top + 18446744073709549152#64) segment ∧
    MuW env M (top + 18446744073709549176#64) (inst.drop 4 ++ segment)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState} {t : Model.TState}
  {inst output : List E}

/-- At most `12` deep, at most `5` segment bits. -/
theorem seg_le5 (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) : segBits (shOf regs) ≤ 5 := by
  have hd := hP.2.2.2.2.2.2.2
  show segBits ⟨(regs .x12).toNat, (regs .x13).toNat⟩ ≤ 5
  rw [segBits_table _ _ (by omega)]
  have key : ∀ x < 13, segBitsT.getD x 0 ≤ 5 := by decide
  exact key _ (by omega)

/-- `64 - s0` with `s0 = 64 - k`. -/
theorem sub64 {k : Nat} (hk : k ≤ 64) : 64#64 - BitVec.ofNat 64 (64 - k) = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- `KeepHA` keeps the heap. -/
theorem KeepHA.heap {M X : MachineState} (h : KeepHA env top M X) : HeapKept env M X :=
  ⟨h.1, fun b hb => h.2 b (.inl hb)⟩

/-- **A vector `MuW` kept** by a memory keeping the heap and the header's three words. -/
theorem muW_hdr {M X : MachineState} {a : Word} {xs : List E} (h : MuW env M a xs) (hK : HeapKept env M X)
    (h0 : X.getMem a = M.getMem a) (h8 : X.getMem (a + 8#64) = M.getMem (a + 8#64))
    (h16 : X.getMem (a + 16#64) = M.getMem (a + 16#64)) : MuW env X a xs := by
  obtain ⟨ptr, cap, hv, hl⟩ := h
  refine ⟨ptr, cap, ⟨?_, ?_, ?_, hv.len_le, hv.cap_lt, hv.elems.keep (hK.keeps hl)⟩, hK.live hl⟩
  · rw [Runtime.VecHdrT.vecPtr_eq, h8]; exact hv.ptr_eq
  · rw [Runtime.VecHdrT.vecCap_eq, h0, ← Runtime.VecHdrT.vecCap_eq]; exact hv.cap_eq
  · rw [Runtime.VecHdrT.vecLen_eq, h16]; exact hv.len_eq

/-- **A nonempty vector's elements are a slice `concat` takes**, its pointer and length copied into the array. -/
theorem slice_seg {M M' : MachineState} {a arr sp : Word} {k : Nat} {xs : List E}
    (hv : VecT env M a 16) (hm : MuW env M a xs) (hne : xs ≠ []) (hK : HeapKept env M M')
    (hp : M'.getMem (arr + BitVec.ofNat 64 (16 * k)) = M.getMem (a + 8#64))
    (hl : M'.getMem (arr + BitVec.ofNat 64 (16 * k + 8)) = M.getMem (a + 16#64)) :
    ConcatSlice.Slice env M' sp arr k xs := by
  obtain ⟨ptr, cap, hva, hlv⟩ := hm
  have ep : M.getMem (a + 8#64) = ptr := hva.ptr_eq
  have el : M.getMem (a + 16#64) = BitVec.ofNat 64 (xs.map Model.limbs).length := hva.len_eq
  have ec : M.getMem a = BitVec.ofNat 64 cap := by rw [← Runtime.VecHdrT.vecCap_eq]; exact hva.cap_eq
  obtain ⟨hb, -, -⟩ := vecOk_of hv
  have hpos : 0 < xs.length := List.length_pos_of_ne_nil hne
  have hle := hva.len_le
  have hcl := hva.cap_lt
  simp only [List.length_map] at hle
  rw [ec, ep] at hb
  have hlv' := hK.live hlv
  unfold Env.Live at hlv'
  simp only [List.length_map, Layouts.E.byteSize] at hlv'
  have hnx := (env.next M').isLt
  unfold ConcatSlice.Slice
  rw [hp, hl, ep, el]
  refine ⟨⟨rfl, hva.elems.keep (hK.keeps hlv)⟩, .inr ⟨?_, .inl (by omega), by omega⟩⟩
  rcases hb with h0 | ⟨-, -, hal⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h0; omega
  · exact hal

/-- **`instance[4..]` is a slice `concat` takes**, its pointer and length stored into the array. -/
theorem slice_inst {M' : MachineState} {arr sp : Word} (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m)
    (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M') (hlim : env.stackLimit.toNat ≤ top.toNat)
    (h2 : regs .x2 = top) (h4 : 4 ≤ (regs .x15).toNat)
    (hp : M'.getMem (arr + BitVec.ofNat 64 (16 * 0)) = regs .x14 + 64#64)
    (hl : M'.getMem (arr + BitVec.ofNat 64 (16 * 0 + 8)) = regs .x15 + 18446744073709551612#64) :
    ConcatSlice.Slice env M' sp arr 0 (inst.drop 4) := by
  have hL := len_inst hP
  have hE := Multilinear.OwnSliceT.EListAt.drop (inst_keep hP hB hlim h2) 4
  have hLv := hP.2.2.2.1
  have hn0 := hB.1.1.1
  unfold Env.Live at hLv
  simp only [Layouts.E.byteSize] at hLv
  have hnx := (env.next M').isLt
  have e64 : (regs .x14 + 64#64).toNat = (regs .x14).toNat + 64 := toNat_add_ofNat (by omega)
  unfold ConcatSlice.Slice
  rw [hp, hl]
  refine ⟨⟨?_, by rw [List.map_drop]; exact hE⟩, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [sub4_toNat h4, BitVec.toNat_ofNat, List.length_map, List.length_drop, hL]
    omega
  · by_cases hd : inst.drop 4 = []
    · exact .inl hd
    refine .inr ⟨?_, .inl ?_, ?_⟩
    · rcases hC.sI with h0 | ⟨-, -, hal⟩
      · omega
      · rw [e64]; omega
    · rw [e64, List.length_drop]; omega
    · rw [e64, List.length_drop]; omega

/-- Reads of the slices' array through the stores into the frame. -/
local macro "rds" : tactic => `(tactic| (
  simp only [Nat.reduceMul, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off]))

set_option hygiene false in
/-- `KeepHA` from `m1` across stores into the frame. -/
local macro "kha" : tactic => `(tactic| (repeat (first | exact KeepHA.refl _ |
  refine KeepHA.slot ?_ hnx1 hlim (by decide))))

set_option rv_sym.heap true in
/-- **The segment's challenges and the point with values** (labels 81 to 103): from `I81W` to `J103W`. -/
theorem p81W (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needC : Nat} (hnS : 2544 + needS ≤ need) (hnC : 2544 + needC ≤ need)
    (hsa : Transcript.SamplesT.specT env p L.samples.idx needS) (hsP : Samples.spec env p L.samples.idx needS)
    (hcc : Runtime.ConcatSliceEW.FnT env p L.concat.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) (h2 : regs .x2 = top)
    (hnext : ∀ R M, J103W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 206, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I81W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 162, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2', h9, h18, h19, h20, h21, h4, h48, hB⟩, h8, tk, hrun, hT⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hT0 : top.toNat ≤ (regs .x11).toNat := h2 ▸ hP.2.1.1.1
  have hs5 := seg_le5 hP
  obtain ⟨-, -, hs1⟩ := segments_le (sh := shOf regs) hP.2.2.2.2.2.2.2
  obtain ⟨segment, t2, hsr, hsl⟩ := Model.samples_some (segBits (shOf regs)) tk
  have hsa1 := saW (ret := ret) hsa hsP hC.tO hlim htop h16 hT0 (s := 18446744073709549152#64) (by decide)
    (by decide) (by decide) hsr hs1 (by omega)
  have hne : [inst.drop 4, segment].flatten ≠ [] := by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, ne_eq, List.append_eq_nil_iff, not_and]
    intro _ h; rw [h] at hsl; simp at hsl; omega
  have hcc' := ccW (ret := ret) hcc hC.tO hlim htop h16 hT0 (s := 18446744073709549176#64)
    (a := 18446744073709550448#64) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) t2
    [inst.drop 4, segment] hne
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x9 = regs .x10 ∧ R .x18 = regs .x11 ∧
    R .x19 = regs .x15 ∧ R .x20 = regs .x13 ∧ R .x21 = regs .x14 := ⟨h2', h9, h18, h19, h20, h21⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro h48 hT))
  have hV := fun (_ : True) => And.intro hrun (And.intro hsr hsl)
  clear hB h2' h9 h18 h19 h20 h21 h48 hT hrun hsr hsl
  rv_introT hR
  rv_symT hp stop [206] with [hL, hlim] using [hsa1, hcc']
  · have hB := hX.down.1
    unfold SaPreW TrPre
    refine ⟨⟨rfl, rfl, rfl, bs_slot hC.tO hlim (by decide) (by decide) hB⟩,
      keepHA_tr hB hT0 hX.down.2.2 (keepHA_slot hB hlim (by decide)), ?_⟩
    show 64#64 - R .x8 = _
    rw [h8, sub64 (by omega)]
  · unfold SaPostW SaPost at hret1_16
    obtain ⟨⟨b1, f1, v1⟩, hH1, hM1, hT1⟩ := hret1_16
    have hnx1 := b1.1.1.2.1
    obtain ⟨-, -, hsl⟩ := hV trivial
    have hne' : segment ≠ [] := fun h => by rw [h] at hsl; simp at hsl; omega
    have b6 := bs_slot hC.tO hlim (by decide) (by decide) (bs_slot hC.tO hlim (by decide) (by decide)
      (bs_slot hC.tO hlim (by decide) (by decide) (bs_slot hC.tO hlim (by decide) (by decide)
      (bs_slot hC.tO hlim (by decide) (by decide) (bs_slot hC.tO hlim (by decide) (by decide) b1
        (c := 18446744073709549104#64) (v := regs .x14))
        (c := 18446744073709550448#64) (v := regs .x14 + 64#64))
        (c := 18446744073709549088#64) (v := regs .x15 + 18446744073709551612#64))
        (c := 18446744073709550456#64) (v := regs .x15 + 18446744073709551612#64))
        (c := 18446744073709550464#64) (v := m1.getMem (top + 18446744073709549160#64)))
        (c := 18446744073709550472#64) (v := m1.getMem (top + 18446744073709549168#64))
    have hn6 := b6.1.1.1
    have hx6 := b6.1.1.2.1
    have ok1 := vecOk_of v1
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at ok1
    unfold CcPreW CcPre
    refine ⟨⟨rfl, rfl, rfl, (by show 0 < (2#64).toNat; decide), (by show (2#64).toNat ≤ 3; decide),
      fun k hk => ?_, b6⟩, keepHA_tr b1 hT0 hT1 (by kha), ⟨rfl, fun k hk => ?_⟩⟩
    · have hk2 : k = 0 ∨ k = 1 := by change k < (2#64).toNat at hk; simp only [BitVec.toNat_ofNat] at hk; omega
      rcases hk2 with rfl | rfl
      · simp only [Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen, Nat.mul_zero, Nat.zero_add]
        rdf
        refine e_sliceT_own hW (m0 := m) (n := regs .x15 + 18446744073709551612#64) ?_ (le_trans hn6 hx6)
          (by rw [slot_eq hlim (by decide)]; omega) (by omega) hn6
        rw [sub4_toNat h4]
        have hs := hC.sI.drop (k := 4) h4
        simp only [Nat.reduceMul] at hs
        exact hs
      · simp only [Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen, Nat.reduceMul, Nat.reduceAdd]
        rdf
        have hn1 : (env.next m1).toNat ≤ (env.next ((((((MachineState.setMem m1 (top + 18446744073709549104#64)
            (regs .x14)).setMem (top + 18446744073709550448#64) (regs .x14 + 64#64)).setMem
            (top + 18446744073709549088#64) (regs .x15 + 18446744073709551612#64)).setMem
            (top + 18446744073709550456#64) (regs .x15 + 18446744073709551612#64)).setMem
            (top + 18446744073709550464#64) (MachineState.getMem m1 (top + 18446744073709549160#64))).setMem
            (top + 18446744073709550472#64) (MachineState.getMem m1 (top + 18446744073709549168#64)))).toNat := by
          rw [next_slot hlim (by decide), next_slot hlim (by decide), next_slot hlim (by decide),
            next_slot hlim (by decide), next_slot hlim (by decide), next_slot hlim (by decide)]
        refine e_sliceT_vec (c := m1.getMem (top + 18446744073709549152#64)) hW ?_ ?_
        · exact ok1.mono hn1
        · exact hx6
    · have hk2 : k = 0 ∨ k = 1 := by simp only [List.length_cons, List.length_nil] at hk; omega
      rcases hk2 with rfl | rfl
      · exact slice_inst (arr := top + 18446744073709550448#64) hP hC b6 (by omega) h2 h4 (by rds) (by rds)
      · exact slice_seg (arr := top + 18446744073709550448#64) v1 hM1 hne' (KeepHA.heap (by kha)) (by rds)
          (by rds)
  · unfold SaPostW SaPost at hret1_16
    obtain ⟨⟨b1, f1, v1⟩, hH1, hM1, hT1⟩ := hret1_16
    unfold VPostW VPost at hret2_16
    obtain ⟨⟨b2, f2, v2⟩, hK2, hT2, hM2⟩ := hret2_16
    have hnx1 := b1.1.1.2.1
    obtain ⟨hrun, hsr, hsl⟩ := hV trivial
    have rd2 := fun c h1 h2 => fk_rd (c := c) f2 hlim (by decide) h1 h2
    have rd1 := fun c h1 h2 => fk_rd (c := c) f1 hlim (by decide) h1 h2
    have hn2 : (env.next m1).toNat ≤ (env.next m2).toNat := by
      have := hret2_14.1
      rw [next_slot hlim (by decide), next_slot hlim (by decide), next_slot hlim (by decide),
        next_slot hlim (by decide), next_slot hlim (by decide), next_slot hlim (by decide)] at this
      exact this
    have hK : KeepHA env top m1 m2 := KeepHA.trans (by kha) hK2
    have hX2 := hX.down.2.1
    refine hnext _ _ ⟨⟨rfl, rfl, rfl, rfl, h4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, v2, b2⟩, segment, t2,
      ⟨hrun.trans (run_bind_some hsr), hT2⟩, hsl, ?_, ?_⟩
    · rw [rd2 _ (by decide) (by decide)]; rdf
      rw [rd1 _ (by decide) (by decide)]; rdf; exact hX2
    · rw [rd2 _ (by decide) (by decide)]; rdf
      rw [rd1 _ (by decide) (by decide)]; rdf
    · rw [rd2 _ (by decide) (by decide)]; rdf
    · rw [rd2 _ (by decide) (by decide)]; rdf; exact sub4
    · refine VerifyLayerT.vec_keep3 v1 hn2 ?_ ?_ ?_ <;>
        ((try simp only [BitVec.add_assoc, BitVec.reduceAdd]); rw [rd2 _ (by decide) (by decide)]; rdf)
    · show m1.getMem (top + 18446744073709549160#64) = _
      rw [rd2 _ (by decide) (by decide)]; rdf
    · show m1.getMem (top + 18446744073709549168#64) = _
      rw [rd2 _ (by decide) (by decide)]; rdf
    · refine muW_hdr hM1 hK.heap ?_ ?_ ?_ <;>
        ((try simp only [BitVec.add_assoc, BitVec.reduceAdd]); rw [rd2 _ (by decide) (by decide)]; rdf)
    · simpa only [List.flatten_cons, List.flatten_nil, List.append_nil] using hM2

end Rv64mc.Proof.Keccak.VerifyKeccakW.Ent

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.seg_le5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.seg_le5

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.sub64' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.sub64

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.KeepHA.heap' does not depend on any axioms -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.KeepHA.heap

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.muW_hdr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.muW_hdr

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.slice_seg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.slice_seg

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.slice_inst' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.slice_inst

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.p81W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakW.Ent.p81W
