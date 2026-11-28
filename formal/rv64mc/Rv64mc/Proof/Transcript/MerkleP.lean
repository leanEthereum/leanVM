/-
  Rv64mc.Proof.Transcript.MerkleP

  `Transcript::merkle` against its partial contract with its leaves aligned and a nonzero block length
  (`Merkle.specAlN`), over `MerklePath::root`'s contract with the leaf aligned (`Root.specAl`) and the partial
  contracts of `memcmp`, `alloc` and `handle_error`. The entry (here) tests the block length (`x & (x - 1)`, else
  the error: `Model.log2StrictRust` is `none`), the opening offset against the openings' count (else the error:
  the Model's phase is `none`), reads the height from the de Bruijn table (`Entry.debruijn`: `ctz`, the Model's),
  stores the opening offset plus one and reaches the shape's check with the opening the offset names (`PCtx`).
  The parts follow `Proof.Transcript.MerkleT`'s cuts, each against the Model: the shape's and positions' checks
  (`MerkleP.Loops`), the checked flag and the roots' check (`MerkleP.Roots`), the leaves' collection, copy and
  exit (`MerkleP.Leaves`), the error (`MerkleP.Defs.err_ok`).

  The data facts are environment facts of the image: the de Bruijn multiplier and table (`DataRef.Words`) and the
  table's address 8-byte aligned, not wrapping.

  ## Main results

  * `ok`
-/

import Rv64mc.Proof.Transcript.MerkleP.Entry
import Rv64mc.Spec.Transcript.MerkleAlN

namespace Rv64mc.Proof.Transcript.MerkleP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Protocol.Compile Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Transcript.MerkleT (shl24 shl56)
open Rv64mc.Gen.Verifier.Transcript.Transcript.Merkle (Link tmpl d_c8_14ca7de5_words d_c64_b1d69b10_words)

variable {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

set_option hygiene false in
/-- The error's invariant after the prologue: `BaseR`, `BaseP`, the slot. -/
local macro "ebase" : term =>
  `(⟨⟨by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close,
    by rv_close⟩, ⟨by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close,
    by rv_close⟩, by rv_close⟩)

set_option rv_sym.heap true in
/-- **`Transcript::merkle` keeps its contract with its leaves aligned and a nonzero block length**, with its
    80-byte frame and its callees' stack. -/
theorem ok (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hc8 : DataRef.Words env L.d_c8_14ca7de5 d_c8_14ca7de5_words)
    (hc64 : DataRef.Words env L.d_c64_b1d69b10 d_c64_b1d69b10_words)
    (hB : (L.d_c64_b1d69b10.hi + L.d_c64_b1d69b10.lo).toNat % 8 = 0)
    (hBn : (L.d_c64_b1d69b10.hi + L.d_c64_b1d69b10.lo).toNat + 64 < 2 ^ 64)
    {need needR needC needA needH : Nat} (hnR : 80 + needR ≤ need) (hnC : 80 + needC ≤ need)
    (hnA : 80 + needA ≤ need) (hnH : 80 + needH ≤ need)
    (hro : Spec.Merkle.Root.specAl env p L.root.idx needR) (hmc : MemcmpSpec env p L.memcmp.idx needC)
    (hac : AllocSpec env p L.alloc.idx needA) (hhe : NoReturn env p L.handleError.idx needH) :
    Merkle.specAlN env p i need := by
  intro t root qs
  rv_auto hp stop [2] with [hL, hc8, hc64]
  have hlay := env.layout
  have hT : top.toNat ≤ (regs .x11).toNat := by rw [← hpre_2]; exact hpre_7
  have hTl : (regs .x11).toNat + 360 < 2 ^ 64 := by simpa using hpre_8
  have hS : top.toNat ≤ (regs .x10).toNat := by rw [← hpre_2]; exact hpre_9
  have hSn : (regs .x10).toNat + 24 < 2 ^ 64 := by simpa using hpre_10
  have hTr := hpre_6
  have hPf := hTr.proof
  simp only [Layouts.Transcript.proof] at hPf
  have hqn : (MachineState.getMem m (regs .x11 + 328#64)).toNat + 48 < 2 ^ 64 := by simpa using hPf.nowrap
  have hPS : env.Live m (MachineState.getMem m (regs .x11 + 328#64)) 48 ∨
      top.toNat ≤ (MachineState.getMem m (regs .x11 + 328#64)).toNat := by
    simpa [proofAddr, hpre_2] using hpre_11
  have hq : (MachineState.getMem m (regs .x11 + 328#64)).toNat + 48 ≤ env.stackLimit.toNat ∨
      top.toNat ≤ (MachineState.getMem m (regs .x11 + 328#64)).toNat := by
    rcases hPS with h | h
    · unfold Env.Live at h; omega
    · exact Or.inr h
  have hoffw : MachineState.getMem m (regs .x11 + 344#64) = BitVec.ofNat 64 t.openingOffset := by
    simpa using hTr.openingOffset
  obtain ⟨-, -, PO, capO, hvO, hlO⟩ := id hPf
  unfold Env.Live at hlO
  have h24 : 24 * t.proof.openings.length < 2 ^ 64 := by
    have := (env.next m).isLt; simp only [Layouts.Vec.byteSize] at hlO; omega
  have hlenO : MachineState.getMem m (MachineState.getMem m (regs .x11 + 328#64) + 40#64) =
      BitVec.ofNat 64 t.proof.openings.length := by
    simpa [vecLen, Layouts.Vec.len, Layouts.Proof.merkle_openings, BitVec.add_assoc] using hvO.len_eq
  have hnO : t.proof.openings.length < 2 ^ 64 := by have := hvO.len_le; have := hvO.cap_lt; omega
  have hole := hTr.opening_le
  have herr := fun hM => err_ok (L := L) hp hk hpre_3 (by omega) hS hSn hM
  rv_sym hp stop [32, 132] with [hL, hc8, hc64, (by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
  -- the opening offset past the openings: the Model has no phase
  · refine herr (run_none_off ?_) _ _ ebase
    rw [hlenO, hoffw] at hc
    have := BitVec.le_def.1 hc
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnO, Nat.mod_eq_of_lt (by omega)] at this
    exact this
  -- the phase: the height, on to the shape's check
  · rw [hlenO, hoffw] at hc
    have hoff : t.openingOffset < t.proof.openings.length := by
      have := BitVec.lt_def.1 hc
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnO, Nat.mod_eq_of_lt (by omega)] at this
    clear hc
    obtain ⟨-, hPC⟩ := pctx_of (q := MachineState.getMem m (regs .x11 + 328#64)) hPf hpre_20 hoff
    have e24 : MachineState.getMem m (regs .x11 + 344#64) <<< 4 + MachineState.getMem m (regs .x11 + 344#64) <<< 3 =
        BitVec.ofNat 64 (24 * t.openingOffset) := by
      apply BitVec.eq_of_toNat_eq
      rw [shl24 (by rw [hoffw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), hoffw, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [← e24] at hPC
    obtain ⟨h, hh, hx13⟩ := pow2_of hpre_21 hc_1
    have hl : Model.log2StrictRust (regs .x13) = some h := by rw [hx13]; exact Model.log2StrictRust_two_pow hh
    have hph : t.proof.openings[t.openingOffset]? = some t.proof.openings[t.openingOffset] :=
      List.getElem?_eq_getElem hoff
    rv_sym hp stop [82, 132] with [hL, hc8, hc64, (by omega : env.stackLimit.toNat + 80 ≤ top.toNat)]
    generalize ho : MachineState.getMem m (MachineState.getMem m (regs .x11 + 328#64) + 32#64) +
      (MachineState.getMem m (regs .x11 + 344#64) <<< 4 + MachineState.getMem m (regs .x11 + 344#64) <<< 3) = o
      at hPC ⊢
    generalize hph' : t.proof.openings[t.openingOffset] = ph at hPC hph
    have hST : Apart (regs .x10) 24 (regs .x11) 360 := by simpa [Apart] using hpre_12
    have hSP : Apart (regs .x10) 24 (MachineState.getMem m (regs .x11 + 328#64)) 48 := by
      simpa [Apart, proofAddr] using hpre_13
    have hRs : env.Live m (regs .x12) 32 ∨ top.toNat ≤ (regs .x12).toNat := by simpa [hpre_2] using hpre_15
    have hRT : Apart (regs .x12) 32 (regs .x11) 360 := by simpa [Apart] using hpre_19
    have hql : qs.length < 2 ^ 64 := by have := hpre_17.1; omega
    have hlen := hPC.len
    have hb56 := hPC.live
    unfold Env.Live at hb56
    have hnl : ph.length < 2 ^ 64 := by have := (env.next m).isLt; omega
    have hne : regs .x11 + 344#64 ≠ env.nextAddr :=
      Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)
    have hD : (Model.TM.merkle root (regs .x13) qs (regs .x16).toNat).run t =
        some ((paths ph).map (·.leaf), { t with openingOffset := t.openingOffset + 1 }) →
        ∀ R M, DInv env ret top regs m o R M →
          rvIsa.SafeN p sp1Ctx G n Q ⟨⟨i, 204, ret, top⟩ :: rest, R, M⟩ :=
      fun hs => coll_ok hp hL hnA hnH hac hhe hpre_3 hpre_22 hT hTl hPC
        (loop4 hp hpre_3 (by omega) hpre_5 hT hTl hPC
          (fin_ok hp hk hpre_3 (by omega) hpre_5 hT hTl hPC hS hSn hST hSP hTr hoff hPS hs) _)
        (fin_ok hp hk hpre_3 (by omega) hpre_5 hT hTl hPC hS hSn hST hSP hTr hoff hPS hs)
    refine loop1 hp hpre_3 (by omega) hpre_5 hT hTl hPC hpre_16 hql hl hh hph herr (fun hsh hpq =>
      loop2 hp hpre_3 (by omega) hpre_5 hT hTl hPC hpre_17 hpre_18 hpq hsh hl hph herr (fun hpo =>
        mid_ok hp hpre_3 (by omega) hT hTl hTr hPC (by rw [hpre_16, hlen, hpq])
          (fun hck => loop3 hp hL hnR hnC hro hmc hpre_3 hpre_22 hpre_5 hT hTl hPC hpre_14 hRs hRT hsh
            (pos_eq hpq (by simpa using hpo)) hck hl hph herr
            (fun hr => hD (run_some hl hph hsh (pos_eq hpq (by simpa using hpo)) (Or.inr hr))) _)
          (fun hck => hD (run_some hl hph hsh (pos_eq hpq (by simpa using hpo)) (Or.inl hck)))) _) _ _ _
      ⟨⟨⟨⟨by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close, by rv_close,
        by rv_close⟩, ⟨Tactic.frame_out (by rv_close) rfl hne, by rv_close, by rv_close, by rv_close, by rv_close,
          by rv_close, by rv_close, by rv_close⟩, by rv_close⟩, by rv_close⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, Nat.le_refl _, fun _ _ hj => absurd hj (by omega)⟩
    all_goals rv_close
    · rw [hx13]; exact debruijn hc64 (by rv_close) hB hBn hh
    · rw [shl56 (x := m.getMem (o + 16#64)) (by rw [hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl]; omega), hlen,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnl]
    · simp only [Nat.sub_self, Nat.mul_zero]; exact (BitVec.add_zero _).symm
  -- the block length is not a power of two
  · exact herr (run_none_log (log2_none hc)) _ _ ebase

end Rv64mc.Proof.Transcript.MerkleP

/-- info: 'Rv64mc.Proof.Transcript.MerkleP.ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Transcript.MerkleP.ok
