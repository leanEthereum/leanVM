/-
  Rv64mcFaithful.ProofF.Keccak.Open.PLoops

  **A chunk's latch of `keccak::open`** (`LatchGoal`, labels 1802 to 1811 and 193 to 200, 386 to 397): from a lane's
  end (`LatchAt`), the weights left decide the next lane (`LaneAt` of `lane + 1`, label 398, its slot index checked
  against the slot kernel's length, which never fails: `25 (first + count) ≤ 2^slotBits` and at most 25 lanes), the
  next segment (`SegAt`, label 201) or the `Ok` exit (`OkAt`, label 1811). No store: the memory is the latch's, and the
  loop's facts carry over to the new register file (`Loop.congr`).

  ## Main results

  * `latch_proof`
-/

import Rv64mcFaithful.ProofF.Keccak.Open.Common
import Rv64mcFaithful.ProofF.Keccak.Open.ModelA
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Keccak.Open

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending
open Rv64mc.GenF.Verifier.Keccak.Open (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {nS nE nC need : Nat}

-- one executor run over the latch's six paths (two lanes, two bounds checks, the next segment, the exit)
set_option maxHeartbeats 340000 in
set_option rv_sym.heap true in
/-- **`LatchGoal`.** -/
theorem latch_proof : LatchGoal env p i L nS nE nC need := by
  intro X Q ret rest slot v' t' seg lane r M he F hE hLat kLane kSeg kOk
  have hLoop := hLat.1
  obtain ⟨-, hseg, hlane, h88, h90, hpcs, h168, h170, h178, hrow⟩ := hLat
  have hFr := hLoop.fr
  have hAl := hLoop.al
  have hHd := hLoop.hd
  have hMk := hLoop.masks
  have hslots : 25 * ((X.regs .x15).toNat + (X.regs .x16).toNat) ≤ 2 ^ (shapeOf X.regs).slotBits := hE.slots
  have hW1600 : X.c.weights.length ≤ 1600 := by have := hE.wlen; unfold Ctx.W at this; omega
  obtain ⟨bS, bSeg, bT, hrun, -, -, -, -, hT, -⟩ := hLoop.mid
  have hp := F.hp
  have hroom := F.roomD
  have hwf := F.win.winFacts
  unfold WinFacts at hwf
  have hal := F.al
  have hspN : X.sp.toNat = X.top.toNat - 0x770 := by
    show (X.top + 0xfffffffffffff890#64).toNat = _
    rw [Rv64mc.ProofF.Heap.toNat_neg (k := 0x770) rfl (by omega)]
  -- the slot kernel's length in the frame
  have hsl : slot.length = X.sb := by rw [sumcheck_length hrun]; simp
  have hsb := slotBits_le (shapeOf X.regs)
  have hTl : (Model.eqKernelRust slot).length = 2 ^ X.sb := by
    rw [eqKernelRust_length (by unfold Ctx.sb at hsl; omega), hsl]
  have eA0 : M.getMem (X.sp + 160#64) = BitVec.ofNat 64 (2 ^ X.sb) := by
    have h1 : M.getMem (X.at_ 0xa0) = M.getMem (X.at_ 0x700) := hHd.2.2.2.1
    have h2 := EVecAtH.len_word hT
    simp only [List.length_map, hTl] at h2
    have e : X.at_ 0x700 = X.at_ 0x6f0 + 16#64 := by unfold Ctx.at_; rw [BitVec.add_assoc]; rfl
    rw [e, h2] at h1
    exact h1
  have hnl := nl_le hW1600
  -- the frame's words the latch reads
  have e178 : M.getMem (X.sp + 376#64) = BitVec.ofNat 64 (X.W.length - 64 * lane - (X.chunk lane).length) := h178
  have e170 : M.getMem (X.sp + 368#64) = BitVec.ofNat 64 (lane + 1) := h170
  have e90 : M.getMem (X.sp + 144#64) = BitVec.ofNat 64 (25 * (X.first + seg)) := h90
  have e88 : M.getMem (X.sp + 136#64) = BitVec.ofNat 64 (seg + 1) := h88
  have e80 : M.getMem (X.sp + 128#64) = BitVec.ofNat 64 X.count := by
    rw [show M.getMem (X.sp + 128#64) = X.regs .x16 from hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact BitVec.eq_of_toNat_eq (by simp [Ctx.count])
  have hsb' : X.sb ≤ 10 := hsb
  have hcl := chunk_len X.W hlane
  have hLb : X.W.length - 64 * lane - (X.chunk lane).length < 2 ^ 64 := by
    have : X.W.length ≤ 1600 := hW1600; omega
  have hcnt : X.count < 2 ^ 64 := (X.regs .x16).isLt
  have hfst : X.first < 2 ^ 64 := (X.regs .x15).isLt
  have hpow : 2 ^ X.sb ≤ 1024 := by
    calc 2 ^ X.sb ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hsb'
      _ = 1024 := by norm_num
  have hslots' : 25 * (X.first + X.count) ≤ 2 ^ X.sb := hslots
  -- the lane facts
  have hiff : X.W.length - 64 * lane - (X.chunk lane).length = 0 ↔ lane + 1 = X.nl := left_zero_iff X.W hlane
  have hLane : ∀ hc : ¬ M.getMem (X.sp + 376#64) = 0#64, lane + 1 < X.nl := fun hc => by
    have : X.W.length - 64 * lane - (X.chunk lane).length ≠ 0 := fun h0 => hc (by rw [e178, h0])
    have := hiff.not.1 this; omega
  have hlast : M.getMem (X.sp + 376#64) = 0#64 → lane + 1 = X.nl := fun hc => by
    rw [e178] at hc
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLb] at this
    exact hiff.1 this
  have hnext : lane + 1 < X.nl → (X.chunk (lane + 1)).length =
      min 64 (X.W.length - 64 * lane - (X.chunk lane).length) := fun h => chunk_succ_len X.W h
  have hleft : lane + 1 < X.nl → X.W.length - 64 * (lane + 1) - (X.chunk (lane + 1)).length =
      X.W.length - 64 * lane - (X.chunk lane).length - min 64 (X.W.length - 64 * lane - (X.chunk lane).length) :=
    fun h => left_succ X.W h
  have hc64 : lane + 1 < X.nl → (X.chunk lane).length = 64 := fun h => by
    have h1 := chunk_len X.W hlane
    have h2 := chunks_length X.W
    have h3 := hE.wlen
    unfold Ctx.chunk; unfold Ctx.nl at h
    omega
  -- the index check never fails
  have hidx : lane + 1 < X.nl → 25 * (X.first + seg) + (lane + 1) < 2 ^ X.sb := fun h => by
    have : X.nl ≤ 25 := hnl
    nlinarith
  have e13 : M.getMem (X.sp + 368#64) + M.getMem (X.sp + 144#64) =
      BitVec.ofNat 64 (25 * (X.first + seg) + (lane + 1)) := by
    rw [e170, e90, BitVec.ofNat_add_ofNat, Nat.add_comm]
  have hpanic : lane + 1 < X.nl → M.getMem (X.sp + 160#64) ≤ M.getMem (X.sp + 368#64) + M.getMem (X.sp + 144#64) →
      False := fun h hc => by
    have := hidx h
    rw [e13, eA0, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hc
    omega
  have hR := hFr.1
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [796, 402, 3622, 3784] through [772, 386]
  have hL64 := hLb
  -- the six paths
  · -- the next lane, a whole chunk
    have hn := hLane hc_1
    rw [e178, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLb] at hc_2
    have hm : min 64 (X.W.length - 64 * lane - (X.chunk lane).length) = 64 := by simp at hc_2 ⊢; omega
    refine kLane _ _ ⟨Loop.congr hLoop hR_1.symm rfl rfl rfl rfl, hseg, hn, h88, h90, hpcs, e13,
      ?_, ?_, ?_, ?_, ?_, hrow⟩
    · show M.getMem (X.sp + 368#64) + 1#64 = _
      rw [e170, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat]
    · show M.getMem (X.at_ 0x168) = _
      rw [h168, hc64 hn, show 1024 * lane + 16 * 64 = 1024 * (lane + 1) by omega]
    · show (64#64 : Word) = _
      rw [hnext hn, hm]
    · show M.getMem (X.sp + 360#64) + 1024#64 = M.getMem (X.sp + 360#64) + _
      rw [hnext hn, hm]
    · show M.getMem (X.sp + 376#64) + 18446744073709551552#64 = _
      rw [hleft hn, hm, e178]
      exact add_neg64 hc_2 hLb
  · exact absurd hc (fun h => hpanic (hLane hc_1) h)
  · -- the next lane, the last chunk, shorter
    have hn := hLane hc_1
    rw [e178, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLb] at hc_2
    have hm : min 64 (X.W.length - 64 * lane - (X.chunk lane).length) =
        X.W.length - 64 * lane - (X.chunk lane).length := by simp at hc_2 ⊢; omega
    refine kLane _ _ ⟨Loop.congr hLoop hR_1.symm rfl rfl rfl rfl, hseg, hn, h88, h90, hpcs, e13,
      ?_, ?_, ?_, ?_, ?_, hrow⟩
    · show M.getMem (X.sp + 368#64) + 1#64 = _
      rw [e170, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat]
    · show M.getMem (X.at_ 0x168) = _
      rw [h168, hc64 hn, show 1024 * lane + 16 * 64 = 1024 * (lane + 1) by omega]
    · show M.getMem (X.sp + 376#64) = _
      rw [hnext hn, hm, e178]
    · show M.getMem (X.sp + 360#64) + M.getMem (X.sp + 376#64) <<< 4 = M.getMem (X.sp + 360#64) + _
      rw [hnext hn, hm, e178, Shared.shl4_eq _]
    · show M.getMem (X.sp + 376#64) - M.getMem (X.sp + 376#64) = _
      rw [hleft hn, hm, BitVec.sub_self, Nat.sub_self]
  · exact absurd hc (fun h => hpanic (hLane hc_1) h)
  · -- the next segment
    have hl := hlast hc_1
    have hs1 : seg + 1 < X.count := by
      rw [e88, e80] at hc
      have : seg + 1 ≠ X.count := fun h => hc (by rw [h])
      omega
    have hrow' := hrow
    rw [hl, show X.nl = (Model.chunksRust 64 X.W).length from rfl, ← rowSeg_succ] at hrow'
    refine kSeg _ _ ⟨Loop.congr hLoop hR_1.symm rfl rfl rfl rfl, hs1, ?_, ?_, ?_, ?_, hrow'⟩
    · exact e88
    · exact hMk.2.2.2.1
    · exact hMk.2.2.2.2.1
    · exact hMk.2.1
  · -- the `Ok` exit
    have hl := hlast hc_1
    have hs1 : seg + 1 = X.count := by
      rw [e88, e80] at hc
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hcnt] at this
      exact this
    have hrow' := hrow
    rw [hl, show X.nl = (Model.chunksRust 64 X.W).length from rfl, ← openRow_eq_rowLane, hs1] at hrow'
    exact kOk _ _ ⟨⟨rfl, hFr.2⟩, hAl, hLoop.mid, hrow'⟩

end Rv64mc.ProofF.Keccak.Open

/-- info: 'Rv64mc.ProofF.Keccak.Open.latch_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.Open.latch_proof
