/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PE1

  **V-E1 of `verify_layer`**: `KeccakLayer` (`GE1a`, labels 1444 to 1486: `Err(KeccakLayer)` written, then
  `eq_lane`, `eq_z` and `t` freed in turn, each where it has a block, to the ladder at `local`), and the forwarded
  `Err`s (`GE1b`, `GE1c`, `GE1d`, labels 1487 to 1518: the callee's error written to the result's slot, three words,
  then the ladder's registers loaded, to the ladder's step).

  ## Main definitions

  * `errSlot3`, `errSlot2`, `LadPre`, the private cuts `C1450`, `C1461`, `C1475`

  ## Main results

  * `errSlot3_facts`, `errSlot2_facts`, `res3_win`, `bufH_ofNat`, `LadPre.keep`, `c1444_facts`
  * `gE1a_proof`, `gE1b_proof`, `gE1c_proof`, `gE1d_proof`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PErr
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PLadder
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.PAA

namespace Rv64mc.ProofF.Keccak.VerifyLayer

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.ProofF.Heap

/-- The result's slot after a forwarded error's three stores. -/
abbrev errSlot3 (M : MachineState) (res a b c : Word) : MachineState :=
  ((M.setMem res a).setMem (res + 8#64) b).setMem (res + 16#64) c

/-- **The three stores keep `Base`**, leave the first word in the slot, and keep the frame's words. -/
theorem errSlot3_facts {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {r r' : Reg → Word} {M : MachineState} {a b c : Word}
    (hB : Base V bs spent r M) (h2 : r' .x2 = V.sp) :
    Base V bs spent r' (errSlot3 M V.res a b c) ∧ (errSlot3 M V.res a b c).getMem V.res = a ∧
      ∀ off, off < 0x4e0 → (errSlot3 M V.res a b c).getMem (V.sl off) = M.getMem (V.sl off) := by
  obtain ⟨-, ⟨-, hle, hhi⟩, -⟩ := hO.vl
  rw [hO.sp0] at hle
  have hle' : V.top.toNat ≤ V.res.toNat := hle
  have hhi' : V.res.toNat + 88 ≤ 0xc0000000 := hhi
  have hfrm := hO.frame
  have e8 : (V.res + 8#64).toNat = V.res.toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e16 : (V.res + 16#64).toNat = V.res.toNat + 16 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨base_slot hO (base_slot hO (base_slot hO hB le_rfl (by omega) h2) (by omega) (by omega) h2)
    (by omega) (by omega) h2, ?_, fun off ho => ?_⟩
  · rw [MachineState.getMem_setMem_ne fun e => by
      have := congrArg BitVec.toNat e; rw [e16] at this; omega, MachineState.getMem_setMem_ne fun e => by
      have := congrArg BitVec.toNat e; rw [e8] at this; omega, MachineState.getMem_setMem_eq]
  · have t : (V.sl off).toNat = V.top.toNat - 0x4e0 + off := sl_toNat hO ho
    rw [MachineState.getMem_setMem_ne fun e => by
        have := congrArg BitVec.toNat e; rw [e16] at this; omega,
      MachineState.getMem_setMem_ne fun e => by
        have := congrArg BitVec.toNat e; rw [e8] at this; omega,
      MachineState.getMem_setMem_ne fun e => by have := congrArg BitVec.toNat e; omega]

/-- The windows and alignments of the result slot's first three words. -/
theorem res3_win {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need) :
    inWindow V.res 8 = true ∧ inWindow (V.res + 8#64) 8 = true ∧ inWindow (V.res + 16#64) 8 = true ∧
      V.res.toNat % 8 = 0 ∧ (V.res + 8#64).toNat % 8 = 0 ∧ (V.res + 16#64).toNat % 8 = 0 := by
  obtain ⟨-, ⟨hra, hle, hhi⟩, -⟩ := hO.vl
  rw [hO.sp0] at hle
  have hra' : V.res.toNat % 8 = 0 := hra
  have hle' : V.top.toNat ≤ V.res.toNat := hle
  have hhi' : V.res.toNat + 88 ≤ 0xc0000000 := hhi
  have hfrm := hO.frame
  have e8 : (V.res + 8#64).toNat = V.res.toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e16 : (V.res + 16#64).toNat = V.res.toNat + 16 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨?_, ?_, ?_, hra', ?_, ?_⟩ <;> (try rw [inWindow_iff]) <;> (try rw [e8]) <;> (try rw [e16]) <;> omega

/-- **A buffer's capacity read back from its word**: a block in use is in the heap, so its capacity is below
`2^64`. -/
theorem bufH_ofNat {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {M : MachineState} (hH : Heap V bs spent M) {p : Word} {c : Nat}
    {bl : List Hole} (hsub : ∀ b ∈ bl, b ∈ bs) (h : BufH p (16 * c) bl) :
    BufH p (16 * (BitVec.ofNat 64 c).toNat) bl := by
  have hc : c < 2 ^ 64 := by
    rcases h with ⟨h0, -⟩ | ⟨-, b, rfl, -, hs⟩
    · omega
    · obtain ⟨⟨g, hat, -⟩, -⟩ := hH
      have hk' := hat.1.2.2.1.block b (List.mem_append_left _ (hsub b (List.mem_singleton_self _)))
      have htp := hat.1.2.1
      rw [hO.hae] at htp; simp only [AllocEnv.image, Hole.stop] at hk' htp
      have := le_alignSize (16 * c)
      omega
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

set_option hygiene false in
/-- The windows and code checks of the three stores into the result's slot. -/
macro "res3_side" : tactic => `(tactic| (
  all_goals try first
    | exact w0 | exact w8 | exact w16
    | exact hW.noCodeAt_of_code rfl w0 (by decide)
    | exact hW.noCodeAt_of_code (by simp only [MachineState.code_setMem]) w8 (by decide)
    | exact hW.noCodeAt_of_code (by simp only [MachineState.code_setMem]) w16 (by decide)))

theorem gE1b_proof : GE1b := by
  intro V L need r M hO hC hk
  obtain ⟨bP, bM, bE, pcap, pptr, eptr, ⟨hrun, hnf, hB, h48⟩, hbP, h50, h58, h8, h10, hmu, hbE, h210, h238,
    h22⟩ := hC
  have hp := hO.hp
  have hL := hO.hL
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hst := hO.pre.1.2.1
  have hsl := hO.pre.2.stackLimit_ge
  have hal : V.sp.toNat % 16 = 0 := by omega
  have h48' : M.getMem (V.sp + 72#64) = V.res := h48
  obtain ⟨w0, w8, w16, a0, a8, a16⟩ := res3_win hO
  have hR := And.intro hB.1 h22
  unfold At
  rv_introT hR
  rv_symTH hp stop [3078] with [hL]
  all_goals simp only [h48'] at *
  res3_side
  obtain ⟨hB3, hres3, hsl3⟩ := errSlot3_facts hO hB (a := 18446744073709551615#64) (b := r .x24) (c := r .x25)
    (r' := fun _ => V.sp) rfl
  dsimp only [errSlot3] at hB3 hres3 hsl3
  generalize ((M.setMem V.res 18446744073709551615#64).setMem (V.res + 8#64) (r .x24)).setMem (V.res + 16#64)
    (r .x25) = M3 at hB3 hres3 hsl3 ⊢
  obtain ⟨mptr, hm38, hbM⟩ := hmu
  refine hk _ _ ⟨bP ++ bM ++ bE, _, ⟨hrun, hnf, ⟨rfl, hB3.2⟩, hres3⟩, fun _ => ⟨?_, ?_⟩, pcap, bP, ?_, ?_,
    bM, bE, ⟨mptr, ?_, hbM⟩, ⟨eptr, ?_, hbE⟩, ?_, rfl⟩
  · rw [Tactic.rf_get_x8]; exact (hsl3 8 (by decide)).trans h8
  · rw [Tactic.rf_get_x9]; exact (hsl3 16 (by decide)).trans h10
  · rw [Tactic.rf_get_x18]; exact (hsl3 0x50 (by decide)).trans h50
  · have e : M3.getMem (V.sp + 88#64) = pptr := (hsl3 0x58 (by decide)).trans h58
    rw [Tactic.rf_get_x22, e]; exact hbP
  · exact (hsl3 0x38 (by decide)).trans hm38
  · exact (hsl3 0x210 (by decide)).trans h210
  · rw [Tactic.rf_get_x19]; exact (hsl3 0x238 (by decide)).trans h238

theorem gE1c_proof : GE1c := by
  intro V L need r M hO hC hk
  obtain ⟨bP, bM, bE, bPt, pcap, pptr, eptr, ⟨hrun, hnf, hB, h48⟩, hbP, h50, h58, h8, h10, hmu, hbE, h210, hbPt,
    h238⟩ := hC
  have hp := hO.hp
  have hL := hO.hL
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hst := hO.pre.1.2.1
  have hsl := hO.pre.2.stackLimit_ge
  have hal : V.sp.toNat % 16 = 0 := by omega
  have h48' : M.getMem (V.sp + 72#64) = V.res := h48
  obtain ⟨w0, w8, w16, a0, a8, a16⟩ := res3_win hO
  have hR := hB.1
  unfold At
  rv_introT hR
  rv_symTH hp stop [3058] with [hL]
  all_goals simp only [h48'] at *
  res3_side
  obtain ⟨hB3, hres3, hsl3⟩ := errSlot3_facts hO hB (a := 18446744073709551615#64) (b := r .x12) (c := r .x8)
    (r' := fun _ => V.sp) rfl
  dsimp only [errSlot3] at hB3 hres3 hsl3
  generalize ((M.setMem V.res 18446744073709551615#64).setMem (V.res + 8#64) (r .x12)).setMem (V.res + 16#64)
    (r .x8) = M3 at hB3 hres3 hsl3 ⊢
  obtain ⟨mptr, hm38, hbM⟩ := hmu
  refine hk _ _ ⟨bP ++ bM ++ bE ++ bPt, _, ⟨hrun, hnf, ⟨rfl, hB3.2⟩, hres3⟩, fun _ => ⟨?_, ?_⟩, pcap, bP, ?_, ?_,
    bM, bE, bPt, ⟨mptr, ?_, hbM⟩, ⟨eptr, ?_, hbE⟩, ?_, ?_, rfl⟩
  · rw [Tactic.rf_get_x8]; exact (hsl3 8 (by decide)).trans h8
  · rw [Tactic.rf_get_x9]; exact (hsl3 16 (by decide)).trans h10
  · rw [Tactic.rf_get_x18]; exact (hsl3 0x50 (by decide)).trans h50
  · have e : M3.getMem (V.sp + 88#64) = pptr := (hsl3 0x58 (by decide)).trans h58
    rw [Tactic.rf_get_x22, e]; exact hbP
  · exact (hsl3 0x38 (by decide)).trans hm38
  · exact (hsl3 0x210 (by decide)).trans h210
  · rw [Tactic.rf_get_x19]; exact (hsl3 0x238 (by decide)).trans h238
  · rw [Tactic.rf_get_x24, Tactic.rf_get_x23]; exact hbPt

theorem gE1d_proof : GE1d := by
  intro V L need r M hO hC hk
  obtain ⟨bP, bM, bE, bPt, bL, pcap, pptr, eptr, ⟨hrun, hnf, hB, h48⟩, hbP, h50, h58, h8, h10, hmu, hbE, h210,
    ⟨pp, cp, h170, hbPt, h23⟩, h10m, ⟨cl, lptr, h178, h180, hbL⟩, h238⟩ := hC
  have hp := hO.hp
  have hL := hO.hL
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hst := hO.pre.1.2.1
  have hsl := hO.pre.2.stackLimit_ge
  have hal : V.sp.toNat % 16 = 0 := by omega
  have h48' : M.getMem (V.sp + 72#64) = V.res := h48
  obtain ⟨w0, w8, w16, a0, a8, a16⟩ := res3_win hO
  have hR := And.intro hB.1 h10m
  unfold At
  rv_introT hR
  rv_symTH hp stop [3038] with [hL]
  all_goals simp only [h48'] at *
  res3_side
  obtain ⟨hB3, hres3, hsl3⟩ := errSlot3_facts hO hB (a := 18446744073709551615#64) (b := r .x25) (c := r .x24)
    (r' := fun _ => V.sp) rfl
  dsimp only [errSlot3] at hB3 hres3 hsl3
  generalize ((M.setMem V.res 18446744073709551615#64).setMem (V.res + 8#64) (r .x25)).setMem (V.res + 16#64)
    (r .x24) = M3 at hB3 hres3 hsl3 ⊢
  obtain ⟨mptr, hm38, hbM⟩ := hmu
  have hH := hB3.2.2.2.2.2
  refine hk _ _ ⟨bP ++ bM ++ bE ++ bPt ++ bL, _, ⟨hrun, hnf, ⟨rfl, hB3.2⟩, hres3⟩, fun _ => ⟨?_, ?_⟩, pcap, bP,
    ?_, ?_, bM, bE, bPt, bL, ⟨mptr, ?_, hbM⟩, ⟨eptr, ?_, hbE⟩, ?_, ?_, ?_, rfl⟩
  · rw [Tactic.rf_get_x8]; exact (hsl3 8 (by decide)).trans h8
  · rw [Tactic.rf_get_x9]; exact (hsl3 16 (by decide)).trans h10
  · rw [Tactic.rf_get_x18]; exact (hsl3 0x50 (by decide)).trans h50
  · have e : M3.getMem (V.sp + 88#64) = pptr := (hsl3 0x58 (by decide)).trans h58
    rw [Tactic.rf_get_x22, e]; exact hbP
  · exact (hsl3 0x38 (by decide)).trans hm38
  · exact (hsl3 0x210 (by decide)).trans h210
  · rw [Tactic.rf_get_x19]; exact (hsl3 0x238 (by decide)).trans h238
  · have e : M3.getMem (V.sp + 368#64) = pp := (hsl3 0x170 (by decide)).trans h170
    rw [Tactic.rf_get_x24, Tactic.rf_get_x23, e, h23]
    exact bufH_ofNat hO hH (fun b hb => by simp [hb]) hbPt
  · have e : M3.getMem (V.sp + 376#64) = BitVec.ofNat 64 cl := (hsl3 0x178 (by decide)).trans h178
    rw [Tactic.rf_get_x20, e, (hsl3 0x180 (by decide)).trans h180]
    exact bufH_ofNat hO hH (fun b hb => by simp [hb]) hbL

/-! ## `KeccakLayer` (labels 1444 to 1486) -/

/-- The result's slot after `Err(KeccakLayer)`'s two stores. -/
abbrev errSlot2 (M : MachineState) (res v : Word) : MachineState :=
  (M.setMem res 18446744073709551615#64).setMem (res + 8#64) v

/-- **The two stores keep `Base`**, leave the niche in the slot, and keep the frame's words. -/
theorem errSlot2_facts {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {bs : List Hole} {spent : Nat} {r r' : Reg → Word} {M : MachineState} {v : Word}
    (hB : Base V bs spent r M) (h2 : r' .x2 = V.sp) :
    Base V bs spent r' (errSlot2 M V.res v) ∧ (errSlot2 M V.res v).getMem V.res = 0xffffffffffffffff#64 ∧
      ∀ off, off < 0x4e0 → (errSlot2 M V.res v).getMem (V.sl off) = M.getMem (V.sl off) := by
  obtain ⟨-, ⟨-, hle, hhi⟩, -⟩ := hO.vl
  rw [hO.sp0] at hle
  have hle' : V.top.toNat ≤ V.res.toNat := hle
  have hhi' : V.res.toNat + 88 ≤ 0xc0000000 := hhi
  have hfrm := hO.frame
  have e8 : (V.res + 8#64).toNat = V.res.toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨base_slot hO (base_slot hO hB le_rfl (by omega) h2) (by omega) (by omega) h2, ?_, fun off ho => ?_⟩
  · rw [MachineState.getMem_setMem_ne fun e => by
      have := congrArg BitVec.toNat e; rw [e8] at this; omega, MachineState.getMem_setMem_eq]
  · have t : (V.sl off).toNat = V.top.toNat - 0x4e0 + off := sl_toNat hO ho
    rw [MachineState.getMem_setMem_ne fun e => by
        have := congrArg BitVec.toNat e; rw [e8] at this; omega,
      MachineState.getMem_setMem_ne fun e => by have := congrArg BitVec.toNat e; omega]

/-- **The ladder's blocks and words** that `KeccakLayer`'s frees keep: the allocator's static and its `HoleList`
(from label 1448), the product, `mu`, `equalities`, the point and `local`. -/
def LadPre (V : Ent) (bs : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ pcap bP bM bE bPt bL, r .x18 = BitVec.ofNat 64 pcap ∧ BufH (r .x22) (16 * pcap) bP ∧
    (∃ mptr, M.getMem (V.sl 0x38) = mptr ∧ BufH mptr 256 bM) ∧
    (∃ eptr, M.getMem (V.sl 0x210) = eptr ∧ BufH eptr (24 * V.c.point.length) bE) ∧
    M.getMem (V.sl 0x238) = BitVec.ofNat 64 V.c.point.length ∧
    BufH (M.getMem (V.sl 0x170)) (16 * (r .x23).toNat) bPt ∧
    BufH (M.getMem (V.sl 0x180)) (16 * (M.getMem (V.sl 0x178)).toNat) bL ∧ bs = bP ++ bM ++ bE ++ bPt ++ bL

theorem LadPre.keep {V : Ent} {bs : List Hole} {r r' : Reg → Word} {M M' : MachineState} (h : LadPre V bs r M)
    (hs : ∀ off, off < 0x4e0 → M'.getMem (V.sl off) = M.getMem (V.sl off)) (h18 : r' .x18 = r .x18)
    (h22 : r' .x22 = r .x22) (h23 : r' .x23 = r .x23) : LadPre V bs r' M' := by
  obtain ⟨pcap, bP, bM, bE, bPt, bL, e18, hbP, ⟨mptr, hm, hbM⟩, ⟨eptr, he, hbE⟩, h238, hbPt, hbL, rfl⟩ := h
  refine ⟨pcap, bP, bM, bE, bPt, bL, h18.trans e18, h22 ▸ hbP, ⟨mptr, (hs _ (by decide)).trans hm, hbM⟩,
    ⟨eptr, (hs _ (by decide)).trans he, hbE⟩, (hs _ (by decide)).trans h238, ?_, ?_, rfl⟩
  · rw [hs _ (by decide), h23]; exact hbPt
  · rw [hs _ (by decide), hs _ (by decide)]; exact hbL

/-- **Label 1450**: `Err(KeccakLayer)` written, the allocator's words loaded; `eq_lane`, `eq_z` and `t` still to
free. -/
def C1450 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bs bT bZ bN spent, ErrSt V (bs ++ bT ++ bZ ++ bN) spent r M ∧ LadPre V bs r M ∧
    r .x8 = 0xa0002008#64 ∧ r .x9 = 0xa0002010#64 ∧
    BufH (M.getMem (V.sl 0x150)) (16 * (M.getMem (V.sl 0x148)).toNat) bN ∧
    BufH (M.getMem (V.sl 0x270)) (16 * (M.getMem (V.sl 0x268)).toNat) bZ ∧
    BufH (r .x25) (16 * (M.getMem (V.sl 0x158)).toNat) bT

/-- **Label 1461**: `eq_lane` freed. -/
def C1461 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bs bT bZ spent, ErrSt V (bs ++ bT ++ bZ) spent r M ∧ LadPre V bs r M ∧
    r .x8 = 0xa0002008#64 ∧ r .x9 = 0xa0002010#64 ∧
    BufH (M.getMem (V.sl 0x270)) (16 * (M.getMem (V.sl 0x268)).toNat) bZ ∧
    BufH (r .x25) (16 * (M.getMem (V.sl 0x158)).toNat) bT

/-- **Label 1475**: `eq_z` freed, the ladder's registers loaded. -/
def C1475 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bs bT spent, ErrSt V (bs ++ bT) spent r M ∧ LadPre V bs r M ∧
    r .x8 = 0xa0002008#64 ∧ r .x9 = 0xa0002010#64 ∧ BufH (r .x25) (16 * (M.getMem (V.sl 0x158)).toNat) bT ∧
    r .x19 = M.getMem (V.sl 0x238) ∧ r .x20 = M.getMem (V.sl 0x178) ∧ r .x24 = M.getMem (V.sl 0x170)

/-- **`KeccakLayer`'s state at label 1444** from `C1444`: the Model's `none`, the buffers' words. -/
theorem c1444_facts {V : Ent} {L : GenF.Verifier.Keccak.VerifyLayer.Link} {need : Nat} (hO : Ok V L need)
    {r : Reg → Word} {M : MachineState} (hC : C1444 V r M) :
    ∃ bs bT bZ bN spent, (Model.verifyLayerRust V.shape V.step V.c).run V.t = none ∧
      ¬ vlFail V.shape V.step V.c V.t ∧ Base V (bs ++ bT ++ bZ ++ bN) spent r M ∧ LadPre V bs r M ∧
      M.getMem (V.sl 0x8) = 0xa0002008#64 ∧ M.getMem (V.sl 0x10) = 0xa0002010#64 ∧
      BufH (M.getMem (V.sl 0x150)) (16 * (M.getMem (V.sl 0x148)).toNat) bN ∧
      BufH (M.getMem (V.sl 0x270)) (16 * (M.getMem (V.sl 0x268)).toNat) bZ ∧
      BufH (r .x25) (16 * (M.getMem (V.sl 0x158)).toNat) bT ∧ r .x20 = V.res := by
  obtain ⟨product, t1, pcap, pptr, bP, s, t2, mptr, bM, eptr, bE, point, v1, t3, lp, v2, t4, tt, t5, cpt, bPt, bL,
    bT, bZ, bN, hMid, hbE, h210, hS1, hS2, -, hc2, hB, hBf, h20, h18, h238, h22, h23, -⟩ := hC
  obtain ⟨hPr, hPC, ⟨tg, hg, hs⟩, ⟨⟨-, -, hbM, -, -, h8, h10⟩, h38⟩, -⟩ := hMid
  obtain ⟨⟨pp, h170, -, hbPt⟩, ⟨cl, lptr, h178, h180, hbL⟩, -, ⟨ct, h158, hbT⟩, -, hZ, ⟨cn, nptr, h148, h150, -,
    hbN⟩⟩ := hBf
  obtain ⟨cz, zptr, h268, h270, -, -, hbZ⟩ := evec_ebuf hZ
  have hH := hB.2.2.2.2.2
  have hsub : ∀ {X : List Hole}, (∀ b ∈ X, b ∈ bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) →
      ∀ b ∈ X, b ∈ bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN := fun h => h
  have e0 : V.sl 0x268 + BitVec.ofNat 64 GenF.Layouts.Vec.cap = V.sl 0x268 := by
    simp only [GenF.Layouts.Vec.cap]; exact BitVec.add_zero _
  have e8 : V.sl 0x268 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr = V.sl 0x270 := by
    simp only [Ent.sl, GenF.Layouts.Vec.ptr, BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  rw [e0] at h268
  rw [e8] at h270
  refine ⟨bP ++ bM ++ bE ++ bPt ++ bL, bT, bZ, bN, _,
    vl_none_check2 hPr.1 hPC hg hs hS1 hS2.1 hS2.2 hc2, not_vlFail_check2 hPr.1 hPC hg hs hS1 hS2.1 hS2.2 hc2,
    hB, ⟨pcap, bP, bM, bE, bPt, bL, h18, ?_, ⟨mptr, h38, hbM⟩, ⟨eptr, h210, hbE⟩, h238, ?_, ?_, rfl⟩, h8, h10,
    ?_, ?_, ?_, h20⟩
  · rw [h22]; have := hPr.2.2.1; simpa only [GenF.Layouts.E.byteSize] using this
  · rw [h170, h23]; exact bufH_ofNat hO hH (fun b hb => by simp [hb]) (by simpa only [GenF.Layouts.E.byteSize]
      using hbPt.1)
  · rw [h180, h178]; exact bufH_ofNat hO hH (fun b hb => by simp [hb]) (by simpa only [GenF.Layouts.E.byteSize]
      using hbL.1)
  · rw [h150, h148]; exact bufH_ofNat hO hH (fun b hb => by simp [hb]) (by simpa only [GenF.Layouts.E.byteSize]
      using hbN.1)
  · rw [h270, h268]; exact bufH_ofNat hO hH (fun b hb => by simp [hb]) (by simpa only [GenF.Layouts.E.byteSize]
      using hbZ.1)
  · rw [h158]; exact bufH_ofNat hO hH (fun b hb => by simp [hb]) (by simpa only [GenF.Layouts.E.byteSize]
      using hbT.1)

/-- **Labels 1444 to 1449**: `Err(KeccakLayer)`'s two stores, the allocator's words. -/
theorem e1a_slot : ∀ V L need r M, Ok V L need → C1444 V r M → (∀ r' M', C1450 V r' M' → At V 2900 r' M') →
    At V 2888 r M := by
  intro V L need r M hO hC hk
  obtain ⟨bs, bT, bZ, bN, spent, hrun, hnf, hB, hLP, h8, h10, hbN, hbZ, hbT, h20⟩ := c1444_facts hO hC
  have hp := hO.hp
  have hL := hO.hL
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hst := hO.pre.1.2.1
  have hsl := hO.pre.2.stackLimit_ge
  have hal : V.sp.toNat % 16 = 0 := by omega
  obtain ⟨w0, w8, w16, a0, a8, a16⟩ := res3_win hO
  have hR := And.intro hB.1 h20
  unfold At
  rv_introT hR
  rv_symTH hp stop [2900] with [hL]
  res3_side
  obtain ⟨hB2, hres2, hsl2⟩ := errSlot2_facts hO hB (v := 23#64) (r' := fun _ => V.sp) rfl
  dsimp only [errSlot2] at hB2 hres2 hsl2
  generalize (M.setMem V.res 18446744073709551615#64).setMem (V.res + 8#64) 23#64 = M2 at hB2 hres2 hsl2 ⊢
  refine hk _ _ ⟨bs, bT, bZ, bN, spent, ⟨hrun, hnf, ⟨rfl, hB2.2⟩, hres2⟩, hLP.keep hsl2 rfl rfl rfl,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [Tactic.rf_get_x8]; exact (hsl2 8 (by decide)).trans h8
  · rw [Tactic.rf_get_x9]; exact (hsl2 16 (by decide)).trans h10
  · rw [hsl2 _ (by decide), hsl2 _ (by decide)]; exact hbN
  · rw [hsl2 _ (by decide), hsl2 _ (by decide)]; exact hbZ
  · rw [Tactic.rf_get_x25, hsl2 _ (by decide)]; exact hbT


set_option hygiene false in
/-- The common set-up of a free on `KeccakLayer`'s path: the callee, the windows, the frame. -/
macro "e1_setup" : tactic => `(tactic| (
  have hp := hO.hp
  have hL := hO.hL
  obtain ⟨nD, hD, hnD⟩ := hO.callees.2.2.2.1
  have hB := hE.2.2.1
  obtain ⟨⟨g, hat, hhi⟩, hnd, hbs, hlv⟩ := id hB.2.2.2.2.2
  have hW : WindowsH V.env V.top M := hO.pre.2.after hB.2.2.2.2.1
  have hfr := hO.frame
  have hspn := sp_toNat hO
  have hst := hO.pre.1.2.1
  have hsl := hO.pre.2.stackLimit_ge
  have hstkD : V.env.stackLimit.toNat + nD ≤ V.sp.toNat := by omega
  have hWs : WindowsH V.env V.sp M := hW.callee (by omega)
  have hal : V.sp.toNat % 16 = 0 := by omega))

set_option hygiene false in
/-- A free on an error path: the block's bounds, `dealloc_site`, the static data kept, `errSt_free`, the block off
the list. Leaves `hE2 : ErrSt V X ..` and `hsl2`, the frame's words kept. -/
macro "e1_free" pre:term:max blk:term : tactic => `(tactic| (
  have hmem : $blk ∈ $pre ++ [$blk] := List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨l', hd, -, -, hA4, hF4⟩ := dealloc_site (offs_of_image hO.hae) hat (b := $blk)
    (List.mem_append_left _ hmem)
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.hae]; rfl)
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; try rfl)
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
        rw [shl4_blk rfl (by (try simp only [Ent.sl] at hk'); omega)]; try rfl)
    hret1_14 hret1_16 (a := 2684362760#64) (by rw [hO.hae]; rfl) rfl
  simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hF4
  have hS2 : V.env.Static (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) := by
    have hlay := V.env.layout
    have hok := V.env.alloc_ok
    unfold AllocEnv.Ok at hok
    rw [hO.hae] at hlay hok; simp only [AllocEnv.image] at hlay hok
    refine V.env.static_setMem hret1_15 ?_
    show 2684362760 < _ ∨ _ ≤ 2684362760; omega
  obtain ⟨hE2, hsl2⟩ := errSt_free hO hE hmem hat hhi hd hA4 hF4 hS2
    (by rw [MachineState.code_setMem, hret1_17]) (r' := fun _ => V.sp) rfl
  rw [List.erase_append_right _ (fun h => (List.nodup_append.1 hnd).2.2 _ h _ (List.mem_singleton_self _) rfl),
    List.erase_cons_head, List.append_nil] at hE2))

set_option hygiene false in
/-- The free's precondition. -/
macro "e1_pre" : tactic => `(tactic| (
  refine Drop.VecVecForm.freePre_intro hat (by simp) ?_ ?_ ?_ ?_
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; try rfl
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
  · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    rw [shl4_blk rfl (by (try simp only [Ent.sl] at hk'); omega)]; try rfl))

/-- **Labels 1450 to 1460**: `eq_lane` freed where it has a block. -/
theorem e1a_lane : ∀ V L need r M, Ok V L need → C1450 V r M → (∀ r' M', C1461 V r' M' → At V 2922 r' M') →
    At V 2900 r M := by
  intro V L need r M hO hC hk
  obtain ⟨bs, bT, bZ, bN, spent, hE, hLP, h8, h9, hbN, hbZ, hbT⟩ := hC
  e1_setup
  have hFree := Drop.VecVecForm.free_contract hO.hae hD g ((bs ++ bT ++ bZ ++ bN) ++ V.live)
    ⟨(M.getMem (V.sl 0x150)).toNat, alignSize (16 * (M.getMem (V.sl 0x148)).toNat)⟩
  have hR := And.intro hB.1 (And.intro h8 h9)
  unfold At
  rv_introT hR
  rv_symTH hp stop [2922] with [hL, hnD] using [hFree]
  · rcases buf16 hbN with ⟨-, rfl⟩ | ⟨h0, -⟩
    · rw [List.append_nil] at hE
      exact hk _ _ ⟨bs, bT, bZ, spent, ⟨hE.1, hE.2.1, ⟨rfl, hE.2.2.1.2⟩, hE.2.2.2⟩,
        hLP.keep (fun _ _ => rfl) rfl rfl rfl, rfl, rfl, hbZ, hbT⟩
    · exact absurd hc h0
  · exact hB.2.2.2.1
  all_goals
    rcases buf16 hbN with ⟨h0, -⟩ | ⟨-, blk, rfl, hba, hbsz⟩
    · exact absurd h0 hc
    obtain ⟨ba, bsz⟩ := blk
    simp only at hba hbsz
    subst hba hbsz
    have hk' := hat.1.2.2.1.block _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
    have htp := hat.1.2.1
    rw [hO.hae] at htp; simp only [AllocEnv.image, Hole.stop] at hk' htp
  · e1_pre
  · e1_free (bs ++ bT ++ bZ) (⟨(M.getMem (V.sl 0x150)).toNat, alignSize (16 * (M.getMem (V.sl 0x148)).toNat)⟩ : Hole)
    refine hk _ _ ⟨bs, bT, bZ, spent, ⟨hE2.1, hE2.2.1, ⟨rfl, hE2.2.2.1.2⟩, hE2.2.2.2⟩,
      hLP.keep hsl2 rfl rfl rfl, rfl, rfl, ?_, ?_⟩
    · rw [hsl2 _ (by decide), hsl2 _ (by decide)]; exact hbZ
    · rw [hsl2 _ (by decide)]; exact hbT

/-- **Labels 1461 to 1474**: `eq_z` freed where it has a block; the ladder's registers. -/
theorem e1a_z : ∀ V L need r M, Ok V L need → C1461 V r M → (∀ r' M', C1475 V r' M' → At V 2950 r' M') →
    At V 2922 r M := by
  intro V L need r M hO hC hk
  obtain ⟨bs, bT, bZ, spent, hE, hLP, h8, h9, hbZ, hbT⟩ := hC
  e1_setup
  have hFree := Drop.VecVecForm.free_contract hO.hae hD g ((bs ++ bT ++ bZ) ++ V.live)
    ⟨(M.getMem (V.sl 0x270)).toNat, alignSize (16 * (M.getMem (V.sl 0x268)).toNat)⟩
  have hR := And.intro hB.1 (And.intro h8 h9)
  unfold At
  rv_introT hR
  rv_symTH hp stop [2950] with [hL, hnD] using [hFree]
  · rcases buf16 hbZ with ⟨-, rfl⟩ | ⟨h0, -⟩
    · rw [List.append_nil] at hE
      exact hk _ _ ⟨bs, bT, spent, ⟨hE.1, hE.2.1, ⟨rfl, hE.2.2.1.2⟩, hE.2.2.2⟩,
        hLP.keep (fun _ _ => rfl) rfl rfl rfl, rfl, rfl, hbT, rfl, rfl, rfl⟩
    · exact absurd hc h0
  · exact hB.2.2.2.1
  all_goals
    rcases buf16 hbZ with ⟨h0, -⟩ | ⟨-, blk, rfl, hba, hbsz⟩
    · exact absurd h0 hc
    obtain ⟨ba, bsz⟩ := blk
    simp only at hba hbsz
    subst hba hbsz
    have hk' := hat.1.2.2.1.block _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
    have htp := hat.1.2.1
    rw [hO.hae] at htp; simp only [AllocEnv.image, Hole.stop] at hk' htp
  · e1_pre
  · e1_free (bs ++ bT) (⟨(M.getMem (V.sl 0x270)).toNat, alignSize (16 * (M.getMem (V.sl 0x268)).toNat)⟩ : Hole)
    refine hk _ _ ⟨bs, bT, spent, ⟨hE2.1, hE2.2.1, ⟨rfl, hE2.2.2.1.2⟩, hE2.2.2.2⟩,
      hLP.keep hsl2 rfl rfl rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · rw [hsl2 _ (by decide)]; exact hbT
    · rw [Tactic.rf_get_x19]; exact (hsl2 _ (by decide)).symm
    · rw [Tactic.rf_get_x20]; exact (hsl2 _ (by decide)).symm
    · rw [Tactic.rf_get_x24]; exact (hsl2 _ (by decide)).symm

/-- **Labels 1475 to 1486**: `t` freed where it has a block; to the ladder at `local`. -/
theorem e1a_t : ∀ V L need r M, Ok V L need → C1475 V r M → (∀ r' M', C1519 V r' M' → At V 3038 r' M') →
    At V 2950 r M := by
  intro V L need r M hO hC hk
  obtain ⟨bs, bT, spent, hE, hLP, h8, h9, hbT, h19, h20, h24⟩ := hC
  obtain ⟨pcap, bP, bM, bE, bPt, bL, h18, hbP, hmu, heq, h238, hbPt, hbL, rfl⟩ := hLP
  e1_setup
  have hFree := Drop.VecVecForm.free_contract hO.hae hD g ((bP ++ bM ++ bE ++ bPt ++ bL ++ bT) ++ V.live)
    ⟨(r .x25).toNat, alignSize (16 * (M.getMem (V.sl 0x158)).toNat)⟩
  have hR := And.intro hB.1 (And.intro h8 h9)
  unfold At
  rv_introT hR
  rv_symTH hp stop [3038] with [hL, hnD] using [hFree]
  · rcases buf16 hbT with ⟨-, rfl⟩ | ⟨h0, -⟩
    · rw [List.append_nil] at hE
      refine hk _ _ ⟨_, spent, ⟨hE.1, hE.2.1, ⟨rfl, hE.2.2.1.2⟩, hE.2.2.2⟩, fun _ => ⟨rfl, rfl⟩, pcap, bP, h18,
        hbP, bM, bE, bPt, bL, hmu, heq, ?_, ?_, ?_, rfl⟩
      · rw [Tactic.rf_get_x19, h19]; exact h238
      · rw [Tactic.rf_get_x24, Tactic.rf_get_x23, h24]; exact hbPt
      · rw [Tactic.rf_get_x20, h20]; exact hbL
    · exact absurd hc h0
  · exact hB.2.2.2.1
  all_goals
    rcases buf16 hbT with ⟨h0, -⟩ | ⟨-, blk, rfl, hba, hbsz⟩
    · exact absurd h0 hc
    obtain ⟨ba, bsz⟩ := blk
    simp only at hba hbsz
    subst hba hbsz
    have hk' := hat.1.2.2.1.block _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))
    have htp := hat.1.2.1
    rw [hO.hae] at htp; simp only [AllocEnv.image, Hole.stop] at hk' htp
  · e1_pre
  · e1_free (bP ++ bM ++ bE ++ bPt ++ bL) (⟨(r .x25).toNat, alignSize (16 * (M.getMem (V.sl 0x158)).toNat)⟩ : Hole)
    obtain ⟨mptr, hm38, hbM⟩ := hmu
    obtain ⟨eptr, he210, hbE⟩ := heq
    refine hk _ _ ⟨_, spent, ⟨hE2.1, hE2.2.1, ⟨rfl, hE2.2.2.1.2⟩, hE2.2.2.2⟩, fun _ => ⟨rfl, rfl⟩, pcap, bP, h18,
      hbP, bM, bE, bPt, bL, ⟨mptr, (hsl2 0x38 (by decide)).trans hm38, hbM⟩,
      ⟨eptr, (hsl2 0x210 (by decide)).trans he210, hbE⟩, ?_, ?_, ?_, rfl⟩
    · rw [Tactic.rf_get_x19, h19]; exact h238
    · rw [Tactic.rf_get_x24, Tactic.rf_get_x23, h24]; exact hbPt
    · rw [Tactic.rf_get_x20, h20, hsl2 _ (by decide)]; exact hbL

/-- **V-E1, `KeccakLayer`** (labels 1444 to 1486). -/
theorem gE1a_proof : GE1a := fun V L need r M hO hC hk =>
  e1a_slot V L need r M hO hC fun _ _ h1 => e1a_lane V L need _ _ hO h1 fun _ _ h2 =>
    e1a_z V L need _ _ hO h2 fun _ _ h3 => e1a_t V L need _ _ hO h3 hk

end Rv64mc.ProofF.Keccak.VerifyLayer

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.gE1a_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.gE1a_proof

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.gE1b_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.gE1b_proof

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.gE1c_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.gE1c_proof

/-- info: 'Rv64mc.ProofF.Keccak.VerifyLayer.gE1d_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.VerifyLayer.gE1d_proof
