/-
  Rv64mcFaithful.ProofF.Keccak.Open.PLane1

  **`LaneGoal`: a lane's scale** (labels 398 to 1187, 790 straight-line instructions): the slot weight
  `T[25 (first + seg) + lane]` loaded, the scale `S[seg] * T[…]` computed with `clmul` inlined (three carry-less
  products, each as `clmul_low` of the operands and of their bit reversals, against the segment weight's 24 pieces in
  the frame), reduced, and its own 24 pieces stored for the inner loop; the lane cursor in the frame.

  The scale runs in six stages, cut where few registers are live (labels 540, 683, 808, 932 and 1061): `lane_proof`
  to 540, then `lane_s2` (`PLane2.lean`) to `lane_s6` (`PLane6.lean`), each from the executor's state at its cut:
  the frame changed only in the lane's slots (`LaneR`), the live slots and registers named by their Model values
  (class sums `clZ0` .. `clZ3`, `clmul_low`s, reversals), the scale's limbs by `ModelLane.lean`.

  ## Main results

  * `lane_proof`
-/

import Rv64mcFaithful.ProofF.Keccak.Open.PLane2

namespace Rv64mc.ProofF.Keccak.Open

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending Rv64mc.Spec.Field
open Rv64mc.ProofF.Keccak.VerifyLayer (TrKeepT)
open Rv64mc.GenF.Verifier.Keccak.Open (Link tmpl)

/-! ## Labels 398 to 540: the slot weight, the low limb's products -/

-- three executor runs (142 instructions), about 1.5 times the measured use
set_option maxHeartbeats 500000 in
set_option maxRecDepth 20000 in
set_option rv_sym.heap true in
theorem lane_proof (hTK : TrKeepT) (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link)
    (nS nE nC need : Nat) : LaneGoal env p i L nS nE nC need := by
  intro X Q ret rest slot v' t' seg lane r M he F hE hI hk
  have G : Geo X := Geo.of he F hE
  have hW := hE.wlen
  have h25c := hE.slots
  subst he
  have hI0 := hI
  obtain ⟨⟨⟨h2, hfr⟩, hal, hhd, hWa, hmk, hmid, hWne⟩, hseg, hlane, h88, h90, hpS, r13, r12, r6, r14, r15, r11,
    hrow⟩ := hI
  obtain ⟨m298, m2a0, m2a8, m2b0, m2b8, m2c0, m2c8, m2d0, m180, h7, h23, h24, h25⟩ := hmk
  obtain ⟨-, -, d3, -, -, -, -, -⟩ := hhd
  obtain ⟨bS, bSeg, bT, hrun, -, -, -, -, hvT, -, -, hH, -⟩ := hmid
  have hp := F.hp
  have hL := F.hL
  have hwin := F.win
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hroom := F.roomD
  have hal16 := F.al
  have htop : 0x770 ≤ X.top.toNat := by omega
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hFW, hSt, hcode, -⟩ := hfr
  have hWin : WindowsH X.env X.top M := hwin.after hcode
  -- the slot weight `T[idx]`
  have hsb := slotBits_le (shapeOf X.regs)
  have hTl : (Model.eqKernelRust slot).length = 2 ^ X.sb := by
    have := sumcheck_length hrun; simp at this
    rw [eqKernelRust_length (by unfold Ctx.sb at *; omega), this]
  have hnl : X.nl ≤ 25 := nl_le (by omega)
  have hidx : 25 * (X.first + seg) + lane < (Model.eqKernelRust slot).length := by
    rw [hTl]; unfold Ctx.first Ctx.count Ctx.sb at *; omega
  have hTne : (Model.eqKernelRust slot).map Model.limbs ≠ [] := by
    intro h; rw [List.map_eq_nil_iff] at h; rw [h] at hidx; simp at hidx
  obtain ⟨-, bT1, bT2, bT3, elT⟩ := evec_elems hH (fun b hb => by simp [hb]) hvT hTne
  rw [at_add] at bT1 bT2 bT3 elT
  simp only [Layouts.Vec.ptr, Nat.reduceAdd, List.length_map] at bT1 bT2 bT3 elT
  have hTl10 : (Model.eqKernelRust slot).length ≤ 2 ^ 10 := by
    rw [hTl]; exact Nat.pow_le_pow_right (by norm_num) hsb
  have hel := elT (25 * (X.first + seg) + lane) (by simpa using hidx)
  simp only [List.getElem_map] at hel
  obtain ⟨hel0, hel1⟩ := hel
  rw [show (BitVec.ofNat 64 GenF.Layouts.E.c0 : Word) = 0#64 from rfl, BitVec.add_zero] at hel0
  rw [show (BitVec.ofNat 64 GenF.Layouts.E.c1 : Word) = 8#64 from rfl] at hel1
  obtain ⟨tb, htb⟩ : ∃ tb, tb = (Model.eqKernelRust slot).getD (25 * (X.first + seg) + lane) 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Model.limbs tb := ⟨_, rfl⟩
  obtain ⟨sa, hsa⟩ : ∃ sa, sa = X.S.getD seg 0 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = Model.limbs sa := ⟨_, rfl⟩
  have hPT : M.getMem (X.sp + 152#64) = M.getMem (X.at_ 0x6f8) := d3
  have hsh : BitVec.ofNat 64 (25 * (X.first + seg) + lane) <<< 4 =
      BitVec.ofNat 64 (16 * (25 * (X.first + seg) + lane)) := shl4_eq (by omega)
  have hea : (M.getMem (X.at_ 0x6f8) + BitVec.ofNat 64 (16 * (25 * (X.first + seg) + lane))).toNat =
      (M.getMem (X.at_ 0x6f8)).toNat + 16 * (25 * (X.first + seg) + lane) := Rv64mc.toNat_add_ofNat (by omega)
  have hea8 : (M.getMem (X.at_ 0x6f8) + BitVec.ofNat 64 (16 * (25 * (X.first + seg) + lane)) + 8#64).toNat =
      (M.getMem (X.at_ 0x6f8)).toNat + 16 * (25 * (X.first + seg) + lane) + 8 := by
    rw [Rv64mc.toNat_add_ofNat (by rw [hea]; omega), hea]
  have hlo : M.getMem (M.getMem (X.sp + 152#64) + BitVec.ofNat 64 (25 * (X.first + seg) + lane) <<< 4) = b.1 := by
    rw [hPT, hsh, hb, htb, List.getD_eq_getElem _ _ hidx]; exact hel0
  have hhi : M.getMem (M.getMem (X.sp + 152#64) + BitVec.ofNat 64 (25 * (X.first + seg) + lane) <<< 4 + 8#64) =
      b.2 := by
    rw [hPT, hsh, hb, htb, List.getD_eq_getElem _ _ hidx]; exact hel1
  have hlw : (M.getMem (X.at_ 0x6f8)).toNat + 16 * (25 * (X.first + seg) + lane) + 8 < X.top.toNat - 0x770 := by
    omega
  have n1 := fr_ne (X := X) (o := 624) (a := M.getMem (X.sp + 152#64) + BitVec.ofNat 64 (25 * (X.first + seg) + lane)
    <<< 4) htop (by norm_num) (by rw [hPT, hsh, hea]; omega)
  have n2 := fr_ne (X := X) (o := 640) (a := M.getMem (X.sp + 152#64) + BitVec.ofNat 64 (25 * (X.first + seg) + lane)
    <<< 4) htop (by norm_num) (by rw [hPT, hsh, hea]; omega)
  have n3 := fr_ne (X := X) (o := 368) (a := M.getMem (X.sp + 152#64) + BitVec.ofNat 64 (25 * (X.first + seg) + lane)
    <<< 4) htop (by norm_num) (by rw [hPT, hsh, hea]; omega)
  have n4 := fr_ne (X := X) (o := 376) (a := M.getMem (X.sp + 152#64) + BitVec.ofNat 64 (25 * (X.first + seg) + lane)
    <<< 4) htop (by norm_num) (by rw [hPT, hsh, hea]; omega)
  have n5 := fr_ne (X := X) (o := 624) (a := M.getMem (X.sp + 152#64) + BitVec.ofNat 64 (25 * (X.first + seg) + lane)
    <<< 4 + 8#64) htop (by norm_num) (by rw [hPT, hsh, hea8]; omega)
  have n6 := fr_ne (X := X) (o := 640) (a := M.getMem (X.sp + 152#64) + BitVec.ofNat 64 (25 * (X.first + seg) + lane)
    <<< 4 + 8#64) htop (by norm_num) (by rw [hPT, hsh, hea8]; omega)
  have n7 := fr_ne (X := X) (o := 368) (a := M.getMem (X.sp + 152#64) + BitVec.ofNat 64 (25 * (X.first + seg) + lane)
    <<< 4 + 8#64) htop (by norm_num) (by rw [hPT, hsh, hea8]; omega)
  have n8 := fr_ne (X := X) (o := 376) (a := M.getMem (X.sp + 152#64) + BitVec.ofNat 64 (25 * (X.first + seg) + lane)
    <<< 4 + 8#64) htop (by norm_num) (by rw [hPT, hsh, hea8]; omega)
  -- the masks and the segment weight's pieces
  have mm664 : M.getMem (X.sp + 664#64) = 0xff00#64 := m298
  have mm672 : M.getMem (X.sp + 672#64) = 0x0f0f0f0f0f0f0f0f#64 := m2a0
  have mm680 : M.getMem (X.sp + 680#64) = 0xff000000#64 := m2a8
  have mm688 : M.getMem (X.sp + 688#64) = 0x3333333333333333#64 := m2b0
  have mm696 : M.getMem (X.sp + 696#64) = 0x5555555555555555#64 := m2b8
  have mm704 : M.getMem (X.sp + 704#64) = 0x8888888888888888#64 := m2c0
  have mm712 : M.getMem (X.sp + 712#64) = 0x4444444444444444#64 := m2c8
  have mm720 : M.getMem (X.sp + 720#64) = 0x1111111111111111#64 := m2d0
  have mm384 : M.getMem (X.sp + 384#64) = 0x2222222222222222#64 := m180
  rw [← hsa] at hpS
  have q0 : M.getMem (X.sp + 352#64) = (pieces sa).getD 0 0#64 := hpS 0 (by decide)
  have q1 : M.getMem (X.sp + 344#64) = (pieces sa).getD 1 0#64 := hpS 1 (by decide)
  have q2 : M.getMem (X.sp + 336#64) = (pieces sa).getD 2 0#64 := hpS 2 (by decide)
  have q3 : M.getMem (X.sp + 328#64) = (pieces sa).getD 3 0#64 := hpS 3 (by decide)
  have q4 : M.getMem (X.sp + 320#64) = (pieces sa).getD 4 0#64 := hpS 4 (by decide)
  have q5 : M.getMem (X.sp + 312#64) = (pieces sa).getD 5 0#64 := hpS 5 (by decide)
  have q6 : M.getMem (X.sp + 304#64) = (pieces sa).getD 6 0#64 := hpS 6 (by decide)
  have q7 : M.getMem (X.sp + 296#64) = (pieces sa).getD 7 0#64 := hpS 7 (by decide)
  simp only [pieces, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil,
    List.getD_cons_succ, List.getD_cons_zero] at q0 q1 q2 q3 q4 q5 q6 q7
  rw [← ha] at q0 q1 q2 q3 q4 q5 q6 q7
  have hF : FrameW (LaneR X) M M := FrameW.refl _ M
  have hR := And.intro h2 (And.intro h7 (And.intro h23 (And.intro h24 (And.intro h25 r13))))
  replace G : True → Geo X := fun _ => G
  have hE' : True → Entry X need ret := fun _ => hE
  clear hE hvT hH elT hel0 hel1
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [814] with [hL]
  all_goals try fr_side htop hwin hcode
  · rw [hPT, hsh]; exact hWin.heap (by rw [hea]; omega) (by rw [hea]; omega)
  · rw [hPT, hsh, hea]; omega
  · rw [hPT, hsh]; exact hWin.heap (by rw [hea8]; omega) (by rw [hea8]; omega)
  · rw [hPT, hsh, hea8]; omega
  refine total_upd .x26 (v := b.1) ?_ ?_
  · rv_mem; exact hlo
  refine total_upd .x10 (v := b.2) ?_ ?_
  · rv_mem; exact hhi
  rv_symTH hp stop [982] with [hL]
  all_goals try fr_side htop hwin hcode
  refine total_upd .x12 (v := b.1.reverse) ?_ ?_
  · rv_mem
    lane_mm
    rw [← reverse_net]
    simp only [swapBits, bswap]
  rv_symTH hp stop [1080] with [hL]
  all_goals try fr_side htop hwin hcode
  refine lane_s2 hTK rfl F (hE' trivial) hI0 hk hsa htb ha hb ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hF0 := hF
    rv_frameTH
    all_goals exact laneR_at (G trivial) (by norm_num) (by norm_num) (by norm_num)
  · simp only [MachineState.code_setMem]
  all_goals rv_mem
  iterate 5 rfl
  · simp only [q0, q1, q2, q3, clZ3]; ac_rfl
  · simp only [q0, q1, q2, q3, clZ0]; ac_rfl
  · rfl
  · simp only [q0, q1, q2, q3, clZ1]; ac_rfl
  iterate 3 rfl
  · simp only [mm384, q4, q5, q6, q7, clZ2, clZ3]; ac_rfl
  · simp only [mm384, q4, q5, q6, q7, clZ0, clZ1]; ac_rfl
  · simp only [q0, q1, q2, q3, clZ2]; ac_rfl
  iterate 3 rfl
  · exact mm672
  · exact mm384

end Rv64mc.ProofF.Keccak.Open

/-- info: 'Rv64mc.ProofF.Keccak.Open.lane_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.Open.lane_proof
