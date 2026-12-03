/-
  Rv64mcFaithful.ProofF.Keccak.Open.PSetup

  **The loops' set-up of `keccak::open`** (`LoopsGoal`, labels 123 to 201): no segment or no weight goes to the `Ok`
  exit with the zero row (`openRow` over no segment or no lane); otherwise the cursors (`Hd`), the masks (`Masks`)
  and the weights' pointer (`WAt`) are stored into the frame's region `FrS` (`[0x48, 0x78)` and `[0x88, 0x2d8)`),
  which `Keep`'s lemmas show keeps `Mid`, the row and the frame's other slots, and the first segment starts
  (`SegAt` of `0`, `segAt_of`).

  ## Main definitions

  * `FrS`

  ## Main results

  * `openRow_zero`, `openRow_nil`, `segAt_of`, `loops_proof`
-/

import Rv64mcFaithful.ProofF.Keccak.Open.Keep
import Rv64mcFaithful.ProofF.Keccak.Open.ModelA
import Rv64mcFaithful.ProofF.BytecodeNew.Front.Pro
import Rv64mcFaithful.ProofF.Shared.Lemmas.Exec
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Keccak.Open

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending
open Rv64mc.GenF.Verifier.Keccak.Open (Link tmpl)
open Rv64mc.ProofF.Keccak.VerifyLayer (TrKeepT)

/-- **The set-up's stores**: the frame's `[0x48, 0x78)` and `[0x88, 0x2d8)`. -/
def FrS (X : Ctx) (a : Word) : Prop :=
  (X.sp.toNat + 0x48 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x78) ∨
    (X.sp.toNat + 0x88 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x2d8)

/-- No segment: the row is zero. -/
theorem openRow_zero (S T W : List E) (first : Nat) : Model.openRow S T W first 0 = List.replicate 64 0 := rfl

/-- No weight: no lane, the row is zero. -/
theorem openRow_nil (S T : List E) (first count : Nat) : Model.openRow S T [] first count = List.replicate 64 0 := by
  unfold Model.openRow
  induction count with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih]; rfl

/-- **The first segment's state** from the set-up's stores: everything `Loop` asks of the frame, from the words the
set-up wrote (`w…`, read in `M'`) and the rest kept (`hk`). -/
theorem segAt_of {X : Ctx} {slot : List E} {v' : E} {t' : Model.TState} {r r' : Reg → Word} {M M' : MachineState}
    (G : Geo X) (hTK : TrKeepT) (hLp : LoopsAt X slot v' t' r M) (hk : FrameW (FrS X) M M') (hc : M'.code = M.code)
    (hcnt : M.getMem (X.sp + 128#64) ≠ 0#64) (hwl : M.getMem (X.regs .x14 + 64#64) ≠ 0#64)
    (w70 : M'.getMem (X.sp + 112#64) = M.getMem (X.regs .x14 + 56#64))
    (w58 : M'.getMem (X.sp + 88#64) = M.getMem (X.sp + 736#64))
    (w68 : M'.getMem (X.sp + 104#64) = M.getMem (X.sp + 744#64))
    (w98 : M'.getMem (X.sp + 152#64) = M.getMem (X.sp + 1784#64))
    (wa0 : M'.getMem (X.sp + 160#64) = M.getMem (X.sp + 1792#64))
    (w60 : M'.getMem (X.sp + 96#64) = BitVec.ofNat 64 (min 64 X.W.length))
    (w48 : M'.getMem (X.sp + 72#64) = M.getMem (X.regs .x14 + 56#64) + BitVec.ofNat 64 (16 * min 64 X.W.length))
    (w50 : M'.getMem (X.sp + 80#64) = BitVec.ofNat 64 (X.W.length - min 64 X.W.length))
    (m1 : M'.getMem (X.sp + 664#64) = 0xff00#64) (m2 : M'.getMem (X.sp + 672#64) = 0x0f0f0f0f0f0f0f0f#64)
    (m3 : M'.getMem (X.sp + 680#64) = 0xff000000#64) (m4 : M'.getMem (X.sp + 688#64) = 0x3333333333333333#64)
    (m5 : M'.getMem (X.sp + 696#64) = 0x5555555555555555#64) (m6 : M'.getMem (X.sp + 704#64) = 0x8888888888888888#64)
    (m7 : M'.getMem (X.sp + 712#64) = 0x4444444444444444#64) (m8 : M'.getMem (X.sp + 720#64) = 0x1111111111111111#64)
    (m9 : M'.getMem (X.sp + 384#64) = 0x2222222222222222#64)
    (h2 : r' .x2 = X.sp) (r7 : r' .x7 = 0x8888888888888888#64) (r23 : r' .x23 = 0x4444444444444444#64)
    (r24 : r' .x24 = 0x2222222222222222#64) (r25 : r' .x25 = 0x1111111111111111#64) (r12 : r' .x12 = 0#64)
    (r5 : r' .x5 = 0x3333333333333333#64) (r6 : r' .x6 = 0x5555555555555555#64)
    (r17 : r' .x17 = 0x0f0f0f0f0f0f0f0f#64) :
    SegAt X slot v' t' 0 r' M' := by
  have hx2 := G.x2
  have hCl := G.pre.2.2.2.2.2.2.2.2.1
  rw [hx2] at hCl
  have hbl : ∀ b ∈ X.bsc, b ∈ X.live := G.pre.2.2.2.2.2.2.2.1
  obtain ⟨⟨-, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, hFW, hS, hC, hWins⟩, ⟨a1, a2⟩,
    -, hcl, ⟨bS, bSeg, bT, hmid⟩, hrow⟩ := hLp
  have hR : ∀ a, FrS X a → X.sp.toNat + 0x30 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x2d8 := fun a h => by
    unfold FrS at h; omega
  have hl := X.env.layout
  have hst := X.env.stat_le_stack
  have sl : ∀ o, (o + 8 ≤ 0x48 ∨ (0x78 ≤ o ∧ o + 8 ≤ 0x88) ∨ 0x2d8 ≤ o) → o < 0x770 →
      M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o h1 h2 => hk _ fun h => by
    unfold FrS at h; rw [G.at h2] at h; omega
  have lo : ∀ w : Word, w.toNat < X.env.stackLimit.toNat → M'.getMem w = M.getMem w :=
    fun w h => hk w fun hf => by have := hR w hf; have := G.lo; have := G.sp; omega
  have hH := hmid.2.2.2.2.2.2.2.2.1
  have hs : ∀ b ∈ X.live, b ∈ bT ++ bSeg ++ bS ++ X.live := fun b hb => List.mem_append_right _ hb
  -- the claim's weights, as the set-up read them
  obtain ⟨bm, bp, bw, -, -, -, hwv, hbsc⟩ := hcl
  have hbw : ∀ b ∈ bw, b ∈ bT ++ bSeg ++ bS ++ X.live := fun b hb => hs b (hbl b (by rw [hbsc]; simp [hb]))
  have hlw : M.getMem (X.regs .x14 + 64#64) = BitVec.ofNat 64 X.W.length := by
    obtain ⟨_, _, _, _, -, -, hl', -⟩ := hwv
    rw [show X.regs .x14 + 64#64 = X.regs .x14 + BitVec.ofNat 64 GenF.Layouts.KeccakClaim.weights +
      BitVec.ofNat 64 Layouts.Vec.len by rw [BitVec.add_assoc]; rfl, hl']
    simp [Ctx.W]
  have hWn : X.W ≠ [] := fun h => hwl (by rw [hlw, h]; rfl)
  have hel := evec_elems hH hbw hwv (by simpa [Ctx.W] using hWn)
  simp only [List.length_map] at hel
  obtain ⟨hlen, hb1, hb2, hb3, hels⟩ := hel
  have ep : X.regs .x14 + BitVec.ofNat 64 GenF.Layouts.KeccakClaim.weights + BitVec.ofNat 64 Layouts.Vec.ptr =
      X.regs .x14 + 56#64 := by rw [BitVec.add_assoc]; rfl
  rw [ep] at hb1 hb2 hb3 hels
  have hc56 : M'.getMem (X.regs .x14 + 56#64) = M.getMem (X.regs .x14 + 56#64) := by
    apply hk
    have hnw : (X.regs .x14).toNat + 88 < 2 ^ 64 := by
      rcases hCl.2 with ⟨-, h⟩ | ⟨b, hb, -, -, h⟩
      · simp only [GenF.Layouts.KeccakClaim.byteSize] at h; omega
      · obtain ⟨h0, hat, -⟩ := hH
        have hk' := hat.1.2.2.1.block b (hs b hb)
        have := hat.1.2.1
        simp only [Hole.stop, GenF.Layouts.KeccakClaim.byteSize] at h hk'; omega
    have e : (X.regs .x14 + 56#64).toNat = (X.regs .x14).toNat + 56 := Rv64mc.toNat_add_ofNat (by omega)
    intro hf
    have hr := hR _ hf; have := G.lo; have := G.sp
    rw [e] at hr
    rcases hdr_out G hCl with h | h <;> simp only [GenF.Layouts.KeccakClaim.byteSize] at h <;> omega
  refine ⟨⟨⟨h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, w60, ?_, w50⟩, ?_, ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, r7, r23, r24, r25⟩,
    ⟨bS, bSeg, bT, Mid.keep G hTK (fun a ha => .inl (hR a ha)) hmid hk⟩, hWn⟩, ?_, r12, r5, r6, r17, ?_⟩
  · exact (sl 0x768 (by norm_num) (by norm_num)).trans f1
  · exact (sl 0x760 (by norm_num) (by norm_num)).trans f2
  · exact (sl 0x758 (by norm_num) (by norm_num)).trans f3
  · exact (sl 0x750 (by norm_num) (by norm_num)).trans f4
  · exact (sl 0x748 (by norm_num) (by norm_num)).trans f5
  · exact (sl 0x740 (by norm_num) (by norm_num)).trans f6
  · exact (sl 0x738 (by norm_num) (by norm_num)).trans f7
  · exact (sl 0x730 (by norm_num) (by norm_num)).trans f8
  · exact (sl 0x728 (by norm_num) (by norm_num)).trans f9
  · exact (sl 0x720 (by norm_num) (by norm_num)).trans f10
  · exact (sl 0x718 (by norm_num) (by norm_num)).trans f11
  · exact (sl 0x710 (by norm_num) (by norm_num)).trans f12
  · exact (sl 0x708 (by norm_num) (by norm_num)).trans f13
  · exact (sl 0x30 (by norm_num) (by norm_num)).trans f14
  · exact (sl 0x78 (by norm_num) (by norm_num)).trans f15
  · exact (sl 0x80 (by norm_num) (by norm_num)).trans f16
  · intro a ha
    by_cases hF : FrS X a
    · have := hR a hF
      have := G.lo
      have := G.sp
      refine absurd (Or.inl ⟨?_, ?_⟩) ha
      · omega
      · show a.toNat < (X.regs .x2).toNat
        rw [hx2]; omega
    · rw [hk a hF]; exact hFW a ha
  · exact X.env.static_frame M M' (fun a h1 h2 => lo a (by omega)) hS
  · exact ⟨hc.trans hC, hWins⟩
  · exact (sl 0x38 (by norm_num) (by norm_num)).trans a1
  · exact (sl 0x40 (by norm_num) (by norm_num)).trans a2
  · exact w58.trans (sl 0x2e0 (by norm_num) (by norm_num)).symm
  · exact w68.trans (sl 0x2e8 (by norm_num) (by norm_num)).symm
  · exact w98.trans (sl 0x6f8 (by norm_num) (by norm_num)).symm
  · exact wa0.trans (sl 0x700 (by norm_num) (by norm_num)).symm
  · exact w70.trans hc56.symm
  · rw [show M'.getMem (X.at_ 0x70) = M.getMem (X.regs .x14 + 56#64) from w70]; exact w48
  · show EListAtH M' (M'.getMem (X.at_ 0x70)) _ ∧ _
    rw [show M'.getMem (X.at_ 0x70) = M.getMem (X.regs .x14 + 56#64) from w70]
    have hb2' : (M.getMem (X.regs .x14 + 56#64)).toNat + 16 * X.W.length ≤ X.env.alloc.top := hb2
    have htop : X.env.alloc.top < 2 ^ 64 := by have := X.env.staticLo.isLt; omega
    refine ⟨⟨by simp only [List.length_map, GenF.Layouts.E.byteSize]; omega, fun k hk' => ?_⟩,
      hb1, hb2', hb3⟩
    have hk2 : k < X.W.length := by simpa using hk'
    have e : (M.getMem (X.regs .x14 + 56#64) + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k)).toNat =
        (M.getMem (X.regs .x14 + 56#64)).toNat + 16 * k :=
      Rv64mc.toNat_add_ofNat (by simp only [GenF.Layouts.E.byteSize]; omega)
    have hel := hels k (by simpa [Ctx.W] using hk2)
    refine EAtH.keep (fun w hw1 hw2 => lo w ?_) (by simpa [Ctx.W] using hel)
      (by rw [e]; omega)
    rw [e] at hw2; omega
  · have e80 : M.getMem (X.sp + 128#64) = X.regs .x16 := f16
    rw [e80] at hcnt
    show 0 < (X.regs .x16).toNat
    exact Nat.pos_of_ne_zero fun h => hcnt (BitVec.eq_of_toNat_eq (by simpa using h))
  · exact elistAtH_frame G (o := 0x2f0) (xs := (List.replicate 64 (0 : E)).map Model.limbs) (by simp)
      (fun a ha => by have := hR a ha; simp; omega) hrow hk

/-- A store of the set-up lands in `FrS`. -/
theorem frs_at {X : Ctx} (G : Geo X) {k : Nat}
    (h : 0x48 ≤ k ∧ k + 8 ≤ 0x78 ∨ 0x88 ≤ k ∧ k + 8 ≤ 0x2d8) : FrS X (X.sp + BitVec.ofNat 64 k) := by
  have e := G.at (o := k) (by omega)
  unfold Ctx.at_ at e
  unfold FrS; rw [e]; omega

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {nS nE nC need : Nat}

-- one executor run over the set-up's four paths (two to the first segment, two to the exit)
set_option maxHeartbeats 300000 in
set_option rv_sym.heap true in
/-- **`LoopsGoal`.** -/
theorem loops_proof (hTK : TrKeepT) : LoopsGoal env p i L nS nE nC need := by
  intro X Q ret rest slot v' t' r M he F hE hLp kSeg kOk
  have hLp' := hLp
  obtain ⟨hFr, hAl, h22, hcl, hMid, hrow⟩ := hLp
  have hp := F.hp
  have hL := F.hL
  have hroom := F.roomD
  have hwf := F.win.winFacts
  unfold WinFacts at hwf
  have hal := F.al
  have G : Geo X := Geo.of he F hE
  have hx2 := G.x2
  have hP := G.pre
  have hHP := G.heap
  have hspN := G.sp
  have hW0 : WindowsH X.env X.top X.m := he ▸ F.win
  have hcode : M.code = X.m.code := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hFr; exact h
  have hWM : WindowsH X.env X.top M := hW0.after hcode
  have hdat := F.hdat 0 (by decide)
  rw [← hL.d_c8_d07a1b83] at hdat
  simp only [Nat.mul_zero, BitVec.add_zero] at hdat
  have hdat' : (L.d_c8_d07a1b83.hi + L.d_c8_d07a1b83.lo, 0x8888888888888888#64) ∈ env.data := hdat
  have hdw : inWindow (L.d_c8_d07a1b83.hi + L.d_c8_d07a1b83.lo) 8 = true := (F.win.data_ok _ hdat').1
  have hda : (L.d_c8_d07a1b83.hi + L.d_c8_d07a1b83.lo).toNat % 8 = 0 := (F.win.data_ok _ hdat').2
  have hCl : Drop.Claim.HdrAtN X.live [] X.top (X.regs .x14).toNat GenF.Layouts.KeccakClaim.byteSize :=
    hx2 ▸ hP.2.2.2.2.2.2.2.2.1
  -- the claim in a window
  have hclw : (0x10000000 ≤ (X.regs .x14).toNat ∧ (X.regs .x14).toNat + 88 ≤ 0x78000000) ∨
      (0xa0000000 ≤ (X.regs .x14).toNat ∧ (X.regs .x14).toNat + 88 ≤ 0xc0000000) := by
    obtain ⟨h, hat, -⟩ := hHP
    have := X.env.layout
    have hwX := hW0.winFacts
    unfold WinFacts at hwX
    rcases hCl.2 with ⟨h1, h2⟩ | ⟨b, hb, -, h1, h2⟩
    · right; have := G.lo; have := hW0.stackLimit_ge; simp only [GenF.Layouts.KeccakClaim.byteSize] at h2; omega
    · left
      have hk := hat.1.2.2.1.block b hb
      have e1 := hat.1.1
      have e2 := hat.1.2.1
      have := X.env.alloc_ok
      unfold AllocEnv.Ok at this
      simp only [Hole.stop, GenF.Layouts.KeccakClaim.byteSize] at hk h2
      have := hW0.alloc_ge
      omega
  have hcl8 : (X.regs .x14).toNat % 8 = 0 := hCl.1
  have hlw := claim_len_word hcl
  have hSt : env.Static M := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hFr; exact he ▸ h
  have e80 : M.getMem (X.sp + 128#64) = X.regs .x16 := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWl : X.W.length < 2 ^ 64 := by
    have := hE.wlen; omega
  have hlw' : M.getMem (X.regs .x14 + 64#64) = BitVec.ofNat 64 X.W.length := hlw
  have hR := And.intro hFr.1 h22
  replace G : True → Geo X := fun _ => G
  clear hE hP hHP
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [402, 3622] with [hL]
  · exact hdw
  · -- the first segment, a chunk shorter than 64
    have hW64 : X.W.length < 64 := by
      rw [hlw', BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hWl] at hc; simpa using hc
    have hm : min 64 X.W.length = X.W.length := by omega
    refine kSeg _ _ (segAt_of (G trivial) hTK hLp' ?_ ?_ hc_1 hc_2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ rfl ?_ rfl rfl rfl rfl rfl rfl rfl)
    · exact (show FrameW (FrS X) M _ by rv_frameTH)
    · simp only [MachineState.code_setMem]
    all_goals try simp (disch := decide) only [Rv64mc.ProofF.BytecodeNew.Front.getMem_setMem_off,
      MachineState.getMem_setMem_eq]
    · rw [hlw', hm]
    · rw [hlw', hm, shl4_eq (by omega)]
    · rw [BitVec.sub_self, hm, Nat.sub_self]
    all_goals exact getMem_data hdat' (by rv_staticTH)
  · exact hdw
  · -- the first segment, a whole chunk
    have hW64 : 64 ≤ X.W.length := by
      rw [hlw', BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hWl] at hc; simpa using hc
    have hm : min 64 X.W.length = 64 := by omega
    refine kSeg _ _ (segAt_of (G trivial) hTK hLp' ?_ ?_ hc_1 hc_2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ rfl ?_ rfl rfl rfl rfl rfl rfl rfl)
    · exact (show FrameW (FrS X) M _ by rv_frameTH)
    · simp only [MachineState.code_setMem]
    all_goals try simp (disch := decide) only [Rv64mc.ProofF.BytecodeNew.Front.getMem_setMem_off,
      MachineState.getMem_setMem_eq]
    · rw [hm]
    · rw [hm]
    · rw [hlw', hm, add_neg64 hW64 hWl]
    all_goals exact getMem_data hdat' (by rv_staticTH)
  · -- no weight: the zero row
    have hW0' : X.W = [] := by
      rw [hlw'] at hc
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hWl] at this
      exact List.eq_nil_of_length_eq_zero this
    refine kOk _ _ ⟨⟨rfl, hFr.2⟩, hAl, hMid, ?_⟩
    rw [hW0', openRow_nil]; exact hrow
  · -- no segment: the zero row
    have hc0 : X.count = 0 := by
      rw [e80] at hc; show (X.regs .x16).toNat = 0; rw [hc]; rfl
    refine kOk _ _ ⟨⟨rfl, hFr.2⟩, hAl, hMid, ?_⟩
    rw [hc0, openRow_zero]; exact hrow

end Rv64mc.ProofF.Keccak.Open

/-- info: 'Rv64mc.ProofF.Keccak.Open.loops_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.Open.loops_proof
