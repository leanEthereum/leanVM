/-
  Rv64mcFaithful.ProofF.Keccak.Open.PSeg

  **`keccak::open`'s segment body** (`SegGoal`, labels 201 to 398, the map's O-C checks, O-D1, O-D2): the two bounds
  checks (closed by `OpenPre`'s bounds), the segment weight `S[seg]` read and its 24 pieces stored at `0xa8 .. 0x160`
  (each limb's and their sum's four class masks, then their bit reversals'), `seg + 1` and the slot base, the first
  lane's cursors. Two executor runs: to label 271 (the checks, the low limb's pieces, `segA`), then to the lane
  (`segB`).

  ## Main results

  * `SegR`, `segR_at`, `piecesAt_of`, `laneAt_of`, `seg_proof`
-/

import Rv64mcFaithful.ProofF.Keccak.Open.Keep
import Rv64mcFaithful.ProofF.Keccak.Open.ModelA
import Rv64mcFaithful.ProofF.Keccak.Open.ModelC
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldModel
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Keccak.Open

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending
open Rv64mc.GenF.Verifier.Keccak.Open (Link tmpl)
open Rv64mc.ProofF.Keccak.VerifyLayer (TrKeepT)

/-- **The segment body's stores**: `[sp + 0x88, sp + 0x168)` without the slots `0x98`, `0xa0`. -/
def SegR (X : Ctx) (a : Word) : Prop :=
  X.sp.toNat + 0x88 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x168 ∧ a ≠ X.at_ 0x98 ∧ a ≠ X.at_ 0xa0

theorem segR_frr {X : Ctx} (G : Geo X) {a : Word} (h : SegR X a) : FrR X a := by
  have e3 : a ≠ X.at_ 0x180 := fun e => by
    have := G.at (o := 0x180) (by norm_num)
    obtain ⟨-, h2, -⟩ := h
    rw [e] at h2; omega
  exact .inl ⟨h.1, by have := h.2.1; omega, h.2.2.1, h.2.2.2, e3⟩

/-- A store of the segment body. -/
theorem segR_at {X : Ctx} (G : Geo X) {k : Nat} (h1 : 0x88 ≤ k) (h2 : k < 0x168) (h3 : k ≠ 0x98) (h4 : k ≠ 0xa0) :
    SegR X (X.sp + BitVec.ofNat 64 k) := by
  have e := G.at (o := k) (by omega)
  have e1 := G.at (o := 0x98) (by omega)
  have e2 := G.at (o := 0xa0) (by omega)
  unfold Ctx.at_ at e e1 e2
  refine ⟨by omega, by omega, fun h => ?_, fun h => ?_⟩ <;> (unfold Ctx.at_ at h; rw [h] at e; omega)

/-- **The pieces from their 24 words.** -/
theorem piecesAt_of {X : Ctx} {M : MachineState} {x : E}
    (h0 : M.getMem (X.sp + 352#64) = (Model.limbs x).1 &&& 0x1111111111111111#64)
    (h1 : M.getMem (X.sp + 344#64) = (Model.limbs x).1 &&& 0x2222222222222222#64)
    (h2 : M.getMem (X.sp + 336#64) = (Model.limbs x).1 &&& 0x4444444444444444#64)
    (h3 : M.getMem (X.sp + 328#64) = (Model.limbs x).1 &&& 0x8888888888888888#64)
    (h4 : M.getMem (X.sp + 320#64) = (Model.limbs x).1.reverse &&& 0x1111111111111111#64)
    (h5 : M.getMem (X.sp + 312#64) = (Model.limbs x).1.reverse &&& 0x2222222222222222#64)
    (h6 : M.getMem (X.sp + 304#64) = (Model.limbs x).1.reverse &&& 0x4444444444444444#64)
    (h7 : M.getMem (X.sp + 296#64) = (Model.limbs x).1.reverse &&& 0x8888888888888888#64)
    (h8 : M.getMem (X.sp + 288#64) = (Model.limbs x).2 &&& 0x1111111111111111#64)
    (h9 : M.getMem (X.sp + 280#64) = (Model.limbs x).2 &&& 0x2222222222222222#64)
    (h10 : M.getMem (X.sp + 272#64) = (Model.limbs x).2 &&& 0x4444444444444444#64)
    (h11 : M.getMem (X.sp + 264#64) = (Model.limbs x).2 &&& 0x8888888888888888#64)
    (h12 : M.getMem (X.sp + 256#64) = (Model.limbs x).2.reverse &&& 0x1111111111111111#64)
    (h13 : M.getMem (X.sp + 248#64) = (Model.limbs x).2.reverse &&& 0x2222222222222222#64)
    (h14 : M.getMem (X.sp + 240#64) = (Model.limbs x).2.reverse &&& 0x4444444444444444#64)
    (h15 : M.getMem (X.sp + 232#64) = (Model.limbs x).2.reverse &&& 0x8888888888888888#64)
    (h16 : M.getMem (X.sp + 224#64) = ((Model.limbs x).1 ^^^ (Model.limbs x).2) &&& 0x1111111111111111#64)
    (h17 : M.getMem (X.sp + 216#64) = ((Model.limbs x).1 ^^^ (Model.limbs x).2) &&& 0x2222222222222222#64)
    (h18 : M.getMem (X.sp + 208#64) = ((Model.limbs x).1 ^^^ (Model.limbs x).2) &&& 0x4444444444444444#64)
    (h19 : M.getMem (X.sp + 200#64) = ((Model.limbs x).1 ^^^ (Model.limbs x).2) &&& 0x8888888888888888#64)
    (h20 : M.getMem (X.sp + 192#64) = ((Model.limbs x).1 ^^^ (Model.limbs x).2).reverse &&& 0x1111111111111111#64)
    (h21 : M.getMem (X.sp + 184#64) = ((Model.limbs x).1 ^^^ (Model.limbs x).2).reverse &&& 0x2222222222222222#64)
    (h22 : M.getMem (X.sp + 176#64) = ((Model.limbs x).1 ^^^ (Model.limbs x).2).reverse &&& 0x4444444444444444#64)
    (h23 : M.getMem (X.sp + 168#64) = ((Model.limbs x).1 ^^^ (Model.limbs x).2).reverse &&& 0x8888888888888888#64) :
    PiecesAt X M 0x160 x := by
  intro j hj
  interval_cases j
  exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22,
    h23]

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {nS nE nC need : Nat}

/-- The first lane's chunk: all `64` weights of it, of `1600`. -/
theorem chunk0_len {X : Ctx} (hW : X.W.length = 1600) : (X.chunk 0).length = 64 := by
  have h := chunk_len X.W (l := 0) (by rw [chunks_length, hW]; norm_num)
  unfold Ctx.chunk; rw [h, hW]; rfl

/-- **The first lane's state** from the segment body's stores: `Loop` kept, the words it wrote, its registers. -/
theorem laneAt_of (hTK : TrKeepT) {X : Ctx} (G : Geo X) (hW : X.W.length = 1600) {slot : List E} {v' : E}
    {t' : Model.TState} {seg : Nat} {r r' : Reg → Word} {M M' : MachineState} (hS : SegAt X slot v' t' seg r M)
    (hF : FrameW (SegR X) M M') (hc : M'.code = M.code) (h2 : r' .x2 = X.sp) (h7 : r' .x7 = 0x8888888888888888#64)
    (h23 : r' .x23 = 0x4444444444444444#64) (h24 : r' .x24 = 0x2222222222222222#64)
    (h25 : r' .x25 = 0x1111111111111111#64) (w88 : M'.getMem (X.sp + 136#64) = BitVec.ofNat 64 (seg + 1))
    (w90 : M'.getMem (X.sp + 144#64) = BitVec.ofNat 64 (25 * (X.first + seg)))
    (hP : PiecesAt X M' 0x160 (X.S.getD seg 0)) (r13 : r' .x13 = BitVec.ofNat 64 (25 * (X.first + seg)))
    (r12 : r' .x12 = 1#64) (r6 : r' .x6 = M.getMem (X.at_ 0x70)) (r14 : r' .x14 = 64#64)
    (r15 : r' .x15 = M.getMem (X.at_ 0x70) + 1024#64) (r11 : r' .x11 = 1536#64) :
    LaneAt X slot v' t' seg 0 r' M' := by
  obtain ⟨hLoop, hseg, -, -, -, -, hrow⟩ := hS
  obtain ⟨-, -, -, -, -, -, -, -, -, m7, m23, m24, m25⟩ := hLoop.masks
  have hc0 := chunk0_len hW
  have e70 : M'.getMem (X.at_ 0x70) = M.getMem (X.at_ 0x70) := hF _ fun h => by
    have := G.at (o := 0x70) (by norm_num); obtain ⟨h1, -⟩ := h; omega
  refine ⟨Loop.keep G hTK hLoop (hF.mono fun a h => segR_frr G h) hc h2 (h7.trans m7.symm) (h23.trans m23.symm)
    (h24.trans m24.symm) (h25.trans m25.symm), hseg,
    by rw [show X.nl = (Model.chunksRust 64 X.W).length from rfl, chunks_length, hW]; norm_num,
    w88, w90, hP, by rw [r13, Nat.add_zero], r12, by rw [r6, e70]; simp, by rw [r14, hc0], by rw [r15, r6, hc0],
    by rw [r11, hc0, hW], ?_⟩
  have e : rowLane X.S (Model.eqKernelRust slot) X.W X.first seg 0 = rowSeg X.S (Model.eqKernelRust slot)
      X.W X.first seg := by
    simp [rowLane, lanesRow]
  rw [e]
  refine elistAtH_frame G (by simp [rowSeg_length]) (fun a h => .inl ?_) hrow hF
  obtain ⟨-, h1, -⟩ := h; omega

-- one executor run from label 271 (the high limb's and the sum's pieces, the first lane's cursors)
set_option rv_sym.heap true in
/-- **The segment body from label 271**: the low limb's pieces stored, its reversal in `x12`. -/
private theorem segB (hTK : TrKeepT) {X : Ctx} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}
    {slot : List E} {v' : E} {t' : Model.TState} {seg : Nat} {r0 r : Reg → Word} {M M1 : MachineState}
    (he : X.env = env) (F : Fx env p i L nS nE nC X.top X.m) (G : Geo X) (hW : X.W.length = 1600)
    (hS : SegAt X slot v' t' seg r0 M)
    (hk : ∀ r' M', LaneAt X slot v' t' seg 0 r' M' → AtO p i Q ret X.top rest 796 r' M')
    (hF : FrameW (SegR X) M M1) (hc : M1.code = M.code)
    (h88 : M1.getMem (X.sp + 136#64) = BitVec.ofNat 64 (seg + 1))
    (q0 : M1.getMem (X.sp + 352#64) = (Model.limbs (X.S.getD seg 0)).1 &&& 0x1111111111111111#64)
    (q1 : M1.getMem (X.sp + 344#64) = (Model.limbs (X.S.getD seg 0)).1 &&& 0x2222222222222222#64)
    (q2 : M1.getMem (X.sp + 336#64) = (Model.limbs (X.S.getD seg 0)).1 &&& 0x4444444444444444#64)
    (q3 : M1.getMem (X.sp + 328#64) = (Model.limbs (X.S.getD seg 0)).1 &&& 0x8888888888888888#64)
    (q4 : M1.getMem (X.sp + 320#64) = (Model.limbs (X.S.getD seg 0)).1.reverse &&& 0x1111111111111111#64)
    (q5 : M1.getMem (X.sp + 312#64) = (Model.limbs (X.S.getD seg 0)).1.reverse &&& 0x2222222222222222#64)
    (q6 : M1.getMem (X.sp + 304#64) = (Model.limbs (X.S.getD seg 0)).1.reverse &&& 0x4444444444444444#64)
    (hR : r .x2 = X.sp ∧ r .x10 = (Model.limbs (X.S.getD seg 0)).1 ∧ r .x11 = (Model.limbs (X.S.getD seg 0)).2 ∧
      r .x12 = (Model.limbs (X.S.getD seg 0)).1.reverse ∧ r .x9 = BitVec.ofNat 64 (25 * (X.first + seg)) ∧
      r .x5 = 0x3333333333333333#64 ∧ r .x6 = 0x5555555555555555#64 ∧ r .x7 = 0x8888888888888888#64 ∧
      r .x8 = 0xff00#64 ∧ r .x17 = 0x0f0f0f0f0f0f0f0f#64 ∧ r .x18 = 0xff0000#64 ∧
      r .x23 = 0x4444444444444444#64 ∧ r .x24 = 0x2222222222222222#64 ∧ r .x25 = 0x1111111111111111#64 ∧
      r .x31 = 0xff000000#64) :
    AtO p i Q ret X.top rest 542 r M1 := by
  have hp := F.hp
  have hL := F.hL
  have hLoop := hS.1
  have hFr := hLoop.fr
  have hHd := hLoop.hd
  have htop : 0x770 ≤ X.top.toNat := by have := G.lo; omega
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have k70 : M1.getMem (X.sp + 112#64) = M.getMem (X.at_ 0x70) := hF _ fun h => by
    have := G.at (o := 0x70) (by norm_num); obtain ⟨h1, -⟩ := h; unfold Ctx.at_ at this; omega
  have k60 : M1.getMem (X.sp + 96#64) = M.getMem (X.at_ 0x60) := hF _ fun h => by
    have := G.at (o := 0x60) (by norm_num); obtain ⟨h1, -⟩ := h; unfold Ctx.at_ at this; omega
  have k48 : M1.getMem (X.sp + 72#64) = M.getMem (X.at_ 0x48) := hF _ fun h => by
    have := G.at (o := 0x48) (by norm_num); obtain ⟨h1, -⟩ := h; unfold Ctx.at_ at this; omega
  have k50 : M1.getMem (X.sp + 80#64) = M.getMem (X.at_ 0x50) := hF _ fun h => by
    have := G.at (o := 0x50) (by norm_num); obtain ⟨h1, -⟩ := h; unfold Ctx.at_ at this; omega
  obtain ⟨-, -, -, -, -, d60, d48, d50⟩ := hHd
  rw [d60, hW] at k60
  rw [d48, hW] at k48
  rw [d50, hW] at k50
  replace G : True → Geo X := fun _ => G
  replace hS : True → SegAt X slot v' t' seg r0 M := fun _ => hS
  clear hLoop hFr
  unfold AtO
  rv_introT hR
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have hcode1 : M1.code = X.m.code := hc.trans hcode
  have hal : X.top.toNat % 16 = 0 := F.al
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hroom := F.roomD
  rw [← he] at hroom
  rv_symTH hp stop [796] with [hL]
  all_goals first | refine hk _ _ (laneAt_of hTK (G trivial) hW (hS trivial) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (piecesAt_of ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_ ?_ ?_) |
    fr_side htop hwin hcode1
  · have hF0 := hF
    rv_frameTH
    all_goals exact segR_at (G trivial) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · simp only [MachineState.code_setMem]; exact hc
  all_goals rv_mem
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact h88
  · rfl
  · exact q0
  · exact q1
  · exact q2
  · exact q3
  · exact q4
  · exact q5
  · exact q6
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  iterate 4 (rw [← reverse_net]; rfl)
  · rfl
  · rfl
  · rfl
  · rfl
  iterate 4 (rw [← reverse_net]; rfl)
  · rfl
  · rfl
  · exact k70
  · rw [k60]; rfl
  · rw [k48]; rfl
  · rw [k50]; rfl

-- one executor run, labels 201 to 271 (the bounds checks, the low limb's pieces)
set_option rv_sym.heap true in
/-- **`SegGoal`.** -/
theorem seg_proof (hTK : TrKeepT) : SegGoal env p i L nS nE nC need := by
  intro X Q ret rest slot v' t' seg r M he F hE hS hk
  have G := Geo.of he F hE
  have hW := hE.wlen
  have hcount := hE.count_le
  have htail := hE.tail
  have h25c := hE.slots
  subst he
  have hS0 := hS
  obtain ⟨hLoop, hseg, h12, h5, h6, h17, -⟩ := hS
  obtain ⟨hFr, -, hHd, -, hMk, hMid, -⟩ := hLoop
  have hp := F.hp
  have hL := F.hL
  have h2 : r .x2 = X.sp := hFr.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWin : WindowsH X.env X.top M := F.win.after hcode
  have htop : 0x770 ≤ X.top.toNat := by have := G.lo; omega
  have hsp := G.sp
  obtain ⟨m298, -, m2a8, -, -, -, -, -, -, h7, h23, h24, h25⟩ := hMk
  obtain ⟨d1, d2, -, d4, -, -, -, -⟩ := hHd
  obtain ⟨bS, bSeg, bT, hrun, -, -, -, hvSeg, hvT, -, -, hH, -⟩ := hMid
  -- the kernels' lengths
  have hsb := slotBits_le (shapeOf X.regs)
  have hSl : X.S.length = 2 ^ (X.c.point.length - X.pb) := by
    unfold Ctx.S; rw [eqKernelRust_length (by simp; unfold tailOf at htail; unfold Ctx.pb; omega)]; simp
  have hTl : (Model.eqKernelRust slot).length = 2 ^ X.sb := by
    have := sumcheck_length hrun; simp at this
    rw [eqKernelRust_length (by unfold Ctx.sb at *; omega), this]
  have hsegS : seg < X.S.length := by
    rw [hSl, show X.c.point.length - X.pb = tailOf X.c (X.regs .x12).toNat from rfl]
    exact lt_of_lt_of_le hseg hcount
  have hSne : X.S.map Model.limbs ≠ [] := by
    intro h; rw [List.map_eq_nil_iff] at h; rw [h] at hsegS; simp at hsegS
  obtain ⟨eS, bS1, bS2, bS3, elS⟩ := evec_elems hH (fun b hb => by simp [hb]) hvSeg hSne
  rw [at_add] at eS bS1 bS2 bS3 elS
  simp only [Layouts.Vec.len, Layouts.Vec.ptr, Nat.reduceAdd] at eS bS1 bS2 bS3 elS
  have hT8 : 25 * (X.first + seg) < (Model.eqKernelRust slot).length := by
    rw [hTl]; unfold Ctx.first Ctx.count Ctx.sb at *; omega
  have hTne : (Model.eqKernelRust slot).map Model.limbs ≠ [] := by
    intro h; rw [List.map_eq_nil_iff] at h; rw [h] at hT8; simp at hT8
  obtain ⟨eT, -, -, -, -⟩ := evec_elems hH (fun b hb => by simp [hb]) hvT hTne
  rw [at_add] at eT
  simp only [Layouts.Vec.len, Nat.reduceAdd] at eT
  have eT' : M.getMem (X.sp + 160#64) = BitVec.ofNat 64 (Model.eqKernelRust slot).length := by
    rw [show X.sp + 160#64 = X.at_ 0xa0 from rfl, d4]; simpa using eT
  have eS' : M.getMem (X.sp + 104#64) = BitVec.ofNat 64 X.S.length := by
    rw [show X.sp + 104#64 = X.at_ 0x68 from rfl, d2]; simpa using eS
  have bS1' : X.env.alloc.bottom ≤ (M.getMem (X.at_ 736)).toNat := bS1
  have bS2' : (M.getMem (X.at_ 736)).toNat + 16 * X.S.length ≤ X.env.alloc.top := by simpa using bS2
  have hSl58 : X.S.length ≤ 2 ^ 58 := by
    rw [hSl]; exact Nat.pow_le_pow_right (by norm_num) (by unfold tailOf at htail; unfold Ctx.pb; omega)
  have hTl10 : (Model.eqKernelRust slot).length ≤ 2 ^ 10 := by
    rw [hTl]; exact Nat.pow_le_pow_right (by norm_num) hsb
  have hPS : M.getMem (X.sp + 88#64) = M.getMem (X.at_ 736) := d1
  have hsh : BitVec.ofNat 64 seg <<< 4 = BitVec.ofNat 64 (16 * seg) := Shared.shl4_eq _
  have hwin : WindowsH X.env X.top X.m := F.win
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hea : (M.getMem (X.at_ 736) + BitVec.ofNat 64 (16 * seg)).toNat =
      (M.getMem (X.at_ 736)).toNat + 16 * seg := Rv64mc.toNat_add_ofNat (by omega)
  have hea8 : (M.getMem (X.at_ 736) + BitVec.ofNat 64 (16 * seg) + 8#64).toNat =
      (M.getMem (X.at_ 736)).toNat + 16 * seg + 8 := by
    rw [Rv64mc.toNat_add_ofNat (by rw [hea]; omega), hea]
  have hx15 : M.getMem (X.sp + 120#64) = BitVec.ofNat 64 X.first := by
    rw [show X.sp + 120#64 = X.at_ 0x78 from rfl, hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact BitVec.eq_of_toNat_eq (by simp [Ctx.first])
  have e9 : (BitVec.ofNat 64 seg + M.getMem (X.sp + 120#64)) * 25#64 = BitVec.ofNat 64 (25 * (X.first + seg)) := by
    rw [hx15, BitVec.ofNat_add_ofNat, show (25#64 : Word) = BitVec.ofNat 64 25 from rfl, BitVec.ofNat_mul_ofNat,
      show (seg + X.first) * 25 = 25 * (X.first + seg) by ring]
  have e664 : M.getMem (X.sp + 664#64) = 0xff00#64 := m298
  have e680 : M.getMem (X.sp + 680#64) = 0xff000000#64 := m2a8
  have hel := elS seg (by simpa using hsegS)
  simp only [List.getElem_map] at hel
  obtain ⟨hel0, hel1⟩ := hel
  rw [show (BitVec.ofNat 64 GenF.Layouts.E.c0 : Word) = 0#64 from rfl, BitVec.add_zero] at hel0
  rw [show (BitVec.ofNat 64 GenF.Layouts.E.c1 : Word) = 8#64 from rfl] at hel1
  have hlo : M.getMem (M.getMem (X.sp + 88#64) + BitVec.ofNat 64 seg <<< 4) = (Model.limbs (X.S.getD seg 0)).1 := by
    rw [hPS, hsh, List.getD_eq_getElem _ _ hsegS]; exact hel0
  have hhi : M.getMem (M.getMem (X.sp + 88#64) + BitVec.ofNat 64 seg <<< 4 + 8#64) =
      (Model.limbs (X.S.getD seg 0)).2 := by
    rw [hPS, hsh, List.getD_eq_getElem _ _ hsegS]; exact hel1
  have hal16 : X.top.toNat % 16 = 0 := F.al
  have hroom := F.roomD
  have hR := And.intro h2 (And.intro h12 (And.intro h5 (And.intro h6 (And.intro h17 (And.intro h7
    (And.intro h23 (And.intro h24 h25)))))))
  replace G : True → Geo X := fun _ => G
  replace hS0 : True → SegAt X slot v' t' seg r M := fun _ => hS0
  clear hE hFr hvSeg hvT hH elS hel0 hel1
  unfold AtO
  rv_introT hR
  rv_symTH hp stop [542, 3770, 3782] with [hL]
  -- the segment weight's limbs, in the heap
  · rw [hPS, hsh]; exact hWin.heap (by rw [hea]; omega) (by rw [hea]; omega)
  · rw [hPS, hsh, hea]; omega
  · rw [hPS, hsh]; exact hWin.heap (by rw [hea8]; omega) (by rw [hea8]; omega)
  · rw [hPS, hsh, hea8]; omega
  · refine segB hTK rfl F (G trivial) hW (hS0 trivial) hk ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hF0 : FrameW (SegR X) M M := FrameW.refl _ M
      rv_frameTH
      all_goals exact segR_at (G trivial) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simp only [MachineState.code_setMem]
    all_goals rv_mem
    · exact BitVec.ofNat_add_ofNat seg 1
    iterate 4 rw [hlo]
    iterate 3 (rw [e664, e680, hlo, ← reverse_net]; rfl)
    · rfl
    · exact hlo
    · exact hhi
    · rw [e664, e680, hlo, ← reverse_net]; rfl
    · exact e9
    · rfl
    · rfl
    · rfl
    · exact e664
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact e680
  · -- `25 (first + seg)` past the slots: none
    exfalso
    rw [eT', e9, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hc
    omega
  · -- `seg` at the kernel's length: none
    exfalso
    rw [eS'] at hc
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega

end Rv64mc.ProofF.Keccak.Open

/-- info: 'Rv64mc.ProofF.Keccak.Open.seg_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Keccak.Open.seg_proof
