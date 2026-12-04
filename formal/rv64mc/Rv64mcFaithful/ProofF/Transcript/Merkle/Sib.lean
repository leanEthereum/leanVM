/-
  Rv64mcFaithful.ProofF.Transcript.Merkle.Sib

  **One level** (part 3, labels 150 to 173 and 174 to 278): from `SibAt k j`, the sibling loaded (`sib_bytes`),
  `memset` of the state's tail, the node and the sibling stored in the bit's order, `keccak_f` (`hash_pair` inlined
  as one permutation), the new node loaded; to `SibAt k (j + 1)` (label 174) or `Chk' k` (label 83).

  ## Main results

  * `sib_left`, `sib_right`, `sib_ok`
-/

import Rv64mcFaithful.ProofF.Transcript.Merkle.SibW
import Rv64mcFaithful.ProofF.Shared.Contracts.Hash
import Rv64mc.Proof.Hash.KeccakF.Defs

namespace Rv64mc.ProofF.Transcript.Merkle

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.ProofF.Transcript.NextScalars (Cx)
open Rv64mc.GenF.Verifier.Transcript.Transcript.Merkle (Link tmpl)

variable {X : Ctx} {need : Nat}

/-- A word of the frame, by its offset from the stack top. -/
theorem top_add (O : X.Ok need) {c : Word} (hc : 2 ^ 64 - 0x180 ≤ c.toNat) :
    (X.top + c).toNat = X.top.toNat - (2 ^ 64 - c.toNat) := by
  have := O.room'; rw [BitVec.toNat_add]; have := c.isLt; omega

/-- A permutation's lanes `0` to `3` in memory. -/
theorem kf_word {M : MachineState} {b : Word} {ws : List Word} (hK : WordsAt M b (Model.keccakFRust ws))
    (hl : ws.length = 25) {i : Nat} (hi : i < 4) :
    M.getMem (b + BitVec.ofNat 64 (8 * i)) = (Model.keccakFRust ws).getD i 0 := by
  have hl' : (Model.keccakFRust ws).length = 25 := Rv64mc.Proof.Hash.KeccakF.length_stAt hl 0
  rw [hK.2 i (by omega), List.getD_eq_getElem _ _ (by omega)]

/-- The next level's registers. -/
theorem lvl_succ {s : Word} {j : Nat} : s + BitVec.ofNat 64 (32 * j) + 32#64 = s + BitVec.ofNat 64 (32 * (j + 1)) := by
  rw [BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add]

/-- **`memset`'s zeros** as the state's lanes `9` to `24`. -/
theorem tail_zero {M : MachineState} {b : Word} (hb : b.toNat % 8 = 0) (hw : b.toNat + 200 < 2 ^ 64)
    (hm : ∀ k < 128, M.getByte (b + 72#64 + BitVec.ofNat 64 k) = 0#8) :
    ∀ o, 72 ≤ o → o < 200 → o % 8 = 0 → M.getMem (b + BitVec.ofNat 64 o) = 0#64 := by
  intro o h1 h2 h3
  have e : b + BitVec.ofNat 64 o = b + 72#64 + BitVec.ofNat 64 (o - 72) := by
    rw [BitVec.add_assoc, show (72#64 : Word) = BitVec.ofNat 64 72 from rfl, ← BitVec.ofNat_add]
    congr 2; omega
  have e72 : (b + 72#64).toNat = b.toNat + 72 := toNat_add_ofNat (by omega)
  rw [e]
  exact zero_words (n := 128) (by omega) (by omega) hm (by omega) (by omega)

/-- **The next node's words**, bit `0` (the node on the left) or not. -/
theorem next_words (hPh : Ph X) {k j : Nat} (hk : k < X.n) (hj : j < X.height) (hl2 : (X.sib k j).length = 32)
    {i : Nat} (hi : i < 4) :
    (Model.digestWordsRust (Proof.Merkle.RootP.climbTo (X.P k) (j + 1))).getD i 0 =
      (Model.keccakFRust (if bitAt X k j = 0#64 then
        pst (Model.digestWordsRust (Proof.Merkle.RootP.climbTo (X.P k) j)) (Model.digestWordsRust (X.sib k j))
      else
        pst (Model.digestWordsRust (X.sib k j)) (Model.digestWordsRust (Proof.Merkle.RootP.climbTo (X.P k) j)))).getD
        i 0 := by
  have hsl := (shape_at hPh hk).2
  have hj' : j < (X.P k).siblings.length := by omega
  have hsib : X.sib k j = (X.P k).siblings[j] := by unfold Ctx.sib; rw [List.getD_eq_getElem]
  have hl1 := Proof.Merkle.RootP.length_climbTo (X.P k) j
  rw [Proof.Merkle.RootP.next_digest hj' rfl hsib, show (X.P k).leafIndex >>> (BitVec.ofNat 64 j &&& 63#64).toNat &&&
    1#64 = bitAt X k j from rfl]
  split_ifs
  · exact pair_words hl1 hl2 hi
  · exact pair_words hl2 hl1 hi

/-- **The pair stored** (label 160): `SibAt` but the node, the state `ws` at `0x50` but lanes `8` and `16`, and the
next node lanes `0` to `3` of its permutation. -/
def Lvl (X : Ctx) (k j : Nat) (ws : List Word) (r : Reg → Word) (M : MachineState) : Prop :=
  Loop X k r M ∧ M.getMem (X.at_ 0x20) = X.path k ∧ j < X.height ∧ r .x21 = BitVec.ofNat 64 j ∧
    r .x22 = X.sibs k + BitVec.ofNat 64 (32 * j) ∧ r .x24 = X.sibs k + BitVec.ofNat 64 (32 * X.height) ∧
    r .x23 = (X.P k).leafIndex ∧ ws.length = 25 ∧ ws.getD 8 0 = 1#64 ∧ ws.getD 16 0 = 0x8000000000000000#64 ∧
    (∀ i < 25, i ≠ 8 → i ≠ 16 → M.getMem (X.at_ 0x50 + BitVec.ofNat 64 (8 * i)) = ws.getD i 0) ∧
    ∀ i < 4, (Model.digestWordsRust (Proof.Merkle.RootP.climbTo (X.P k) (j + 1))).getD i 0 =
      (Model.keccakFRust ws).getD i 0

set_option rv_sym.heap true in
-- The call to `keccak_f` and the loads and stores around it, each step through the executor.
set_option maxHeartbeats 250000 in
/-- **The permutation and the next level** (labels 160 to 173). -/
theorem sib_tail {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (hkf : KeccakFC X.env p L.keccakF.idx 656)
    {Q : State rvIsa → Prop} {rest : List Frame} {k j : Nat} {ws : List Word}
    (hS : ∀ R M, SibAt X k (j + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 348, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    (hC : ∀ R M, Chk' X k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 166, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hB : Lvl X k j ws R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 320, X.regs .x1, X.top⟩ :: rest, R, M⟩ := by
  obtain ⟨hLp, h20, hj, r21, r22, r24, r23, hl, w8, w16, hws, hnx⟩ := hB
  obtain ⟨F, H, T, hPh, hFx, hCk, hR⟩ := id hLp
  have hW := O.win.after F.code
  have hroom := O.room'
  have hO := O.room
  have hng := O.need_ge
  have hal := O.align
  have hw := O.win.winFacts
  unfold WinFacts at hw
  have hx2 : R .x2 = X.top + 18446744073709551232#64 := F.2.2.1
  have hsp : (X.top + 18446744073709551232#64).toNat = X.top.toNat - 0x180 :=
    Rv64mc.ProofF.Heap.toNat_neg rfl (by omega)
  obtain ⟨-, -, -, -, f28⟩ := hFx.norm
  obtain ⟨-, hsw, -⟩ := sibs_at O (Ctx.cx O F H) F hPh hCk.2.1 hj
  simp only [Ctx.at_eq, BitVec.reduceAdd] at hws h20
  have e50 := top_add O (c := 18446744073709551312#64) (by decide)
  have e20 := top_add O (c := 18446744073709551264#64) (by decide)
  have e90 := top_add O (c := 18446744073709551376#64) (by decide)
  have ed0 := top_add O (c := 18446744073709551440#64) (by decide)
  simp only [BitVec.toNat_ofNat] at e50 e20 e90 ed0
  have hF2 : FrameW (Scr X) M ((M.setMem (X.top + 18446744073709551376#64) 1#64).setMem
      (X.top + 18446744073709551440#64) (M.getMem (X.top + 18446744073709551272#64))) :=
    ((FrameW.refl _ M).setMem (by unfold Scr; rw [e90, O.sp_toNat]; omega)).setMem
      (by unfold Scr; rw [ed0, O.sp_toNat]; omega)
  have hsl := (shape_at hPh hCk.2.1).2
  rv_introT hx2
  rv_symTH hp stop [348, 166] with [hL] using [hkf ws]
  · exact EnvH.static_setMem_stack (EnvH.static_setMem_stack F.static (by omega)) (by omega)
  · show WordsAt _ (X.top + 18446744073709551312#64) ws
    rw [f28]
    exact lanes_at (by omega) hl hws (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) w8 w16
  all_goals
    have hK : WordsAt m1 (X.top + 18446744073709551312#64) (Model.keccakFRust ws) := hret1_16
    have hk : FrameW (Scr X) M m1 := hF2.trans hret1_14 fun a ha => by
      simp only [StackW, Shared.stateW, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha
      unfold Scr; rw [O.sp_toNat]; rw [hsp] at ha; rw [e50] at ha; omega
    have h20' : m1.getMem (X.top + 18446744073709551264#64) = X.path k := by
      rw [hret1_14 _ (by
        simp only [StackW, Shared.stateW, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, not_or,
          not_and, not_lt]
        rw [hsp, e20, e50]; omega),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e20, ed0]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e20, e90]; omega))]
      exact h20
    have n0 := kf_word hK hl (i := 0) (by decide)
    have n1 := kf_word hK hl (i := 1) (by decide)
    have n2 := kf_word hK hl (i := 2) (by decide)
    have n3 := kf_word hK hl (i := 3) (by decide)
    simp only [Nat.reduceMul, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd, ← hnx _ (by decide : 0 < 4),
      ← hnx _ (by decide : 1 < 4), ← hnx _ (by decide : 2 < 4), ← hnx _ (by decide : 3 < 4)] at n0 n1 n2 n3
    have h20'' : m1.getMem (X.at_ 0x20) = X.path k := by simp only [Ctx.at_eq, BitVec.reduceAdd]; exact h20'
  -- the last level
  · have hjh : j + 1 = X.height := by
      have e := congrArg BitVec.toNat hc
      rw [r22, r24, lvl_succ, toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at e
      omega
    have er : (X.P k).root = Proof.Merkle.RootP.climbTo (X.P k) (j + 1) := by
      rw [← Proof.Merkle.RootP.climbTo_length, hsl, hjh]
    exact hC _ _ ⟨hLp.scr O hk hret1_17 rfl, h20'', by rw [er]; exact ⟨n0, n1, n2, n3⟩⟩
  -- the next level
  · have hjh : j + 1 ≠ X.height := fun e => hc (by rw [r22, r24, lvl_succ, e])
    exact hS _ _ ⟨hLp.scr O hk hret1_17 rfl, h20'', by omega, by rw [r21, BitVec.ofNat_add]; rfl,
      by rw [r22, lvl_succ]; rfl, r24, r23, n0, n1, n2, n3⟩

set_option rv_sym.heap true in
-- The call to `memset` and eight stores, each step through the executor.
set_option maxHeartbeats 280000 in
/-- **Bit `0`** (labels 268 to 278, 160 to 173): `hash_pair(node, sibling)`. -/
theorem sib_left {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (hms : MemsetGH X.env p L.memset.idx 0) (hkf : KeccakFC X.env p L.keccakF.idx 656)
    {Q : State rvIsa → Prop} {rest : List Frame} {k j : Nat}
    (hS : ∀ R M, SibAt X k (j + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 348, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    (hC : ∀ R M, Chk' X k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 166, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hB : SibB X k j R M) (hb : bitAt X k j = 0#64) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 536, X.regs .x1, X.top⟩ :: rest, R, M⟩ := by
  obtain ⟨⟨hLp, h20, hj, r21, r22, r24, r23, hN⟩, s0, s1, s2, s3, a10, a11, a12⟩ := hB
  obtain ⟨F, H, T, hPh, hFx, hCk, hR⟩ := id hLp
  have hW := O.win.after F.code
  have hroom := O.room'
  have hO := O.room
  have hng := O.need_ge
  have hal := O.align
  have hw := O.win.winFacts
  unfold WinFacts at hw
  have hx2 : R .x2 = X.top + 18446744073709551232#64 := F.2.2.1
  have hsp : (X.top + 18446744073709551232#64).toNat = X.top.toNat - 0x180 :=
    Rv64mc.ProofF.Heap.toNat_neg rfl (by omega)
  simp only [Ctx.at_eq, BitVec.reduceAdd] at a10 h20
  obtain ⟨n0, n1, n2, n3⟩ := hN
  obtain ⟨-, -, hD, -⟩ := sibs_at O (Ctx.cx O F H) F hPh hCk.2.1 hj
  have e50 := top_add O (c := 18446744073709551312#64) (by decide)
  have e20 := top_add O (c := 18446744073709551264#64) (by decide)
  have e98 := top_add O (c := 18446744073709551384#64) (by decide)
  simp only [BitVec.toNat_ofNat] at e50 e20 e98
  have hs : ∀ c : Word, 2 ^ 64 - 0x150 ≤ c.toNat → c.toNat ≤ 2 ^ 64 - 0x70 → Scr X (X.top + c) := fun c h1 h2 => by
    unfold Scr; rw [top_add O (by omega), O.sp_toNat]; omega
  rv_introT hx2
  rv_symTH hp stop [320] with [hL] using [hms]
  · exact F.static
  · have hz := tail_zero (M := m1) (b := X.top + 18446744073709551312#64) (by omega) (by omega) fun t ht => by
      have := hret1_16 t (by rw [a12]; exact ht)
      rw [a10, a11] at this
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at this ⊢; rw [this]; decide
    have hk0 : FrameW (Scr X) M m1 := FrameW.mono hret1_14 fun a ha => by
      simp only [StackW, a10, a12] at ha
      unfold Scr; rw [O.sp_toNat]; rw [hsp] at ha; rw [e98] at ha; simp only [BitVec.toNat_ofNat] at ha; omega
    have hk := ((((((((hk0.setMem (v := R .x26) (hs (18446744073709551312#64) (by decide) (by decide))).setMem
      (v := R .x27) (hs (18446744073709551320#64) (by decide) (by decide))).setMem
      (v := R .x8) (hs (18446744073709551328#64) (by decide) (by decide))).setMem
      (v := R .x18) (hs (18446744073709551336#64) (by decide) (by decide))).setMem
      (v := R .x9) (hs (18446744073709551344#64) (by decide) (by decide))).setMem
      (v := R .x25) (hs (18446744073709551352#64) (by decide) (by decide))).setMem
      (v := R .x20) (hs (18446744073709551360#64) (by decide) (by decide))).setMem
      (v := R .x19) (hs (18446744073709551368#64) (by decide) (by decide)))
    have hl2 : (X.sib k j).length = 32 := hD.1
    have ht := X.top.isLt
    simp only [sw] at s0 s1 s2 s3
    refine sib_tail hp hL O hkf hS hC (ws := pst (Model.digestWordsRust (Proof.Merkle.RootP.climbTo (X.P k) j))
      (Model.digestWordsRust (X.sib k j)))
      ⟨hLp.scr O hk (by simp only [MachineState.code_setMem]; assumption) rfl, ?_, hj,
      r21, r22, r24, r23, rfl, rfl, rfl, fun ii hi h8 h16 => ?_, fun ii hi => ?_⟩
    · simp only [Ctx.at_eq, BitVec.reduceAdd]
      repeat rw [MachineState.getMem_setMem_ne (add_ne_add (by decide))]
      rw [hret1_14 _ (by simp only [StackW, a10, a12, hsp, e20, e98, BitVec.toNat_ofNat]; omega)]
      exact h20
    · simp only [Ctx.at_eq, BitVec.reduceAdd]
      rw [n0, n1, n2, n3, s0, s1, s2, s3]
      exact pst_lanes hz (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
        (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
        (by rw [BitVec.add_assoc]; rfl) ii hi h8 h16
    · rw [next_words hPh hCk.2.1 hj hl2 hi]
      simp only [hb, ↓reduceIte]

set_option rv_sym.heap true in
-- The call to `memset` and eight stores, each step through the executor.
set_option maxHeartbeats 240000 in
/-- **Bit `1`** (labels 150 to 159): `hash_pair(sibling, node)`. -/
theorem sib_right {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (hms : MemsetGH X.env p L.memset.idx 0) (hkf : KeccakFC X.env p L.keccakF.idx 656)
    {Q : State rvIsa → Prop} {rest : List Frame} {k j : Nat}
    (hS : ∀ R M, SibAt X k (j + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 348, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    (hC : ∀ R M, Chk' X k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 166, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hB : SibB X k j R M) (hb : bitAt X k j ≠ 0#64) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 300, X.regs .x1, X.top⟩ :: rest, R, M⟩ := by
  obtain ⟨⟨hLp, h20, hj, r21, r22, r24, r23, hN⟩, s0, s1, s2, s3, a10, a11, a12⟩ := hB
  obtain ⟨F, H, T, hPh, hFx, hCk, hR⟩ := id hLp
  have hW := O.win.after F.code
  have hroom := O.room'
  have hO := O.room
  have hng := O.need_ge
  have hal := O.align
  have hw := O.win.winFacts
  unfold WinFacts at hw
  have hx2 : R .x2 = X.top + 18446744073709551232#64 := F.2.2.1
  have hsp : (X.top + 18446744073709551232#64).toNat = X.top.toNat - 0x180 :=
    Rv64mc.ProofF.Heap.toNat_neg rfl (by omega)
  simp only [Ctx.at_eq, BitVec.reduceAdd] at a10 h20
  obtain ⟨n0, n1, n2, n3⟩ := hN
  obtain ⟨-, -, hD, -⟩ := sibs_at O (Ctx.cx O F H) F hPh hCk.2.1 hj
  have e50 := top_add O (c := 18446744073709551312#64) (by decide)
  have e20 := top_add O (c := 18446744073709551264#64) (by decide)
  have e98 := top_add O (c := 18446744073709551384#64) (by decide)
  simp only [BitVec.toNat_ofNat] at e50 e20 e98
  have hs : ∀ c : Word, 2 ^ 64 - 0x150 ≤ c.toNat → c.toNat ≤ 2 ^ 64 - 0x70 → Scr X (X.top + c) := fun c h1 h2 => by
    unfold Scr; rw [top_add O (by omega), O.sp_toNat]; omega
  rv_introT hx2
  rv_symTH hp stop [320] with [hL] using [hms]
  · exact F.static
  · have hz := tail_zero (M := m1) (b := X.top + 18446744073709551312#64) (by omega) (by omega) fun t ht => by
      have := hret1_16 t (by rw [a12]; exact ht)
      rw [a10, a11] at this
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at this ⊢; rw [this]; decide
    have hk0 : FrameW (Scr X) M m1 := FrameW.mono hret1_14 fun a ha => by
      simp only [StackW, a10, a12] at ha
      unfold Scr; rw [O.sp_toNat]; rw [hsp] at ha; rw [e98] at ha; simp only [BitVec.toNat_ofNat] at ha; omega
    have hk := ((((((((hk0.setMem (v := R .x9) (hs (18446744073709551312#64) (by decide) (by decide))).setMem
      (v := R .x25) (hs (18446744073709551320#64) (by decide) (by decide))).setMem
      (v := R .x20) (hs (18446744073709551328#64) (by decide) (by decide))).setMem
      (v := R .x19) (hs (18446744073709551336#64) (by decide) (by decide))).setMem
      (v := R .x26) (hs (18446744073709551344#64) (by decide) (by decide))).setMem
      (v := R .x27) (hs (18446744073709551352#64) (by decide) (by decide))).setMem
      (v := R .x8) (hs (18446744073709551360#64) (by decide) (by decide))).setMem
      (v := R .x18) (hs (18446744073709551368#64) (by decide) (by decide)))
    have hl2 : (X.sib k j).length = 32 := hD.1
    have ht := X.top.isLt
    simp only [sw] at s0 s1 s2 s3
    refine sib_tail hp hL O hkf hS hC (ws := pst (Model.digestWordsRust (X.sib k j))
      (Model.digestWordsRust (Proof.Merkle.RootP.climbTo (X.P k) j)))
      ⟨hLp.scr O hk (by simp only [MachineState.code_setMem]; assumption) rfl, ?_, hj,
      r21, r22, r24, r23, rfl, rfl, rfl, fun ii hi h8 h16 => ?_, fun ii hi => ?_⟩
    · simp only [Ctx.at_eq, BitVec.reduceAdd]
      repeat rw [MachineState.getMem_setMem_ne (add_ne_add (by decide))]
      rw [hret1_14 _ (by simp only [StackW, a10, a12, hsp, e20, e98, BitVec.toNat_ofNat]; omega)]
      exact h20
    · simp only [Ctx.at_eq, BitVec.reduceAdd]
      rw [s0, s1, s2, s3, n0, n1, n2, n3]
      exact pst_lanes hz (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
        (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl)
        (by rw [BitVec.add_assoc]; rfl) ii hi h8 h16
    · rw [next_words hPh hCk.2.1 hj hl2 hi]
      simp only [hb, ↓reduceIte]

/-- **Part 3, one level**: from `SibAt k j` (label 174) to `SibAt k (j + 1)` or `Chk' k` (label 83). -/
theorem sib_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (hms : MemsetGH X.env p L.memset.idx 0) (hkf : KeccakFC X.env p L.keccakF.idx 656)
    {Q : State rvIsa → Prop} {rest : List Frame} {k j : Nat}
    (hS : ∀ R M, SibAt X k (j + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 348, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    (hC : ∀ R M, Chk' X k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 166, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hA : SibAt X k j R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 348, X.regs .x1, X.top⟩ :: rest, R, M⟩ :=
  sib_bytes hp O (fun _ _ hB hb => sib_left hp hL O hms hkf hS hC hB hb)
    (fun _ _ hB hb => sib_right hp hL O hms hkf hS hC hB hb) hA

end Rv64mc.ProofF.Transcript.Merkle
