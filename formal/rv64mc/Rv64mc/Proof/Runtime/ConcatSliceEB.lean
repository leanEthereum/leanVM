/-
  Rv64mc.Proof.Runtime.ConcatSliceEB

  `<[&[E]] as Concat<E>>::concat` never aborts on a heap holding its budget (`SpecB`): `ConcatSliceET`'s total
  contract with no stopping set, under `PreB`, `ConcatSliceET.PreT` and `Fits env csBudget`. For `n` slices of
  lengths' sum `S`, `csBudget = 16 S + 7 + n Q`, `Q = 2^(n+1) (S + 8) 16 + 7`: the block (`alloc`, `16 S + 7`)
  and one `Q` per slice's `spec_extend`. Each `spec_extend` is charged `SpecExtendB.seBudget` at the capacity
  the earlier ones left, which `SpecExtendB.CapB` bounds only by `max(2 c, len + k, 8)` (it does not say that a
  `reserve` with room keeps the capacity), so after `d` slices the capacity is at most
  `cb S d = (2^(d+1) - 1) (S + 8)` and each charge at most `Q`. At the call sites `n` is `2` or `3`. `Fits`
  bounds `16 S` far below `2^63`, so the capacity-overflow `handle_error` is not reached.

  The parts are `ConcatSliceET`'s, with `NEXT` carried by the cut invariants: kept through the first loop
  (`L1B`, `Inv32B`), within the block's budget at the join after `alloc` (`Inv82B`), and through the second loop
  as the room left for the slices still to extend, with the capacity's bound (`L2B`, `MidB`).

  ## Main definitions

  * `csQ`, `csBudget`, `PreB`, `SpecB`, `cb`, `L1B`, `Inv32B`, `Inv82B`, `L2B`, `MidB`

  ## Main results

  * `total`, `preB_lower`
-/

import Rv64mc.Proof.Runtime.ConcatSliceET
import Rv64mc.Proof.Runtime.ConcatVecEB

namespace Rv64mc.Proof.Runtime.ConcatSliceEB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Layout.FormReprT (vecT_buf)
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Runtime.AllocB (allocBudget)
open Rv64mc.Proof.Runtime.SpecExtendB (seBudget SpecExtendPreB CapB PostB)
open Rv64mc.Proof.Runtime.ConcatVecEB (SeW)
open Rv64mc.Proof.Runtime.ConcatSliceET (sptr slen lenSum SliceT PreT PostT Slots Saved fin L2 Mid after_call hdr
  hdr_ok Inv82 lenSum_lt Inv32 L1 saved saved_ok)
open Rv64mc.Gen.Alloc.Slice.SliceRefSliceE.AsConcatE.Concat (Link tmpl)

/-- The capacity after `d` slices' `spec_extend`s, at most: `S` at first, and `CapB`'s `max(2 c, S, 8)`. -/
def cb (S d : Nat) : Nat := (2 ^ (d + 1) - 1) * (S + 8)

/-- One slice's charge, at most. -/
def csQ (S n : Nat) : Nat := 2 ^ (n + 1) * (S + 8) * 16 + 7

/-- The block and one `csQ` per slice. -/
def csBudget (regs : Reg → Word) (m : MachineState) : Nat :=
  16 * lenSum m (regs .x11) (regs .x12).toNat + 7 +
    (regs .x12).toNat * csQ (lenSum m (regs .x11) (regs .x12).toNat) (regs .x12).toNat

/-- The precondition with no abort: `ConcatSliceET.PreT` and `Fits` of `csBudget`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env csBudget regs m

/-- **`<[&[E]] as Concat<E>>::concat` with no abort.** -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostT env) SretVecOut

theorem cb_zero (S : Nat) : cb S 0 = S + 8 := by simp [cb]

theorem cb_succ (S d : Nat) : cb S (d + 1) = 2 * cb S d + (S + 8) := by
  have h : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
  unfold cb
  rw [show 2 ^ (d + 1 + 1) - 1 = 2 * (2 ^ (d + 1) - 1) + 1 by rw [Nat.pow_succ]; omega]
  ring

theorem cb_le {S d n : Nat} (h : d ≤ n) : cb S d * 16 + 7 ≤ csQ S n := by
  have h1 : 2 ^ (d + 1) ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : (2 ^ (d + 1) - 1) * (S + 8) ≤ 2 ^ (n + 1) * (S + 8) :=
    Nat.mul_le_mul_right _ (le_trans (Nat.sub_le _ _) h1)
  unfold cb csQ
  omega

theorem lenSum_mono {m : MachineState} {a : Word} {j k : Nat} (h : j ≤ k) : lenSum m a j ≤ lenSum m a k := by
  induction k with
  | zero => rw [Nat.le_zero.1 h]
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le h) with h' | rfl
    · exact (ih (by omega)).trans (by simp only [lenSum]; omega)
    · exact le_rfl

theorem cap_step {c c' L kj S d : Nat} (hc : c ≤ cb S d) (hL : L + kj ≤ S)
    (h : c' ≤ 2 * c ∨ c' ≤ L + kj ∨ c' ≤ 8) : c' ≤ cb S (d + 1) := by
  rw [cb_succ]; omega

theorem room_step {N N' b Q k H : Nat} (hN : N + (k + 1) * Q ≤ H) (h : N' ≤ N + b) (hb : b ≤ Q) :
    N' + k * Q ≤ H := by
  rw [Nat.succ_mul] at hN; omega

theorem div_step (a b : Nat) : (a + 16 * b - a) / 16 = b := by
  rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide)]

/-- The second loop's head with `k + 1` slices left: `L2`, the capacity after the `n - 1 - k` slices done, and
    room for `k + 1` charges. -/
def L2B (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  L2 env m top ret regs k R M ∧
    (vecCap M (top + 18446744073709551544#64)).toNat ≤
      cb (lenSum m (regs .x11) (regs .x12).toNat) ((regs .x12).toNat - 1 - k) ∧
    (env.next M).toNat + (k + 1) * csQ (lenSum m (regs .x11) (regs .x12).toNat) (regs .x12).toNat ≤
      env.heapEnd.toNat

/-- After a slice's `spec_extend` with `k` slices left: `Mid`, the capacity after `n - k` slices, room for `k`
    charges. -/
def MidB (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  Mid env m top ret regs k R M ∧
    (vecCap M (top + 18446744073709551544#64)).toNat ≤
      cb (lenSum m (regs .x11) (regs .x12).toNat) ((regs .x12).toNat - k) ∧
    (env.next M).toNat + k * csQ (lenSum m (regs .x11) (regs .x12).toNat) (regs .x12).toNat ≤ env.heapEnd.toNat

set_option rv_sym.heap true in
/-- **After a slice's `spec_extend`**: back to the loop's head, or the return after the last slice. -/
theorem backB {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hfin : ∀ R M, (R .x2 = top + 18446744073709551536#64 ∧ R .x8 = regs .x10 ∧ Saved regs R) →
      Slots M top ret regs → env.Frame top Tactic.F m M → env.Static M → M.code = m.code →
      VecT env M (top + 18446744073709551544#64) 16 →
      (vecLen M (top + 18446744073709551544#64)).toNat = lenSum m (regs .x11) (regs .x12).toNat →
      ((vecLen M (top + 18446744073709551544#64)).toNat = 0 ∨ env.Fresh m M
        (vecPtr M (top + 18446744073709551544#64)) ((vecLen M (top + 18446744073709551544#64)).toNat * 16)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 112, ret, top⟩ :: rest, R, M⟩) :
    ∀ k, k < (regs .x12).toNat →
      (∀ k' R M, k' < k → L2B env m top ret regs k' R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 90, ret, top⟩ :: rest, R, M⟩) →
      ∀ R M, MidB env m top ret regs k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 108, ret, top⟩ :: rest, R, M⟩ := by
  intro k hkn ih R M hI
  obtain ⟨⟨hR2, hR8, hsv, h9, h19, hV, hlen, hcap, hsl, hF, hS, hcd⟩, hcB, hnB⟩ := hI
  have hR := And.intro hR2 (And.intro hR8 hsv)
  rv_introT hR
  rv_symT hp stop [90, 112] with [_hL]
  · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [h9, h19]; subst h0; omega))
    clear hc
    exact ih (k - 1) _ _ (by omega) ⟨⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by omega,
      by simp only [Tactic.rf]; rw [h9]; omega, h19, hV, by rw [hlen]; congr 1; omega, hcap, hsl, hF, hS, hcd⟩,
      by rw [show (regs .x12).toNat - 1 - (k - 1) = (regs .x12).toNat - k by omega]; exact hcB,
      by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]; exact hnB⟩
  · have hk0 : k = 0 := by
      have := congrArg BitVec.toNat hc; rw [h9, h19] at this; omega
    clear hc
    subst hk0
    rw [Nat.sub_zero] at hlen
    have hfr : (vecLen M (top + 18446744073709551544#64)).toNat = 0 ∨ env.Fresh m M
        (vecPtr M (top + 18446744073709551544#64)) ((vecLen M (top + 18446744073709551544#64)).toNat * 16) := by
      have hl := hV.2.2
      obtain ⟨-, ⟨-, -, hb2, -⟩, -⟩ := id hV
      rw [rvCapAt_eq, rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb2
      rcases hb2 with h0 | ⟨-, h5, -⟩
      · exact .inl (by omega)
      · unfold Env.Live at h5
        rcases hcap with h6 | h6
        · exact .inl (by omega)
        · exact .inr ⟨h6, by omega⟩
    exact hfin _ _ ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩ hsl hF hS hcd hV hlen hfr

-- `ConcatSliceET.loop2`'s script and the capacity and room facts.
set_option maxHeartbeats 400000 in
set_option rv_sym.heap true in
/-- **The second loop**, from its head: each slice's `spec_extend`, then the return. -/
theorem loop2B {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 80 + needS ≤ need) (hse : SeW env p L.specExtend.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h2 : regs .x2 = top) (hpre : PreT env regs m) :
    ∀ k R M, L2B env m top ret regs k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 90, ret, top⟩ :: rest, R, M⟩ := by
  have hback := backB hp hL (fin hp hL hk hW h2 hpre (by omega) h16)
  refine Total.loop (I := rvIsa) (L2B env m top ret regs) fun k R M hI ih => ?_
  obtain ⟨⟨hR2, hR8, hsv, hkn, h11, h19, hV, hlen, hcap, hsl, hF, hS, hc⟩, hcB, hnB⟩ := hI
  have hlay := env.layout
  obtain ⟨hsret, hwin0, hal0, hn0, hown1, hwin1, hal1, hsrc⟩ := hpre
  have hlim : env.stackLimit.toNat + 80 ≤ top.toNat := by omega
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hnm := hF.1
  have hnM := hF.2.1
  have kM := SpecExtendT.keep_of_frame hF (by omega)
  have hw1 := hwin1
  unfold InWin at hw1
  have ha1 : (regs .x11).toNat + 16 * (regs .x12).toNat ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x11).toNat := by
    rw [← h2]; exact hown1.1
  have hj : (regs .x12).toNat - 1 - k < (regs .x12).toNat := by omega
  have e0 : R .x11 = regs .x11 + BitVec.ofNat 64 (16 * ((regs .x12).toNat - 1 - k)) :=
    BitVec.eq_of_toNat_eq (by rw [h11, toNat_add_ofNat (by omega)])
  have e8 : R .x11 + 8#64 = regs .x11 + BitVec.ofNat 64 (16 * ((regs .x12).toNat - 1 - k) + 8) :=
    BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega), h11, toNat_add_ofNat (by omega)]; omega)
  have hs : SliceT env m (regs .x2) (m.getMem (R .x11)) (m.getMem (R .x11 + 8#64)) := by
    rw [e8, e0]; exact hsrc _ hj
  clear e0 e8
  have hs'' := hs
  unfold SliceT OffStack at hs''
  rw [h2] at hs''
  have q1 : (m.getMem (R .x11) + m.getMem (R .x11 + 8#64) <<< 4).toNat =
      (m.getMem (R .x11)).toNat + 16 * (m.getMem (R .x11 + 8#64)).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have := (m.getMem (R .x11)).isLt
    rcases hs'' with h | ⟨h, -, -⟩
    · rw [h]; omega
    · rw [inWindow_iff] at h; omega
  clear hs''
  have hle := hV.2.2
  have e72 : (top + 18446744073709551544#64).toNat = top.toNat - 72 :=
    CloneT.toNat_add_neg (k := 72) rfl (by omega)
  have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 :=
    CloneT.toNat_add_neg (k := 80) rfl (by omega)
  have hha := SpecExtendT.HdrApart.of_stack hV.2.1 hnM (by rw [e72]; omega)
  have p8 : top + 18446744073709551544#64 + 8#64 = top + 18446744073709551552#64 := by rw [BitVec.add_assoc]; rfl
  have p16 : top + 18446744073709551544#64 + 16#64 = top + 18446744073709551560#64 := by
    rw [BitVec.add_assoc]; rfl
  -- this slice's charge within one `csQ`, and the room for it
  have hkey : (2 * (M.getMem (top + 18446744073709551544#64)).toNat +
      (M.getMem (top + 18446744073709551560#64)).toNat + (m.getMem (R .x11 + 8#64)).toNat + 8) * 16 + 7 ≤
      csQ (lenSum m (regs .x11) (regs .x12).toNat) (regs .x12).toNat := by
    have e8 : R .x11 + 8#64 = regs .x11 + BitVec.ofNat 64 (16 * ((regs .x12).toNat - 1 - k) + 8) :=
      BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega), h11, toNat_add_ofNat (by omega)]; omega)
    have hm := lenSum_mono (m := m) (a := regs .x11) (show (regs .x12).toNat - 1 - k + 1 ≤ (regs .x12).toNat by omega)
    simp only [lenSum, slen] at hm
    have hs := cb_succ (lenSum m (regs .x11) (regs .x12).toNat) ((regs .x12).toNat - 1 - k)
    have hq := cb_le (S := lenSum m (regs .x11) (regs .x12).toNat)
      (show (regs .x12).toNat - 1 - k + 1 ≤ (regs .x12).toNat by omega)
    rw [vecCap_eq] at hcB
    rw [vecLen_eq, p16] at hlen
    rw [e8]
    omega
  have hroom : (env.next M).toNat + csQ (lenSum m (regs .x11) (regs .x12).toNat) (regs .x12).toNat ≤
      env.heapEnd.toNat := by
    rw [Nat.succ_mul] at hnB; omega
  have hpk := PLift.up (And.intro hkey (And.intro hroom (And.intro hcB hnB)))
  clear hkey hroom hcB hnB
  have hR := And.intro hR2 (And.intro hR8 hsv)
  rv_introT hR
  rv_symT hp stop [108] with [hL] using [hse]
  all_goals obtain ⟨hkey, hroom, hcB, hnB⟩ := hpk.down
  · exact hle
  · exact hha
  · have hbM := hV.2.1.2.2.1
    rw [rvCapAt_eq, rvPtrAt_eq, p8] at hbM
    rw [vecCap_eq, vecPtr_eq, p8] at hcap
    rw [q1, Nat.add_sub_cancel_left]
    unfold SliceT OffStack at hs
    rw [h2] at hs
    rcases hs with h | ⟨h1, h3, h4⟩
    · exact .inl (by omega)
    · refine .inr ⟨h1, by unfold OffStack; rw [e80]; omega, h4.imp (fun h => by omega) id, ?_⟩
      rcases hbM with h0 | ⟨-, h5, -⟩
      · exact .inl h0
      · unfold Env.Live at h5
        exact hcap.imp_right fun h6 => h4.imp (fun h => by omega) fun h => by omega
  · rw [q1]; omega
  · simp only [seBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, vecLen_eq, p16]
    rw [vecCap_eq, q1]
    omega
  · obtain ⟨hF1, hsl1, hcap1⟩ := after_call hlim hF hsl hV hcap hret1_14 keep1_1 hret1_23 rfl
    have hV1 : VecT env m1 (top + 18446744073709551544#64) 16 :=
      ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
    have hc1 : m1.code = m.code := hret1_26.trans hc
    -- the capacity after this slice and the room left
    have hcB1 := hret1_24
    have hnB1 := hret1_25
    simp only [seBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, vecLen_eq, p16] at hnB1
    simp only [vecLen_eq, p16] at hcB1
    rw [vecCap_eq, q1, div_step] at hnB1
    rw [vecCap_eq M, q1, div_step] at hcB1
    have e8 : R .x11 + 8#64 = regs .x11 + BitVec.ofNat 64 (16 * ((regs .x12).toNat - 1 - k) + 8) :=
      BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega), h11, toNat_add_ofNat (by omega)]; omega)
    have hm := lenSum_mono (m := m) (a := regs .x11)
      (show (regs .x12).toNat - 1 - k + 1 ≤ (regs .x12).toNat by clear * - hkn; omega)
    simp only [lenSum, slen] at hm
    rw [vecCap_eq] at hcB
    have hlen' := hlen
    rw [vecLen_eq, p16] at hlen'
    rw [hlen', e8] at hcB1
    have hcap2 : (vecCap m1 (top + 18446744073709551544#64)).toNat ≤
        cb (lenSum m (regs .x11) (regs .x12).toNat) ((regs .x12).toNat - k) := by
      rw [show (regs .x12).toNat - k = (regs .x12).toNat - 1 - k + 1 by clear * - hkn; omega]
      exact cap_step hcB hm hcB1
    have hnext2 := room_step hnB hnB1 hkey
    clear hcB1 hnB1 hm hcB hkey hroom hnB hlen' e8 hret1_25 hret1_26 hpk
    have hS1 := hret1_15
    have h22 := hret1_22
    clear keep1_1 keep1_2 hret1_14 hret1_16 hret1_17 hret1_18 hret1_19 hret1_20 hret1_21 hret1_22 hret1_23 hret1_24
      hret1_15 hV hcap hha hle hs kM hF hS hc hsl hw1 ha1 hsrc hown1 hwin1 hsret hwin0
    have e8 : R .x11 + 8#64 = regs .x11 + BitVec.ofNat 64 (16 * ((regs .x12).toNat - 1 - k) + 8) :=
      BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega), h11, toNat_add_ofNat (by omega)]; omega)
    have hl8 : (slen m (regs .x11) ((regs .x12).toNat - 1 - k)).toNat = (m.getMem (R .x11 + 8#64)).toNat := by
      rw [e8]
    have hlen1 : (vecLen m1 (top + 18446744073709551544#64)).toNat = lenSum m (regs .x11) ((regs .x12).toNat - k) := by
      have e1 : (regs .x12).toNat - k = (regs .x12).toNat - 1 - k + 1 := by omega
      rw [h22, hlen, q1, e1]
      simp only [lenSum]
      omega
    have x16 : (R .x11 + 16#64).toNat = (regs .x11).toNat + 16 * ((regs .x12).toNat - k) := by
      rw [toNat_add_ofNat (by omega), h11]; omega
    exact hback k hkn ih _ _ ⟨⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, x16, h19, hV1, hlen1, hcap1, hsl1, hF1,
      hS1, hc1⟩, hcap2, hnext2⟩



/-- The header's capacity read back. -/
theorem hdr_cap {M : MachineState} {top c B : Word} (h80 : 80 ≤ top.toNat) :
    vecCap (hdr M top c B) (top + 18446744073709551544#64) = c := by
  have g : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 80 → (top + c).toNat = top.toNat - k :=
    fun c k hc hk => CloneT.toNat_add_neg hc (by omega)
  have e72 := g 18446744073709551544#64 72 rfl (by omega)
  have e64 := g 18446744073709551552#64 64 rfl (by omega)
  have e56 := g 18446744073709551560#64 56 rfl (by omega)
  have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b hab e => hab (by rw [e])
  rw [vecCap_eq]
  simp only [hdr]
  rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
    MachineState.getMem_setMem_eq]

/-- `NEXT` after the header's stores. -/
theorem hdr_next {env : Env} {M : MachineState} {top c B : Word} (hlim : env.stackLimit.toNat + 80 ≤ top.toNat) :
    env.next (hdr M top c B) = env.next M := by
  have g : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 80 → (top + c).toNat = top.toNat - k :=
    fun c k hc hk => CloneT.toNat_add_neg hc (by omega)
  simp only [hdr]
  rw [Env.next_setMem_stack (by rw [g _ 56 rfl (by omega)]; omega),
    Env.next_setMem_stack (by rw [g _ 64 rfl (by omega)]; omega),
    Env.next_setMem_stack (by rw [g _ 72 rfl (by omega)]; omega)]

/-- The prologue's saves keep `NEXT`. -/
theorem saved_next {env : Env} {m : MachineState} {top ret : Word} {regs : Reg → Word}
    (hlim : env.stackLimit.toNat + 80 ≤ top.toNat) : env.next (saved m top ret regs) = env.next m := by
  have g : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 80 → (top + c).toNat = top.toNat - k :=
    fun c k hc hk => CloneT.toNat_add_neg hc (by omega)
  simp only [saved]
  rw [Env.next_setMem_stack (by rw [g _ 48 rfl (by omega)]; omega),
    Env.next_setMem_stack (by rw [g _ 40 rfl (by omega)]; omega),
    Env.next_setMem_stack (by rw [g _ 32 rfl (by omega)]; omega),
    Env.next_setMem_stack (by rw [g _ 24 rfl (by omega)]; omega),
    Env.next_setMem_stack (by rw [g _ 16 rfl (by omega)]; omega),
    Env.next_setMem_stack (by rw [g _ 8 rfl (by omega)]; omega)]

/-- `Inv82` and `NEXT` within the block's budget. -/
def Inv82B (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (R : Reg → Word) (M : MachineState) :
    Prop :=
  Inv82 env m top ret regs R M ∧
    (env.next M).toNat ≤ (env.next m).toNat + 16 * lenSum m (regs .x11) (regs .x12).toNat + 7

/-- `Inv32` and `NEXT` kept. -/
def Inv32B (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (R : Reg → Word) (M : MachineState) :
    Prop :=
  Inv32 env m top ret regs R M ∧ (env.next M).toNat ≤ (env.next m).toNat

/-- `L1` and `NEXT` kept. -/
def L1B (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  L1 env m top ret regs k R M ∧ (env.next M).toNat ≤ (env.next m).toNat

set_option rv_sym.heap true in
/-- **From instruction 82**: the header built, then the second loop. -/
theorem at82B {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 80 + needS ≤ need) (hse : SeW env p L.specExtend.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h2 : regs .x2 = top) (hpre : PreT env regs m) (hfit : Fits env csBudget regs m) :
    ∀ R M, Inv82B env m top ret regs R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 82, ret, top⟩ :: rest, R, M⟩ := by
  have hl2 := loop2B hp hL hnS hse hk hneed hW h16 h2 hpre
  have hlt := lenSum_lt hpre hW.heapEnd_le (regs .x12).toNat le_rfl
  have hW1 := hW.heapEnd_le
  obtain ⟨-, -, -, hn0, -, hwin1, -, -⟩ := hpre
  intro R M hI
  obtain ⟨⟨hR2, hR8, hsv, hR11, hR19, h18, hB, hsl, hF, hS, hc⟩, hnB⟩ := hI
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 80 ≤ top.toNat := by omega
  have hn : 16 * (regs .x12).toNat ≤ 0xc0000000 := by unfold InWin at hwin1; omega
  have hw1 := hwin1
  unfold InWin at hw1
  obtain ⟨hV, hlen, hcap, hsl1, hF1, hS1⟩ := hdr_ok (ret := ret) (regs := regs) hlim h16 hW hsl hF hS
    (by omega) hB
  have hc1 : (hdr M top (R .x18) (R .x10)).code = m.code := by simp only [hdr, MachineState.code_setMem]; exact hc
  have h19 : (regs .x11 + regs .x12 <<< 4).toNat = (regs .x11).toNat + 16 * (regs .x12).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have e0 : (regs .x12).toNat - 1 - ((regs .x12).toNat - 1) = 0 := by omega
  have hcB0 : (vecCap (hdr M top (R .x18) (R .x10)) (top + 18446744073709551544#64)).toNat ≤
      cb (lenSum m (regs .x11) (regs .x12).toNat) ((regs .x12).toNat - 1 - ((regs .x12).toNat - 1)) := by
    rw [hdr_cap (by omega), e0, cb_zero, ← h18]; omega
  have hnB0 : (env.next (hdr M top (R .x18) (R .x10))).toNat +
      ((regs .x12).toNat - 1 + 1) * csQ (lenSum m (regs .x11) (regs .x12).toNat) (regs .x12).toNat ≤
      env.heapEnd.toNat := by
    rw [hdr_next hlim, Nat.sub_add_cancel hn0]
    unfold Fits csBudget at hfit
    omega
  have hpk := PLift.up (And.intro hcB0 hnB0)
  clear hB hsl hF hS hw1 hcB0 hnB0 hnB hfit
  have hR := And.intro hR2 (And.intro hR8 (And.intro hR11 (And.intro hR19 hsv)))
  rv_introT hR
  rv_symT hp stop [90] with [hL]
  obtain ⟨hcB0, hnB0⟩ := hpk.down
  refine hl2 ((regs .x12).toNat - 1) _ _ ⟨⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by omega, ?_, h19, hV, ?_,
    hcap, hsl1, hF1, hS1, hc1⟩, hcB0, hnB0⟩
  · show (regs .x11).toNat = _
    rw [e0]; rfl
  · rw [hlen, e0]; rfl

set_option rv_sym.heap true in
/-- **From instruction 32**: the size check, `alloc` (none when the sum is `0`), to the join at 82. -/
theorem at32B {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needA needH : Nat}
    (hal : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hnA : env.stackLimit.toNat + 80 + needA ≤ top.toNat) (hnH : env.stackLimit.toNat + 80 + needH ≤ top.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hpre : PreT env regs m) (hfit : Fits env csBudget regs m)
    (h82 : ∀ R M, Inv82B env m top ret regs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 82, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Inv32B env m top ret regs R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 32, ret, top⟩ :: rest, R, M⟩ := by
  have hlt := lenSum_lt hpre hW.heapEnd_le (regs .x12).toNat le_rfl
  clear hpre
  intro R M hI
  obtain ⟨⟨hR2, hR8, hsv, hR11, hR19, h18, hsl, hF, hS, hc⟩, hnB⟩ := hI
  have hW1 := hW.heapEnd_le
  unfold Fits csBudget at hfit
  have hlay := env.layout
  have hsh : (R .x18 <<< 4).toNat = 16 * (R .x18).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hR := And.intro hR2 (And.intro hR8 (And.intro hR11 (And.intro hR19 hsv)))
  rv_introT hR
  rv_symT hp stop [82] with [hL] using [hal, hhe]
  · have h0 : (R .x18).toNat = 0 := by have := congrArg BitVec.toNat hc; rw [hsh] at this; simp at this; omega
    exact h82 _ _ ⟨⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, by simp only [Tactic.rf]; simp; omega,
      .inl rfl, hsl, hF, hS, hc_1⟩, by omega⟩
  · -- `alloc`'s `Fits`: the block of the lengths' sum
    simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [hsh]
    omega
  · have e80 : (top + 18446744073709551536#64).toNat = top.toNat - 80 :=
      CloneT.toNat_add_neg (k := 80) rfl (by omega)
    obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hsl
    have g : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → 0 < k → k ≤ 48 →
        m1.getMem (top + c) = M.getMem (top + c) := fun c k hc' h0 hk' => by
      have e := CloneT.toNat_add_neg (t := top) hc' (by omega)
      have := hret1_14.2.1
      have := hW.nextAddr_ge
      refine hret1_14.2.2 _ fun hw => ?_
      rcases hw with hw | hw | hw | hw
      · rw [e80, e] at hw; omega
      · rw [e] at hw; omega
      · rw [hw] at e; omega
      · exact hw
    have := hF.1
    rw [hsh] at hret1_18
    exact h82 _ _ ⟨⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, h18,
      .inr ⟨⟨by simp only [Tactic.rf]; omega, by simp only [Tactic.rf]; omega⟩,
        by simp only [Tactic.rf]; exact hret1_17⟩,
      ⟨(g _ 8 rfl (by omega) (by omega)).trans t1, (g _ 16 rfl (by omega) (by omega)).trans t2,
        (g _ 24 rfl (by omega) (by omega)).trans t3, (g _ 32 rfl (by omega) (by omega)).trans t4,
        (g _ 40 rfl (by omega) (by omega)).trans t5, (g _ 48 rfl (by omega) (by omega)).trans t6⟩,
      hF.trans hret1_14 (by rw [e80]; omega) (fun b hb => hb.elim), hret1_15, hret1_20.trans hc_1⟩, by
        have h := hret1_19
        simp only [allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at h
        rw [hsh] at h
        omega⟩
  · -- a null block: `alloc`'s is at or above `NEXT`
    intro _ _ _ _ _ _
    exfalso
    have := hW.next_ge
    have := hF.1
    rw [hc] at hret1_16
    simp only [BitVec.toNat_ofNat] at hret1_16
    omega
  · -- `handle_error`: the lengths' sum's bytes fit an `isize`
    intro _ _ _ _ _ _
    exact absurd (Multilinear.SelectorPointB.no_ovf (by omega)) hc

set_option rv_sym.heap true in
/-- **The first loop**, from its head: the lengths summed, then instruction 32. -/
theorem loop1B {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hW : Windows env top m) (hlim : env.stackLimit.toNat + 80 ≤ top.toNat)
    (h2 : regs .x2 = top) (hpre : PreT env regs m)
    (h32 : ∀ R M, Inv32B env m top ret regs R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 32, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, L1B env m top ret regs k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 24, ret, top⟩ :: rest, R, M⟩ := by
  have hlt := lenSum_lt hpre hW.heapEnd_le
  obtain ⟨-, -, -, hn0, hown1, hwin1, hal1, -⟩ := hpre
  refine Total.loop (I := rvIsa) (L1B env m top ret regs) fun k R M hI ih => ?_
  obtain ⟨⟨hR2, hR8, hsv, hR11, hR19, hkn, h10, h12, h18, hsl, hF, hS, hc⟩, hnB⟩ := hI
  have hlay := env.layout
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hnm := hF.1
  have hnM := hF.2.1
  have kM := SpecExtendT.keep_of_frame hF (by omega)
  have hw1 := hwin1
  unfold InWin at hw1
  have ha1 : (regs .x11).toNat + 16 * (regs .x12).toNat ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x11).toNat := by
    rw [← h2]; exact hown1.1
  have e10 : R .x10 = regs .x11 + BitVec.ofNat 64 (16 * ((regs .x12).toNat - 1 - k) + 8) :=
    BitVec.eq_of_toNat_eq (by rw [h10, toNat_add_ofNat (by omega)]; omega)
  have hsum : (m.getMem (R .x10) + R .x18).toNat = lenSum m (regs .x11) ((regs .x12).toNat - 1 - k + 1) := by
    have := hlt ((regs .x12).toNat - 1 - k + 1) (by omega)
    simp only [lenSum, slen] at this ⊢
    rw [BitVec.toNat_add, e10, h18]
    omega
  clear e10
  have hR := And.intro hR2 (And.intro hR8 (And.intro hR11 (And.intro hR19 hsv)))
  rv_introT hR
  have x16 : (R .x10 + 16#64).toNat = (R .x10).toNat + 16 := toNat_add_ofNat (by omega)
  rv_symT hp stop [24, 32] with [_hL]
  · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [x16, h10, h12]; subst h0; omega))
    clear hc
    have e : (regs .x12).toNat - 1 - k + 1 = (regs .x12).toNat - 1 - (k - 1) := by omega
    rw [e] at hsum
    exact ih (k - 1) _ _ (by omega) ⟨⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, by omega,
      by simp only [Tactic.rf]; rw [x16, h10]; omega, h12, hsum, hsl, hF, hS, hc_1⟩, hnB⟩
  · have hk0 : k = 0 := by
      have := congrArg BitVec.toNat hc; rw [x16, h10, h12] at this; omega
    clear hc
    subst hk0
    have e : (regs .x12).toNat - 1 - 0 + 1 = (regs .x12).toNat := by omega
    rw [e] at hsum
    exact h32 _ _ ⟨⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, hsum, hsl, hF, hS, hc_1⟩, hnB⟩


set_option rv_sym.heap true in
/-- **`<[&[E]] as Concat<E>>::concat` never aborts under `Fits` of `csBudget`.** -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needS needH : Nat} (hnA : 80 + needA ≤ need) (hnS : 80 + needS ≤ need) (hnH : 80 + needH ≤ need)
    (hal : HoldsT env p L.alloc.idx needA (fun regs m => AllocPre regs m ∧ Fits env allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + allocBudget regs m))
    (hse : SeW env p L.specExtend.idx needS) (hhe : Aborts env p L.handleError.idx needH) : SpecB env p i need := by
  rv_autoT hp with [hL] using [hal, hhe, hse]
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 80 ≤ top.toNat := by omega
  have hpre : PreT env regs m :=
    ⟨⟨hpre_6, hpre_7⟩, hpre_8, hpre_9, hpre_10, ⟨hpre_11, hpre_12⟩, hpre_13, hpre_14, hpre_15⟩
  have h82 := at82B hp hL hnS hse hk hpre_3 hpre_18 hpre_17 hpre_2 hpre hpre_16
  have h32 := at32B hp hL hal hhe (by omega) (by omega) hpre_18 hpre_17 hpre hpre_16 h82
  obtain ⟨hsl0, hF0, hS0, hc0⟩ := saved_ok (ret := ret) (regs := regs) hlim hpre_5 hpre_4
  simp only [saved] at hsl0 hF0 hS0 hc0
  have hW1 := hpre_18.heapEnd_le
  have e0 : (regs .x12).toNat - 1 - ((regs .x12).toNat - 1) = 0 := by omega
  have hsn := saved_next (m := m) (ret := ret) (regs := regs) hlim
  simp only [saved] at hsn
  refine loop1B hp hL hpre_18 hlim hpre_2 hpre h32 ((regs .x12).toNat - 1) _ _
    ⟨⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, by omega, ?_, ?_, ?_, hsl0, hF0, hS0, hc0⟩, by rw [hsn]⟩
  · show (regs .x11 + 8#64).toNat = _
    rw [toNat_add_ofNat (by omega), e0]
  · show (regs .x11 + 8#64 + regs .x12 <<< 4).toNat = _
    rw [BitVec.toNat_add, toNat_add_ofNat (by omega), BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  · show (0#64).toNat = _
    rw [e0]; rfl


/-- `PreB` at the heap end `NEXT + csBudget`: the slot and the slices' array are the caller's (`Owned`), so
    `Placed`; a slice below `NEXT` or from the heap's end, which only lowers. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hE' : (env.next m).toNat + csBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hsr, hw, ha, hn0, ho, hw1, ha1, hsrc⟩, hf⟩, -⟩, -⟩ := h
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  unfold Fits at hf
  have hle : (env.next m).toNat ≤ hE.toNat := by omega
  have hlo := env.lowerHeap_heapEnd_le hE
  refine ⟨⟨hsr, Multilinear.OwnSliceB.inWin_lower hw hsr hlim hn hle, ha, hn0, ho,
    Multilinear.OwnSliceB.inWin_lower hw1 ho hlim hn hle, ha1, fun k hk => ?_⟩, ?_⟩
  · rcases hsrc k hk with h0 | ⟨hw2, hof, hx⟩
    · exact .inl h0
    · exact .inr ⟨hw2, hof, hx.imp id fun h => by omega⟩
  · show (env.next m).toNat + csBudget regs m ≤ _
    rw [Env.lowerHeap_heapEnd (by omega)]
    omega

end Rv64mc.Proof.Runtime.ConcatSliceEB

/-- info: 'Rv64mc.Proof.Runtime.ConcatSliceEB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.ConcatSliceEB.total
