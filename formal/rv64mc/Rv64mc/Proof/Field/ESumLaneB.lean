/-
  Rv64mc.Proof.Field.ESumLaneB

  `E::sum` over `claim.weights.chunks(64).zip(&eq_lane).map(|(lane, &e)| e * dot(&eq_z, lane))` (`verify_layer`'s
  bit-position sum, 27) never aborts where every chunk is full and as long as `eq_z` (`SumSafeB`):
  `ESumLaneT.SumSafeT` with no stopping set, under `SumPreB`, `ESumLaneT.SumPreT` and `LaneOk`: unless the zip is
  empty, its `n` chunks of size `c` fit (`c n` at most `v`'s length, so each chunk holds `c` elements), `eq_z` holds
  `c` elements, and `eq_lane`'s first `n` elements are `Placed` (for `HoldsT.within`). At the one call site
  `v = claim.weights` holds `BITS = 1600 = 25 * 64` elements, `c = 64`, `eq_z = eq_kernel(&local[..6])` holds `64`.
  `dot` is then called on slices of one length and does not abort (`DotB`, through `dotAnyB`). The proof is
  `ESumLaneT`'s. It does not allocate.

  ## Main definitions

  * `LaneOk`, `SumPreB`, `SumSafeB`

  ## Main results

  * `dotAnyB`, `loop_ok`, `entry_ok`, `total`, `preB_lower`
-/

import Rv64mc.Proof.Field.ESumLaneT
import Rv64mc.Proof.Multilinear.DotB

namespace Rv64mc.Proof.Field.ESumLaneB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Proof.Multilinear
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Runtime.SavedT (SlotsIn slots_le)
open Rv64mc.Proof.Field.KInvT (dropPost)
open Rv64mc.Proof.Field.ESumFormT (kept)
open Rv64mc.Proof.Multilinear.DotSafeT (elemsAt elemsAt_length sliceArgs_elemsAt)
open Rv64mc.Proof.Field.ESumLaneT (PreD ZipW VecW SumPreT Mem slots call_back owned_mono LInv ret_ok)
open Rv64mc.Gen.Verifier.Field.E.SumMapZipChunksEIterEVerifyLayerClosure3 (Link tmpl)

/-- **`dot` with no abort at slices of one length**: `DotB.specB` at the elements its slices hold. -/
theorem dotAnyB {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : DotB.specB env p i need) :
    HoldsT env p i need (fun regs m => PreD env regs m ∧ (regs .x11).toNat = (regs .x13).toNat)
      (fun _ _ _ _ => True) :=
  fun Q ret top rest regs m ⟨⟨he, hs, hst, hn, ⟨⟨hox, hoy, hwx, hwy⟩, hl⟩, hal⟩, hW⟩ hstop hk =>
    h (elemsAt m (regs .x10) (regs .x11).toNat) (elemsAt m (regs .x12) (regs .x13).toNat) Q ret top rest regs m
      ⟨⟨he, hs, hst, hn, ⟨⟨sliceArgs_elemsAt hox.2, sliceArgs_elemsAt hoy.2,
        by simpa [elemsAt_length, Layouts.E.byteSize] using hox,
        by simpa [elemsAt_length, Layouts.E.byteSize] using hoy,
        by rw [elemsAt_length]; exact hwx, by rw [elemsAt_length]; exact hwy⟩,
        by simp only [elemsAt_length, hl]⟩, hal⟩, hW⟩ hstop
      fun r' m' ⟨⟨ha', hf, hs', _⟩, hc⟩ => hk r' m' ⟨⟨ha', hf, hs', trivial⟩, hc⟩

/-- `dot`'s two lengths equal, sealed so that the executor leaves it as one goal. -/
@[irreducible] def EqLen (regs : Reg → Word) : Prop := (regs .x11).toNat = (regs .x13).toNat

theorem dotAny_sealed {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : DotB.specB env p i need) :
    HoldsT env p i need (fun regs m => PreD env regs m ∧ EqLen regs) (fun _ _ _ _ => True) := by
  unfold EqLen; exact dotAnyB h

/-- Unless the zip (`x10`) is empty, its `n` chunks full (`c n` at most `v`'s length), `eq_z` of `c` elements,
    `eq_lane`'s first `n` elements `Placed`. -/
def LaneOk (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  (m.getMem (regs .x10 + 48#64)).toNat = 0 ∨
    ((m.getMem (regs .x10 + 16#64)).toNat * (m.getMem (regs .x10 + 48#64)).toNat ≤
        (m.getMem (regs .x10 + 8#64)).toNat ∧
      (m.getMem (m.getMem (regs .x10 + 56#64) + 16#64)).toNat = (m.getMem (regs .x10 + 16#64)).toNat ∧
      Placed env m (m.getMem (regs .x10 + 24#64)) (16 * (m.getMem (regs .x10 + 48#64)).toNat))

/-- The precondition with no abort: `SumPreT` and `LaneOk`. -/
def SumPreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  SumPreT env regs m ∧ LaneOk env regs m

/-- **The contract with no abort**: it returns, writing nothing of its caller's. -/
def SumSafeB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (SumPreB env) (fun _ _ _ _ => True)

set_option rv_sym.heap true in
/-- **The loop**, from its head: the chunk's length (`min` of `v`'s elements left and the size), the next `eq_lane`
    element, `dot(eq_z, chunk)` and the product, then back to the head (one pair fewer) or the return. -/
theorem loop_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needD needU : Nat} (hnD : 112 + needD ≤ need) (hnU : 112 + needU ≤ need)
    (hdot : DotB.specB env p L.dot.idx needD) (hmul : Field.EMulT.specT env p L.mul.idx needU)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {vp bp c zp zl : Word} {vl n : Nat} (hcn : c.toNat * (n - 1) < vl) (hwv : InWin env vp (16 * vl))
    (hav : vp.toNat % 8 = 0) (hov : env.Owned m top vp (16 * vl)) (hwb : InWin env bp (16 * n))
    (hab : bp.toNat % 8 = 0) (hoz : env.Owned m top zp (16 * zl.toNat))
    (hwz : zl.toNat = 0 ∨ InWin env zp (16 * zl.toNat) ∧ zp.toNat % 8 = 0) (hfull : c.toNat * n ≤ vl)
    (hzc : zl.toNat = c.toNat) :
    ∀ k R M, LInv env ret top regs m vp bp c zp zl vl n k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 150, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInv env ret top regs m vp bp c zp zl vl n) fun k R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨-, -, -, h23, h27, h24, hk1, hkn, h20, h26, h25, hM⟩ := id hI
  have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
  have hwbl := hwb.lt
  have hwvl := hwv.lt
  have hcj : c.toNat * (n - k) < vl := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hcn
  have hea : (R .x25 + 18446744073709551608#64).toNat = bp.toNat + 16 * (n - k) := by
    rw [BitVec.toNat_add, h25, BitVec.toNat_ofNat]; omega
  have hd0 := hwb.dword hW hab hea (by omega) (by omega)
  have hd8 := hwb.dword (x := R .x25) (o := 16 * (n - k) + 8) hW hab (by omega) (by omega) (by omega)
  have hpk := PLift.up (And.intro hfull hzc)
  clear hfull hzc
  rv_introT hI
  rv_symT hp stop [150, 38] through [110] with [hL, hlim] using [dotAny_sealed hdot, dropPost hmul]
  all_goals obtain ⟨hfull, hzc⟩ := hpk.down
  any_goals (
    unfold EqLen
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    first
      | exact hzc
      | (exfalso
         rw [BitVec.lt_def] at hc
         have h1 : c.toNat * (n - k + 1) ≤ c.toNat * n := Nat.mul_le_mul_left _ (by omega)
         have h2 : c.toNat * (n - k + 1) = c.toNat * (n - k) + c.toNat := Nat.mul_succ _ _
         clear * - hc h1 h2 h26 hfull
         omega))
  all_goals clear hfull hzc
  all_goals
    first
      | have hM2 := call_back hret2_14 keep2_1 hret2_16 hret2_15 hlim
          (call_back hret1_14 keep1_1 hret1_16 hret1_15 hlim hM)
      | have hM2 := call_back hret4_14 keep4_1 hret4_16 hret4_15 hlim
          (call_back hret3_14 keep3_1 hret3_16 hret3_15 hlim hM)
  -- the return, after the last pair
  any_goals exact ret_ok env p i L hp hk hlim hal hW _ _ rfl hM2
  -- back to the head, one pair fewer
  all_goals
    have hk2 : 2 ≤ k := Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega))
    have hcj1 : c.toNat * (n - k + 1) < vl := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hcn
    have hcs : c.toNat * (n - k + 1) = c.toNat * (n - k) + c.toNat := Nat.mul_succ _ _
    have hc4 : (c <<< 4).toNat = 16 * c.toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    refine ih (k - 1) _ _ (by omega) ⟨rfl, rfl, rfl, rfl, rfl, ?_, by omega, by omega, ?_, ?_, ?_, hM2⟩
    all_goals simp only [Tactic.rf]
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · rw [show n - (k - 1) = n - k + 1 by omega, BitVec.toNat_add, hc4, h20]; omega
    · rw [show n - (k - 1) = n - k + 1 by omega, BitVec.toNat_sub, h26]; omega
    · rw [toNat_add_ofNat (by omega)]; omega


set_option rv_sym.heap true in
/-- **After the prologue** (instruction 14): the zip's index and length read; the return for an empty zip, else
    the iterator's words and `eq_z`'s read, through `Mem` (`kept`), and the loop from the first pair. -/
theorem entry_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needD needU : Nat} (hnD : 112 + needD ≤ need) (hnU : 112 + needU ≤ need)
    (hdot : DotB.specB env p L.dot.idx needD) (hmul : Field.EMulT.specT env p L.mul.idx needU)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {a : Word} (haa : a.toNat % 8 = 0) (hwa : InWin env a 64) (hoa : env.Owned m top a 64)
    (h40 : m.getMem (a + 40#64) = 0#64) (hzip : ZipW env m top a) (haz : (m.getMem (a + 56#64)).toNat % 8 = 0)
    (hwz : InWin env (m.getMem (a + 56#64)) 24) (hoz : env.Owned m top (m.getMem (a + 56#64)) 24)
    (hvz : VecW env m top (m.getMem (a + 56#64)))
    (hlo : (m.getMem (a + 48#64)).toNat = 0 ∨
      ((m.getMem (a + 16#64)).toNat * (m.getMem (a + 48#64)).toNat ≤ (m.getMem (a + 8#64)).toNat ∧
        (m.getMem (m.getMem (a + 56#64) + 16#64)).toNat = (m.getMem (a + 16#64)).toNat ∧
        Placed env m (m.getMem (a + 24#64)) (16 * (m.getMem (a + 48#64)).toNat))) :
    ∀ R M, R .x2 = top + 18446744073709551504#64 → R .x10 = a → Mem env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ := by
  intro R M h2 h10 hM
  have hlim : env.stackLimit.toNat + 112 ≤ top.toNat := by omega
  have hI : R .x2 = top + 18446744073709551504#64 ∧ R .x10 = a := ⟨h2, h10⟩
  have hpack : PLift (ZipW env m top a ∧ VecW env m top (m.getMem (a + 56#64)) ∧ Mem env ret top regs m M ∧
      ((m.getMem (a + 48#64)).toNat = 0 ∨
        ((m.getMem (a + 16#64)).toNat * (m.getMem (a + 48#64)).toNat ≤ (m.getMem (a + 8#64)).toNat ∧
          (m.getMem (m.getMem (a + 56#64) + 16#64)).toNat = (m.getMem (a + 16#64)).toNat ∧
          Placed env m (m.getMem (a + 24#64)) (16 * (m.getMem (a + 48#64)).toNat)))) :=
    ⟨⟨hzip, hvz, hM, hlo⟩⟩
  clear hzip hvz hM hlo
  rv_introT hI
  rv_symT hp stop [150, 38] with [hL, hlim]
  all_goals
    obtain ⟨hzip, hvz, hM, hlo⟩ := hpack.down
    have hwl := hwa.lt
    have ko : ∀ o : Word, o.toNat + 8 ≤ 64 → M.getMem (a + o) = m.getMem (a + o) := fun o ho =>
      kept hM (by omega) (by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; rcases hoa.1 with h | h <;> omega)
    have k0 : M.getMem a = m.getMem a := by simpa using ko 0#64 (by decide)
    have kz : ∀ o : Word, o.toNat + 8 ≤ 24 →
        M.getMem (m.getMem (a + 56#64) + o) = m.getMem (m.getMem (a + 56#64) + o) := fun o ho =>
      kept hM (by omega) (by
        have := hwz.lt
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; rcases hoz.1 with h | h <;> omega)
  -- `eq_z`'s header
  any_goals (rw [ko 56#64 (by decide)]; first
    | exact (hwz.dword_add (x := m.getMem (a + 56#64)) (o := 0) (k := 8) hW haz (by omega) (by omega)
        (by omega)).1
    | exact (hwz.dword_add (x := m.getMem (a + 56#64)) (o := 0) (k := 8) hW haz (by omega) (by omega)
        (by omega)).2
    | exact (hwz.dword_add (x := m.getMem (a + 56#64)) (o := 0) (k := 16) hW haz (by omega) (by omega)
        (by omega)).1
    | exact (hwz.dword_add (x := m.getMem (a + 56#64)) (o := 0) (k := 16) hW haz (by omega) (by omega)
        (by omega)).2)
  -- the loop from the first pair
  · rw [ko 40#64 (by decide), h40, ko 48#64 (by decide)] at hc
    rw [ko 8#64 (by decide), ko 16#64 (by decide), ko 24#64 (by decide), ko 40#64 (by decide), h40,
      ko 48#64 (by decide), ko 56#64 (by decide), k0, kz 8#64 (by decide), kz 16#64 (by decide)]
    have hn0 : (m.getMem (a + 48#64)).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    obtain ⟨hcn, hwv, hav, hov, hwb, hab⟩ := hzip.resolve_left hn0
    obtain ⟨hfull, hzc, -⟩ := hlo.resolve_left hn0
    have := hwb.lt
    refine loop_ok env p i L hp hL hnD hnU hdot hmul hk hstk hal hW hcn hwv hav hov hwb hab hvz.1 hvz.2 hfull hzc
      (m.getMem (a + 48#64)).toNat _ _ ⟨rfl, rfl, rfl, rfl, rfl, ?_, by omega, le_rfl, ?_, ?_, ?_, hM⟩
    all_goals simp only [Tactic.rf, BitVec.zero_mul, BitVec.zero_shiftLeft, BitVec.zero_add, BitVec.sub_zero,
      BitVec.add_zero, Nat.sub_self, Nat.mul_zero]
    all_goals first | omega | rw [toNat_add_ofNat (by omega)]
  -- an empty zip: the return
  · exact ret_ok env p i L hp hk hlim hal hW _ _ rfl hM

set_option rv_sym.heap true in
/-- **`verify_layer`'s bit-position sum never aborts** under `LaneOk`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needD needU : Nat} (hnD : 112 + needD ≤ need) (hnU : 112 + needU ≤ need)
    (hdot : DotB.specB env p L.dot.idx needD) (hmul : Field.EMulT.specT env p L.mul.idx needU) :
    SumSafeB env p i need := by
  rv_autoT hp stop [28] with [hL]
  rw [hpre_2] at hpre_8 hpre_14
  rw [hpre_2] at hpre_11 hpre_16
  refine entry_ok env p i L hp hL hnD hnU hdot hmul hk hpre_3 hpre_20 hpre_21 hpre_6 hpre_7 ⟨hpre_8, hpre_9⟩
    hpre_10 hpre_11 hpre_12 hpre_13 ⟨hpre_14, hpre_15⟩ ⟨⟨hpre_16, hpre_17⟩, hpre_18⟩ hpre_19 _ _ rfl rfl ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> rv_closeT


/-- `SumPreB` at a heap end no lower than `NEXT`: the iterator, `v`, `eq_z` and its header the caller's
    (`Owned`), `eq_lane`'s elements `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (SumPreB env) ret top regs m)
    (hle : (env.next m).toNat + 0 = hE.toNat) : SumPreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨a1, w1, o1, h40, hz, a2, w2, o2, ⟨o3, hv⟩⟩, hl⟩, -⟩, -⟩ := h
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  have hle' : (env.next m).toNat ≤ hE.toNat := by omega
  refine ⟨⟨a1, Multilinear.OwnSliceB.inWin_lower w1 o1 hlim hn hle', o1, h40, ?_, a2,
    Multilinear.OwnSliceB.inWin_lower w2 o2 hlim hn hle', o2, o3, ?_⟩, hl⟩
  · rcases hz with h0 | ⟨hc, hwv, hav, hov, hwb, hab⟩
    · exact .inl h0
    rcases hl with h0 | ⟨-, -, hp⟩
    · exact .inl h0
    exact .inr ⟨hc, Multilinear.OwnSliceB.inWin_lower hwv hov hlim hn hle', hav, hov,
      Runtime.WinB.InWin.lower hwb hp hn hle', hab⟩
  · rcases hv with h0 | ⟨hw, ha⟩
    · exact .inl h0
    · exact .inr ⟨Multilinear.OwnSliceB.inWin_lower hw o3 hlim hn hle', ha⟩

end Rv64mc.Proof.Field.ESumLaneB

/-- info: 'Rv64mc.Proof.Field.ESumLaneB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Field.ESumLaneB.total
