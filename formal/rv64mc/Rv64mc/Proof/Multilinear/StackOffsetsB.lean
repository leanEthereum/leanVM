/-
  Rv64mc.Proof.Multilinear.StackOffsetsB

  `stack_offsets` (174) never aborts where the heap at entry holds the offsets' block (`SpecB`): `8 n` bytes for `n`
  sizes, with `alloc`'s rounding. `try_allocate_in` is called under its second contract (`TryAllocateInB`), so it
  returns `Ok` and `handle_error` is reached on no path; the inner loop's bounds check (`offsets[index]`, `index`
  below the sizes' length) passes by the loop's invariant. The proof is `StackOffsetsT.total`'s, its loops restated
  with no stopping set (`innerB`, `outerB`).

  ## Main definitions

  * `soBudget`, `PreB`, `SpecB`

  ## Main results

  * `innerB`, `outerB`, `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Multilinear.StackOffsetsT
import Rv64mc.Proof.Runtime.TryAllocateInB
import Rv64mc.Proof.Multilinear.OwnSliceB

namespace Rv64mc.Proof.Multilinear.StackOffsetsB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.TryAllocateInT (TryAllocSpecT OkBuf TryAllocSafePost)
open Rv64mc.Proof.Runtime.TryAllocateInB (TryAllocSpecZB TryAllocPreB taBudget)
open Rv64mc.Proof.Runtime.CloneT (ClonePostT)
open Rv64mc.Proof.Multilinear.StackOffsetsT
open Rv64mc.Gen.Verifier.Multilinear.StackOffsets (Link tmpl)

/-- `stack_offsets`' budget: the offsets' block of `n` words and `alloc`'s rounding. -/
def soBudget (regs : Reg → Word) (_m : MachineState) : Nat := 8 * (regs .x12).toNat + 7

/-- The precondition with no abort: `PreT` and `Fits`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env soBudget regs m

/-- **`stack_offsets` with no abort.** -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (ClonePostT env 8) (Spec.Whir.SretOut 32)

set_option rv_sym.heap true in
/-- **The inner loop** with no abort (the index below the sizes' length), from its head to the outer loop's test. -/
theorem innerB {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hnP : 64 + needP ≤ need)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top P s : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hA : BufT env m (regs .x12) (regs .x11) 8)
    (hn0 : (regs .x12).toNat ≠ 0)
    (hk : ∀ R M, Inv74 env m top ret P regs s R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 74, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, IInv env m top ret P regs s k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 104, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (IInv env m top ret P regs s) fun k R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨⟨⟨⟨-, -, -, -, -, -, -, -, -, -, hM⟩, -, -, -, -, hbuf⟩, -, -, -, -⟩, j, hj, hx7, hx6, hx5, hx11⟩ := id hI
  have hnM := hM.2.1.2.1
  have hnm := hM.2.1.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  obtain ⟨hP1, hP2, hP3, hP8⟩ := hbuf.resolve_left hn0
  obtain ⟨a1, a2, a3⟩ : 0x10000000 ≤ (regs .x11).toNat ∧
      (regs .x11).toNat + 8 * (regs .x12).toNat ≤ (env.next m).toNat ∧ (regs .x11).toNat % 8 = 0 := by
    rcases hA with h | ⟨h1, h2, h3⟩
    · exact absurd h hn0
    · unfold Env.Live at h2; exact ⟨h1, by omega, h3⟩
  have w7 := elem_ok (j := j) (c := (regs .x12).toNat) a1 a2 a3 hnx hW1 hx7 (by omega)
  have w6 := elem_ok (j := j) (c := (regs .x12).toNat) hP1 hP3 hP8 hnM hW1 hx6 (by omega)
  obtain ⟨hM1, hn1⟩ := store_ok (a := R .x6) (v := R .x14) (by omega) hM (by omega) (by omega)
  have h8 := Runtime.CloneT.toNat_add_neg (t := R .x5) (c := 18446744073709551608#64) (k := 8) rfl (by omega)
  rv_introT hI
  rv_symT hp stop [104, 74, 94] with [hL] using [hpb]
  all_goals rv_symT hp stop [104, 74] with [hL]
  all_goals
    have hb1 : (regs .x12).toNat = 0 ∨ (0x10000000 ≤ P.toNat ∧ (env.next m).toNat ≤ P.toNat ∧
        P.toNat + 8 * (regs .x12).toNat ≤ (env.next (M.setMem (R .x6) (R .x14))).toNat ∧ P.toNat % 8 = 0) :=
      .inr ⟨hP1, hP2, by rw [hn1]; exact hP3, hP8⟩
  · exact hk _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM⟩, rfl, rfl, rfl, rfl, hbuf⟩, rfl, rfl,
      rfl, rfl⟩
  · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [h8]; simp; omega))
    refine ih (k - 1) _ _ (by omega) ⟨⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM⟩, rfl, rfl, rfl,
        rfl, hbuf⟩,
      rfl, rfl, rfl, rfl⟩, j + 1, by omega, ?_, ?_, ?_, ?_⟩ <;> simp only [Tactic.rf]
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [h8]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
  · exact hk _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM1⟩, rfl, rfl, rfl, rfl, hb1⟩, rfl, rfl,
      rfl, rfl⟩
  · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [h8]; simp; omega))
    refine ih (k - 1) _ _ (by omega) ⟨⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM1⟩, rfl, rfl, rfl,
        rfl, hb1⟩,
      rfl, rfl, rfl, rfl⟩, j + 1, by omega, ?_, ?_, ?_, ?_⟩ <;> simp only [Tactic.rf]
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [h8]; omega
    · rw [toNat_add_ofNat (by omega)]; omega

set_option rv_sym.heap true in
/-- **The outer loop** with no abort, one pass per size from the largest down to `0`, from its head to the return. -/
theorem outerB {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hnP : 64 + needP ≤ need)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top P : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (ClonePostT env 8) (Spec.Whir.SretOut 32) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hA : BufT env m (regs .x12) (regs .x11) 8)
    (hown : env.Owned m top (regs .x10) 32) (hwin : InWin env (regs .x10) 32) (hal : (regs .x10).toNat % 8 = 0)
    (hn8 : (regs .x12).toNat * 8 < 2 ^ 63) :
    ∀ k R M, OInv env m top ret P regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (OInv env m top ret P regs) fun k R M hI ih => ?_
  have hlay := env.layout
  have h74 : ∀ R' M', Inv74 env m top ret P regs (R .x11) R' M' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 74, ret, top⟩ :: rest, R', M'⟩ := by
    intro R' M' hJ
    obtain ⟨hC, -, -, -, -⟩ := id hJ
    have hM := hC.1.2.2.2.2.2.2.2.2.2.2
    have hbuf := hC.2.2.2.2.2
    have hx := hI.2.2.2.2
    rv_introT hJ
    rv_symT hp stop [78, 116] with [hL]
    · exact fin hp hL hk (by omega) hW h16 hown hwin hal hn8 _ _
        ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM⟩, rfl, rfl, rfl, rfl, hbuf⟩ rfl
    · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by simp; omega))
      refine ih (k - 1) _ _ (by omega) ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM⟩, rfl, rfl, rfl,
          rfl, hbuf⟩,
        rfl, rfl, rfl, ?_⟩
      simp only [Tactic.rf]
      rw [Runtime.CloneT.toNat_add_neg (c := 18446744073709551615#64) (k := 1) rfl (by omega)]
      omega
  obtain ⟨hC, -, -, -, -⟩ := id hI
  have hM := hC.1.2.2.2.2.2.2.2.2.2.2
  have hbuf := hC.2.2.2.2.2
  have hs : (regs .x12 <<< 3).toNat = 8 * (regs .x12).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  rv_introT hI
  rv_symT hp stop [74, 104] with [hL]
  · exact h74 _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM⟩, rfl, rfl, rfl, rfl, hbuf⟩, rfl,
      rfl, rfl, rfl⟩
  · have hn0 : (regs .x12).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    refine innerB hp hL hnP hpb hstop hstk hnx hW h16 hA hn0 h74 ((regs .x12).toNat - 1) _ _
      ⟨⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM⟩, rfl, rfl, rfl, rfl, hbuf⟩, rfl, rfl, rfl, rfl⟩, 0,
        by omega, ?_, ?_, ?_, ?_⟩ <;> simp only [Tactic.rf]
    · omega
    · omega
    · rw [hs]; omega
    · rfl

set_option rv_sym.heap true in
/-- **`stack_offsets` with no abort**, with 64 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needT needP needH : Nat} (hnT : 64 + needT ≤ need) (hnP : 64 + needP ≤ need) (hnH : 64 + needH ≤ need)
    (hta : TryAllocSpecZB env p L.tryAllocateInInVerifier.idx needT)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    (hhe : Aborts env p L.handleError.idx needH) : SpecB env p i need := by
  have hta' : HoldsT env p L.tryAllocateInInVerifier.idx needT (TryAllocPreB env)
      (fun regs m r' m' => (TryAllocSafePost env regs m r' m' ∧ OkBuf env (regs .x14).toNat regs m') ∧
        m'.getMem (taTagAt (regs .x10)) = 0#64) TryAllocOut :=
    Isa.TContract.mono hta (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, ⟨⟨_, h1, h2⟩, h3⟩⟩, hc⟩ =>
      ⟨⟨ha, hf, hs, ⟨⟨h1, h2⟩, h3⟩⟩, hc⟩) fun _ _ _ _ _ _ _ h => h
  rv_autoT hp stop [56, 66] with [hL] using [hta', hhe]
  -- `try_allocate_in`'s bytes and its `Fits`, from `soBudget`'s
  · have h := hpre_11
    have hW := hpre_13.heapEnd_le
    unfold soBudget at h
    simp only [show (8#64 : Word).toNat = 8 from rfl]
    omega
  · show (env.next m).toNat + ((regs .x12).toNat * (8#64 : Word).toNat + 7) ≤ env.heapEnd.toNat
    have h := hpre_11
    unfold soBudget at h
    simp only [show (8#64 : Word).toNat = 8 from rfl]
    omega
  -- `try_allocate_in` returns `Ok`: `handle_error` is not reached
  · exact hc (by simpa [taTagAt] using hret1_18)

  all_goals
    have hlay := env.layout
    rw [hpre_2] at hpre_6
    have hlim : env.stackLimit.toNat + 64 ≤ top.toNat := by omega
    obtain ⟨hF0, hS0, hn0, hsl0, hc0⟩ := saved_ok (out := Spec.Whir.SretOut 32 regs m) (ret := ret) (regs := regs)
      hlim hpre_5 hpre_4
    simp only [saved] at hF0 hS0 hn0 hsl0 hc0
    have t64 : (top + 18446744073709551552#64).toNat = top.toNat - 64 :=
      Runtime.CloneT.toNat_add_neg (c := 18446744073709551552#64) (k := 64) rfl (by omega)
    have t56 : (top + 18446744073709551560#64).toNat = top.toNat - 56 :=
      Runtime.CloneT.toNat_add_neg (c := 18446744073709551560#64) (k := 56) rfl (by omega)
    have hF1 := hF0.trans hret1_14 (by rw [t64]; omega) fun b hb => Or.inl (by
      change InRange (top + 18446744073709551560#64) tryAllocBytes b at hb
      unfold InRange tryAllocBytes at hb; rw [t56] at hb; omega)
    have hsl1 : Slots m1 top ret regs := slots_keep (by omega)
      (fun a h1 h2 => keep1_1 a (BitVec.le_def.2 (by rw [t64]; omega)) fun hb => by
        change InRange (top + 18446744073709551560#64) tryAllocBytes a at hb
        unfold InRange tryAllocBytes at hb; rw [t56] at hb; omega) hsl0
    obtain ⟨hn8, hok⟩ := hret1_16 hc_1
    rw [show (8#64 : Word).toNat = 8 from rfl, cap_slot, ptr_slot] at hok
    rw [show (8#64 : Word).toNat = 8 from rfl] at hn8
    have hge := hpre_13.next_ge
    have hcap : m1.getMem (top + 18446744073709551568#64) = regs .x12 := by
      rcases hok with ⟨h0, h1⟩ | ⟨-, h1, -⟩
      · rw [h1]; exact (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega) : (0#64 : Word) = regs .x12)
      · exact h1
    have hbuf : (regs .x12).toNat = 0 ∨ (0x10000000 ≤ (m1.getMem (top + 18446744073709551576#64)).toNat ∧
        (env.next m).toNat ≤ (m1.getMem (top + 18446744073709551576#64)).toNat ∧
        (m1.getMem (top + 18446744073709551576#64)).toNat + 8 * (regs .x12).toNat ≤ (env.next m1).toNat ∧
        (m1.getMem (top + 18446744073709551576#64)).toNat % 8 = 0) := by
      rcases hok with ⟨h0, -⟩ | ⟨-, -, hfr, h8⟩
      · exact .inl (by omega)
      · unfold Env.Fresh at hfr; rw [hn0] at hfr; exact .inr ⟨by omega, hfr.1, by omega, h8⟩
    have hc1 := hret1_19.trans hc0
    have hO := outerB (P := m1.getMem (top + 18446744073709551576#64)) hp hL hnP hpb hk hstop hpre_3 hpre_5
      hpre_13 hpre_12 hpre_10 ⟨hpre_6, hpre_7⟩ hpre_8 hpre_9 hn8
    have hmid := mid hp hL hlim hpre_13 hpre_12 hO
    have hmax := maxLoop hp hL hpre_5 hpre_13 hpre_10 hmid
    have hI66 : ∀ R, R .x2 = top + 18446744073709551552#64 → R .x19 = regs .x19 → R .x20 = regs .x20 →
        R .x21 = regs .x21 → R .x22 = regs .x22 → R .x23 = regs .x23 → R .x24 = regs .x24 → R .x25 = regs .x25 →
        R .x26 = regs .x26 → R .x27 = regs .x27 → R .x8 = regs .x12 → R .x9 = regs .x10 →
        R .x10 = regs .x12 → R .x18 = regs .x11 → R .x13 = regs .x12 <<< 3 →
        Inv66 env m top ret (m1.getMem (top + 18446744073709551576#64)) regs R m1 :=
      fun R h2 h19 h20 h21 h22 h23 h24 h25 h26 h27 h8 h9 h10 h18 h13 =>
        ⟨⟨⟨h2, h19, h20, h21, h22, h23, h24, h25, h26, h27, hsl1, hF1, hret1_15, hc1⟩, h8, h9, h10, h18, hbuf⟩,
            rfl, h13⟩
  · exact hmid _ _ (hI66 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcap rfl rfl)
  all_goals
    have hn0 : (regs .x12).toNat ≠ 0 := by
      first | exact fun h => hc_2 (BitVec.eq_of_toNat_eq h) | exact fun h => hc (BitVec.eq_of_toNat_eq h)
    obtain ⟨a1, a2, a3⟩ : 0x10000000 ≤ (regs .x11).toNat ∧
        (regs .x11).toNat + 8 * (regs .x12).toNat ≤ (env.next m).toNat ∧ (regs .x11).toNat % 8 = 0 := by
      rcases hpre_10 with h | ⟨h1, h2, h3⟩
      · exact absurd h hn0
      · unfold Env.Live at h2; exact ⟨h1, by omega, h3⟩
  · exact (elem_ok (j := 0) a1 a2 a3 hpre_5 hpre_13.heapEnd_le (by omega) (Nat.pos_of_ne_zero hn0)).1
  · exact (elem_ok (j := 0) a1 a2 a3 hpre_5 hpre_13.heapEnd_le (by omega) (Nat.pos_of_ne_zero hn0)).2
  · exact hmid _ _ (hI66 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcap rfl rfl)
  · have hn1 : (regs .x12).toNat ≠ 1 := fun h => hc (BitVec.eq_of_toNat_eq h)
    refine hmax ((regs .x12).toNat - 2) _ _
      ⟨hI66 _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hcap rfl rfl, rfl, 0, by omega, ?_⟩
    simp only [Tactic.rf]; rw [toNat_add_ofNat (by omega)]

/-- `PreB` at the heap end `hE = NEXT + 8 n + 7`: the result's slot `Owned`, so `Placed`; `BufT` reads `NEXT`
    only. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + soBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨ho, hw, ha, hb⟩, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  refine ⟨⟨ho, Multilinear.OwnSliceB.inWin_lower hw ho hlim hn hge, ha, hb⟩, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **`stack_offsets`' heap use**: `NEXT` at most `8 n + 7` bytes higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => ClonePostT env 8 regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + soBudget regs m) (Spec.Whir.SretOut 32) :=
  HoldsT.within (Pre := PreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Multilinear.StackOffsetsB

/-- info: 'Rv64mc.Proof.Multilinear.StackOffsetsB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.StackOffsetsB.total
