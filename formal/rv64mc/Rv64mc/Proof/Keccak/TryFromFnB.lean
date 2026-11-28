/-
  Rv64mc.Proof.Keccak.TryFromFnB

  `core::array::try_from_fn` building `verify_layer`'s 25 lane weights never aborts on a slice `eq_lane` of at least
  `25` elements (`SpecB`): each lane `l < 25` and its two shifted lanes in the same row of five (`5 (l / 5) +
  (l + 4) % 5` and `5 (l / 5) + (l + 1) % 5`, which the code computes from a second counter `x21` and a multiply-high
  by the magic word `0x3333333333333334`, `x / 5` for small `x`) are below `25` (`shift_lt`), so no bounds check
  fails. It allocates nothing (budget `0`).

  The proof is `TryFromFnT.total`'s, the loop's invariant extended by the second counter equal to the lane and the
  magic word kept in `x23` (`LInvB`, `BInvB`): `bodyB` is `TryFromFnT.body` carrying them, `loopB` is
  `TryFromFnT.loop` with the three bounds checks refuted; the copy and the return (`tail`) are reused.

  ## Main definitions

  * `PreB`, `SpecB`, `LInvB`, `BInvB`

  ## Main results

  * `shift_lt`, `bodyB`, `loopB`, `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Keccak.TryFromFnT
import Rv64mc.Proof.Runtime.WinB

namespace Rv64mc.Proof.Keccak.TryFromFnB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Runtime.FromElemT (data0)
open Rv64mc.Proof.Keccak.TryFromFnT
open Rv64mc.Gen.Core.Array.TryFromFnNeverShortCircuHc949fc7d (Link tmpl d_c8_e5d50e4a_words)

/-- The precondition with no abort: `PreT`, a slice of at least `25` elements, allocated before the entry or on the
    stack (`Placed`, for `HoldsT.within`). -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ 25 ≤ (regs .x12).toNat ∧ Placed env m (regs .x11) (16 * (regs .x12).toNat)

/-- **`try_from_fn` for `verify_layer`'s lane weights with no abort.** -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (fun _ _ _ _ => True) OutT

/-- `LInv`, the second counter `x21` equal to the lane `x22`, the magic word in `x23`. -/
def LInvB (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  LInv env m top ret regs k R M ∧ R .x21 = R .x22 ∧ R .x23 = 0x3333333333333334#64

/-- `BInv`, the second counter `x21` equal to the lane `x22`, the magic word in `x23`. -/
def BInvB (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  BInv env m top ret regs k R M ∧ R .x21 = R .x22 ∧ R .x23 = 0x3333333333333334#64

/-- The lane's residue modulo `5` as the code computes it, `w - q - 4 q` for `q` the multiply-high by the magic
    word. -/
abbrev resid (w : Word) : Word :=
  w - BinOp.mulhu.eval w 3689348814741910324#64 - BinOp.mulhu.eval w 3689348814741910324#64 <<< 2

/-- Minus the second counter's residue modulo `5` as the code computes it, from its low byte. -/
abbrev negResid (w : Word) : Word :=
  BinOp.mulhu.eval (w &&& 255#64) 3689348814741910324#64 <<< 2 +
    (BinOp.mulhu.eval (w &&& 255#64) 3689348814741910324#64 - (w &&& 255#64))

/-- **The shifted lanes are below `25`**, for a lane `w < 25` (the counters equal): the lane before in its row,
    `w - 1` where the residue is nonzero and `w + 4 - r` where it is zero, and the lane after, `w + 3` or `w - 2`. -/
theorem shift_lt {w : Word} (hw : w.toNat < 25) :
    (¬resid w = 0#64 → (resid w + 18446744073709551615#64 + w + negResid w).toNat < 25) ∧
      (resid w = 0#64 → (w + 4#64 + negResid w).toNat < 25) ∧
      (resid w < 2#64 → (w + 3#64).toNat < 25) ∧
      (2#64 ≤ resid w → (w + 18446744073709551614#64).toNat < 25) := by
  obtain ⟨l, hl, rfl⟩ : ∃ l, l < 25 ∧ w = BitVec.ofNat 64 l := ⟨w.toNat, hw, by simp⟩
  revert l
  decide +kernel

/-- A bounds check `n ≤ x` fails for `x < 25 ≤ n`. -/
theorem le_lt {n x : Word} (hn : 25 ≤ n.toNat) (hx : x.toNat < 25) (h : n ≤ x) : False := by
  rw [BitVec.le_def] at h
  omega

set_option hygiene false in
/-- A bounds check's failure on a shifted lane: not reached, by the case `f` of `shift_lt` on the branch fact `h`. -/
local macro "shift_ok " f:term:max h:ident : tactic => `(tactic| (
  have h22 : (R .x22).toNat < 25 := by rw [← hk1]; exact Nat.lt_add_of_pos_right (Nat.succ_pos k)
  try rw [h21] at hc
  try rw [h23] at hc
  rw [h23] at $h:ident
  exact le_lt h25 ($f (shift_lt h22) $h) hc))

-- the loop body with the shifted-lane bounds closed per lane needs more than `TryFromFnT.body`'s limit
set_option maxHeartbeats 500000 in
set_option rv_sym.heap true in
/-- **One lane with the second counter**: `TryFromFnT.body`, `x21 = x22` and the magic word in `x23` carried. -/
theorem bodyB {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needC : Nat} (hn : 544 ≤ need) (hnM : 544 + needM ≤ need) (hnC : 544 + needC ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM) (hcp : MemcpySpecT env p L.memcpy.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hown : env.Owned m top (regs .x10) 400) (hwin : InWin env (regs .x10) 400) (hal : (regs .x10).toNat % 8 = 0)
    (hsl : SliceT env (regs .x11) (regs .x12).toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {k : Nat} (ih : ∀ R M, 0 < k → LInvB env m top ret regs (k - 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 50, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, BInvB env m top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 98, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hI, hX⟩
  have hlay := env.layout
  obtain ⟨-, -, hk1, hlt, hx24, hx25, hj1, hj2, -, -, -, -, -, hF, -, -⟩ := id hI
  have hc1 := cur_ok hW hsl hlt hx25
  rv_introT hI
  simp only [saved] at hI_13
  rv_symT hp stop [50, 164] with [hL] using [hmul]
  · rw [hI_10]; exact (elem_ok hW hsl hj1).1.1
  · rw [hI_10]; exact (elem_ok hW hsl hj1).1.2
  · rw [hI_10]; exact (elem_ok hW hsl hj1).2.1
  · rw [hI_10]; exact (elem_ok hW hsl hj1).2.2
  · rw [hI_10]; exact (elem_ok hW hsl hj2).1.1
  · rw [hI_10]; exact (elem_ok hW hsl hj2).1.2
  · rw [hI_10]; exact (elem_ok hW hsl hj2).2.1
  · rw [hI_10]; exact (elem_ok hW hsl hj2).2.2
  · have hi1 : (R .x22 + 1#64).toNat = (R .x22).toNat + 1 := toNat_add_ofNat (by omega)
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 => hc (BitVec.eq_of_toNat_eq (by
      rw [hi1]; subst h0; simp only [BitVec.toNat_ofNat]; omega))
    clear hc
    refine ih _ _ hk0 ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?g21, ?g23⟩
    case g21 => simp only [Tactic.rf, hX.1]
    case g23 => simp only [Tactic.rf, hX.2]
    all_goals try simp only [Tactic.rf]
    all_goals try rv_closeT
    · exact (step_ok (by omega) hI_5 (by omega) hI_14 hret1_14 hret2_14 keep1_1 keep2_1 hI_13).2
    · exact (step_ok (by omega) hI_5 (by omega) hI_14 hret1_14 hret2_14 keep1_1 keep2_1 hI_13).1
  · clear hX
    refine tail hp hL hn hnC hcp hk hstk hnx hown hwin hal hW h16 _ _ ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try simp only [Tactic.rf]
    all_goals try rv_closeT
    · exact (step_ok (by omega) hI_5 (by omega) hI_14 hret1_14 hret2_14 keep1_1 keep2_1 hI_13).2
    · exact (step_ok (by omega) hI_5 (by omega) hI_14 hret1_14 hret2_14 keep1_1 keep2_1 hI_13).1

set_option rv_sym.heap true in
/-- **The loop with no stop**: `TryFromFnT.loop`, its three bounds checks passing (`shift_lt`) on a slice of at
    least `25` elements. -/
theorem loopB {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needP needC : Nat} (hn : 544 ≤ need) (hnM : 544 + needM ≤ need)
    (hnP : 544 + needP ≤ need) (hnC : 544 + needC ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    (hcp : MemcpySpecT env p L.memcpy.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩) (h25 : 25 ≤ (regs .x12).toNat)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hown : env.Owned m top (regs .x10) 400) (hwin : InWin env (regs .x10) 400) (hal : (regs .x10).toNat % 8 = 0)
    (hsl : SliceT env (regs .x11) (regs .x12).toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0) :
    ∀ k R M, LInvB env m top ret regs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 50, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInvB env m top ret regs) fun k R M hB ih => ?_
  obtain ⟨hI, h21, h23⟩ := hB
  have hlay := env.layout
  obtain ⟨-, -, hk1, hle, hx24, hx25, -, -, -, -, hK, hF, hS, hcode⟩ := id hI
  rv_introT hI
  simp only [saved] at hI_11
  rv_symT hp stop [98] with [hL] using [hpb]
  -- the shifted lanes' bounds checks, in the order the residue's branches leave them
  on_goal 1 => shift_ok (·.1) hc_2
  on_goal 1 => shift_ok (·.2.2.1) hc_4
  on_goal 2 => shift_ok (·.2.2.2) hc_4
  on_goal 3 => shift_ok (·.2.1) hc_2
  on_goal 3 => shift_ok (·.2.2.1) hc_4
  all_goals
    have hlt : (R .x22).toNat < (regs .x12).toNat :=
      Nat.lt_of_le_of_ne hle fun h => hc_1 (BitVec.eq_of_toNat_eq h.symm)
    refine bodyB hp hL hn hnM hnC hmul hcp hk hstk hnx hown hwin hal hsl hW h16
      (fun R' M' hk0 hI' => ih (k - 1) R' M' (by omega) hI') _ _
      ⟨⟨?_, ?_, ?_, hlt, ?_, hx25 hlt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    all_goals try simp only [Tactic.rf]
    all_goals first | exact h21 | exact h23 | rv_closeT

set_option rv_sym.heap true in
/-- **`try_from_fn` for `verify_layer`'s lane weights with no abort**, with its 544-byte frame beyond its callees'
    stack. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hdata : DataRef.InData env [(L.d_c8_e5d50e4a, d_c8_e5d50e4a_words)])
    {need needM needP needC : Nat} (hnM : 544 + needM ≤ need) (hnP : 544 + needP ≤ need)
    (hnC : 544 + needC ≤ need) (hmul : Field.EMulT.specT env p L.mul.idx needM)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP) (hcp : MemcpySpecT env p L.memcpy.idx needC) :
    SpecB env p i need := by
  have hw := hdata.words (List.mem_singleton_self _)
  rv_autoT hp stop [50] with [hL, hw] using [hmul, hpb, hcp]
  · exact (data0 hpre_14 hdata Nat.one_pos).1
  · exact (data0 hpre_14 hdata Nat.one_pos).2
  refine loopB hp hL (by omega) hnM hnP hnC hmul hpb hcp hk hstop hpre_11 hpre_3 hpre_5
    ⟨by rw [← hpre_2]; exact hpre_6, hpre_7⟩ hpre_8 hpre_9 hpre_10 hpre_14 hpre_13 24 _ _
    ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals try simp only [Tactic.rf]
  all_goals try rv_closeT
  · rw [Multilinear.slot_toNat (k := 496) (by decide) (by omega) (by decide), BitVec.toNat_ofNat]; omega
  · intro a ha
    have hat := BitVec.le_def.1 ha
    rw [Multilinear.slot_toNat (k := 104) (by decide) (by omega) (by decide)] at hat
    have hne : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → 104 < k → k ≤ 544 → a ≠ top + c :=
      fun c k hc hk1 hk2 e => by rw [e, Runtime.CloneT.toNat_add_neg hc (by omega)] at hat; omega
    rw [MachineState.getMem_setMem_ne (hne _ 528 rfl (by omega) (by omega)),
      MachineState.getMem_setMem_ne (hne _ 536 rfl (by omega) (by omega)),
      MachineState.getMem_setMem_ne (hne _ 520 rfl (by omega) (by omega)),
      MachineState.getMem_setMem_ne (hne _ 512 rfl (by omega) (by omega))]
    rfl

/-- `PreB` at any heap end at or above `NEXT`: `sret` `Owned` (below `NEXT` or above the stack pointer) and the
    slice `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + 0 = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨ho, hw, ha, hsl⟩, h25, hpl⟩, -⟩, -⟩ := h
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  refine ⟨⟨ho, Runtime.WinB.InWin.lower hw ?_ hn hge, ha, ?_⟩, h25, hpl⟩
  · rcases ho.1 with h1 | h1
    · exact .inl h1
    · rw [ht] at h1
      exact .inr (show env.stackLimit.toNat ≤ (regs .x10).toNat by omega)
  · rcases hsl with h0 | ⟨hw', ha'⟩
    · exact .inl h0
    · exact .inr ⟨Runtime.WinB.InWin.lower hw' hpl hn hge, ha'⟩

/-- **`try_from_fn`'s heap use**: `NEXT` kept (`HoldsT.within` with budget `0`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env) (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) OutT :=
  HoldsT.within (Pre := PreB) (B := fun _ _ => 0) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Keccak.TryFromFnB

/-- info: 'Rv64mc.Proof.Keccak.TryFromFnB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.TryFromFnB.total
