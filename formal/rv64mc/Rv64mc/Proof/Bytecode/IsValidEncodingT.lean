/-
  Rv64mc.Proof.Bytecode.IsValidEncodingT

  `is_valid_encoding_of_a_leanisa_program` is total (`total`): it returns `Model.validEncodingRust`'s verdict (the
  partial contract's postcondition, `IsValidEncoding.Post`), writing nothing of its caller's, or the run ends with the
  guest's abort (`AbortStop`) where a bounds check fails. Safety and termination are proved alone (`safe`, with
  `Post := True`), then `HoldsT.of_holds_post` combines it with the partial proof (`Proof/Bytecode/IsValidEncoding`,
  the hypothesis `hpart`).

  The precondition adds to the partial one (`WordsAt`, `Live`) that the slice starts in the input and heap window,
  8-byte aligned: its one caller, `Bytecode::new`, passes `main`'s `input.words(n)`, a slice of the input at
  `0x10000000`. The loop over the instructions is `loopS`, by induction on the instructions left; its invariant
  `InvS` is the partial proof's `Inv` without the verdict so far, with the code map kept.

  ## Main definitions

  * `PreT`, `specT`, `InvS`

  ## Main results

  * `slot_toNat`, `loopS`, `safe`, `total`
-/

import Rv64mc.Proof.Bytecode.IsValidEncoding
import Rv64mc.Proof.Runtime.HaltT
import Rv64mc.Core.AbortStop
import Rv64mc.Core.HoldsTOfHolds
import Rv64mc.Tactic.SymT

namespace Rv64mc.Proof.Bytecode.IsValidEncodingT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Bytecode.IsValidEncoding
open Rv64mc.Proof.Bytecode.IsValidEncoding
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Gen.Verifier.Bytecode.IsValidEncodingOfALeanisaProgram (Link tmpl)

/-- The total precondition: the partial one, and the slice from the input and heap window's start, 8-byte aligned. -/
def PreT (env : Env) (ws : List Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  Pre env ws regs m ∧ 0x10000000 ≤ (regs .x10).toNat ∧ (regs .x10).toNat % 8 = 0

/-- **The total contract of `is_valid_encoding_of_a_leanisa_program`**: the partial contract's verdict, writing
    nothing of the caller's, or the guest's abort. -/
def specT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws, HoldsT env p i need (PreT env ws) (Post ws) (Stop := AbortStop)

/-- Word `j` of slot `s`, as a number. -/
theorem slot_toNat {x : Word} {N s j : Nat} (h : x.toNat + 8 * (16 * N) < 2 ^ 64) (hs : s < 16) (hj : j < N) :
    (slotBase x N s + BitVec.ofNat 64 (8 * j)).toNat = x.toNat + 8 * (s * N + j) := by
  have : s * N + j < 16 * N := by
    have := Nat.mul_le_mul_right N (show s + 1 ≤ 16 by omega); rw [Nat.succ_mul] at this; omega
  unfold slotBase
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- The loop's invariant at its head after `j` instructions: the partial proof's `Inv` without the verdict so far,
    with the code map kept. -/
def InvS (env : Env) (ws : List Word) (N : Nat) (ret top : Word) (regs : Reg → Word) (m : MachineState) (j : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 0xffffffffffffff60#64 ∧ R .x10 = regs .x10 ∧
    R .x20 = slotBase (regs .x10) N 1 ∧ R .x21 = slotBase (regs .x10) N 2 ∧ R .x22 = slotBase (regs .x10) N 3 ∧
    R .x1 = slotBase (regs .x10) N 12 ∧ R .x12 = slotBase (regs .x10) N 13 ∧
    R .x15 = slotBase (regs .x10) N 14 ∧ R .x27 = slotBase (regs .x10) N 15 ∧
    R .x29 = BitVec.ofNat 64 (8 * N) ∧ R .x30 = BitVec.ofNat 64 (8 * j) ∧
    env.Frame top Tactic.F m M ∧ M.code = m.code ∧
    ∀ a, top + 0xffffffffffffff60#64 ≤ a → M.getMem a = (stores m ret top regs ws.length N).getMem a

/-- The window facts of every slot's word `j`, for the executor's `omega`. -/
theorem slot0_toNat {x : Word} {N j : Nat} (h : x.toNat + 8 * (16 * N) < 2 ^ 64) (hj : j < N) :
    (x + BitVec.ofNat 64 (8 * j)).toNat = x.toNat + 8 * j := by
  have := slot_toNat (s := 0) h (by omega) hj
  simpa [slotBase] using this

set_option hygiene false in
/-- One pass of the body, from the head to the back edge, with every slot's word `j` as a number. -/
local macro "body_s" : tactic => `(tactic| (
  intro j R M hj hinv
  have hjN : j < N := by omega
  have w0 := slot0_toNat hx hjN
  have w1 := slot_toNat (s := 1) hx (by omega) hjN
  have w2 := slot_toNat (s := 2) hx (by omega) hjN
  have w3 := slot_toNat (s := 3) hx (by omega) hjN
  have w7 := slot_toNat (s := 7) hx (by omega) hjN
  have w8 := slot_toNat (s := 8) hx (by omega) hjN
  have w9 := slot_toNat (s := 9) hx (by omega) hjN
  have w10 := slot_toNat (s := 10) hx (by omega) hjN
  have w11 := slot_toNat (s := 11) hx (by omega) hjN
  have w12 := slot_toNat (s := 12) hx (by omega) hjN
  have w13 := slot_toNat (s := 13) hx (by omega) hjN
  have w14 := slot_toNat (s := 14) hx (by omega) hjN
  have w15 := slot_toNat (s := 15) hx (by omega) hjN
  unfold InvS stores at hinv
  rv_introT hinv
  rv_symT hp through [434] with [hL] using [hpb]))

-- The body's paths through the unrolled zero tests of slots `7` to `15` exceed the default budget.
set_option maxHeartbeats 400000 in
/-- **The loop is safe**, from its head with `k + 1` instructions to go. -/
theorem loopS (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (ws : List Word) (N : Nat)
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need needP : Nat} (hnP : 160 + needP ≤ need)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) (hsp16 : top.toNat % 16 = 0)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hst : env.Static m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hW : Windows env top m) (hw : WordsAt m (regs .x10) ws)
    (hl : env.Live m (regs .x10) (8 * ws.length)) (hx1 : 0x10000000 ≤ (regs .x10).toNat)
    (hx8 : (regs .x10).toNat % 8 = 0) (hLN : ws.length = 16 * N) :
    ∀ k j R M, j + k + 1 = N → InvS env ws N ret top regs m j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 170, ret, top⟩ :: rest, R, M⟩ := by
  have h8N : 8 * N < 2 ^ 64 := by have := hw.1; omega
  have hx : (regs .x10).toNat + 8 * (16 * N) < 2 ^ 64 := by have := hw.1; omega
  have hlay := env.layout
  have hW1 := hW.heapEnd_le
  intro k
  induction k with
  | zero =>
    body_s
    all_goals exact absurd ((exit_iff h8N hjN).2 (by omega)) hc
  | succ k ih =>
    body_s
    all_goals
      apply ih (j + 1) _ _ (by omega)
      rv_closeT
      all_goals first | exact step_off j | assumption

/-- A pointer the entry computes is its slot's. -/
local macro "addr_tac" : tactic => `(tactic| (
  unfold slotBase; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  omega))

/-- **`is_valid_encoding_of_a_leanisa_program` is safe and terminates.** -/
theorem safe (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needP : Nat} (hnP : 160 + needP ≤ need) (hpb : Aborts env p L.panicBoundsCheck.idx needP) (ws : List Word) :
    HoldsT env p i need (PreT env ws) (fun _ _ _ _ => True) (Stop := AbortStop) := by
  rv_autoT hp with [hL] using [hpb]
  all_goals have hL64 : ws.length < 2 ^ 61 := by have := hpre_7.1; omega
  all_goals simp only [shr4 (show ws.length < 2 ^ 64 by omega)] at *
  all_goals have hpow := (pow2_iff (by omega)).1 hc_1
  all_goals obtain ⟨h16, hb⟩ := (shape_iff (by omega)).1 hc_2
  all_goals have hLN : ws.length = 16 * (ws.length / 16) := by omega
  all_goals have hN0 : 0 < ws.length / 16 := by obtain ⟨k, hk⟩ := hpow; have := Nat.one_le_two_pow (n := k); omega
  all_goals have h2 := two_lt hLN hN0 hL64
  all_goals have h3 := three_lt hLN hN0 hL64
  rotate_left
  · exact absurd h3 (BitVec.not_lt.2 hc)
  · exact absurd h2 (BitVec.not_lt.2 hc_3)
  · exact absurd h2 (BitVec.not_lt.2 hc_3)
  refine loopS env p i L ws (ws.length / 16) hp hL hnP hpb hstop hk hpre_11 hpre_3 hpre_4 hpre_5 hpre_12 hpre_7
    hpre_8 hpre_9 hpre_10 hLN (ws.length / 16 - 1) 0 _ _ (by omega) ?_
  have e7 : regs .x10 - BitVec.ofNat 64 (ws.length / 16) <<< 3 + BitVec.ofNat 64 (ws.length / 16) <<< 6 =
      slotBase (regs .x10) (ws.length / 16) 7 := by addr_tac
  have e8 : regs .x10 + BitVec.ofNat 64 (ws.length / 16) <<< 6 = slotBase (regs .x10) (ws.length / 16) 8 := by
    addr_tac
  have e9 : regs .x10 + BitVec.ofNat 64 (ws.length / 16) <<< 3 + BitVec.ofNat 64 (ws.length / 16) <<< 6 =
      slotBase (regs .x10) (ws.length / 16) 9 := by addr_tac
  have e10 : regs .x10 + BitVec.ofNat 64 (ws.length / 16) <<< 4 + BitVec.ofNat 64 (ws.length / 16) <<< 6 =
      slotBase (regs .x10) (ws.length / 16) 10 := by addr_tac
  have e11 : regs .x10 + BitVec.ofNat 64 (ws.length / 16) * 88#64 = slotBase (regs .x10) (ws.length / 16) 11 := by
    addr_tac
  rv_closeT
  all_goals first
    | addr_tac
    | (apply BitVec.eq_of_toNat_eq
       simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
       omega)
    | simp only [MachineState.code_setMem]
    | (intro a _; rw [e7, e8, e9, e10, e11]; rfl)

/-- **`is_valid_encoding_of_a_leanisa_program` is total**, with the partial contract's verdict, at its stack
    (`IsValidEncoding.need`). -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {needP : Nat} (hnP : 160 + needP ≤ Spec.Bytecode.IsValidEncoding.need)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    (hpart : spec env p i) : specT env p i Spec.Bytecode.IsValidEncoding.need :=
  fun ws => (safe env p i L hp hL hnP hpb ws).of_holds_post (hpart ws) fun _ _ h => h.1

end Rv64mc.Proof.Bytecode.IsValidEncodingT

/-- info: 'Rv64mc.Proof.Bytecode.IsValidEncodingT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bytecode.IsValidEncodingT.total
