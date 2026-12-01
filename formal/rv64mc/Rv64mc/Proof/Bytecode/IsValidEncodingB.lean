/-
  Rv64mc.Proof.Bytecode.IsValidEncodingB

  `is_valid_encoding_of_a_leanisa_program` never aborts (`total`): `IsValidEncodingT.safe` with no stopping set,
  under the same precondition `IsValidEncodingT.PreT`. Its one panic site, a bounds check on a slot's word, is
  reached only after the shape checks passed (`n` a power of two, the length `16 n`), so every index is below the
  length. The proof is `IsValidEncodingT`'s, with the abort branches closed from the loop's facts. It does not
  allocate, and its precondition does not read the heap's end (`preB_lower`).

  ## Main definitions

  * `specB`

  ## Main results

  * `loopB`, `total`, `preB_lower`
-/

import Rv64mc.Proof.Bytecode.IsValidEncodingT
import Rv64mc.Core.HoldsB

namespace Rv64mc.Proof.Bytecode.IsValidEncodingB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Bytecode.IsValidEncoding
open Rv64mc.Proof.Bytecode.IsValidEncoding
open Rv64mc.Proof.Bytecode.IsValidEncodingT
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Gen.Verifier.Bytecode.IsValidEncodingOfALeanisaProgram (Link tmpl)

/-- **The contract with no abort**: it returns, writing nothing of the caller's. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws, HoldsT env p i need (PreT env ws) (fun _ _ _ _ => True)

/-- The loop's invariant with no abort: `InvS`, and the registers the bounds checks read, the length `16 N` and the
    indices of word `j` in slots `7` to `15` (`s N + j`) and the words left in slots `0` to `2`. -/
def InvB (env : Env) (ws : List Word) (N : Nat) (ret top : Word) (regs : Reg → Word) (m : MachineState) (j : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  InvS env ws N ret top regs m j R M ∧ R .x11 = BitVec.ofNat 64 (16 * N) ∧ R .x26 = BitVec.ofNat 64 (128 * N) ∧
    R .x9 = BitVec.ofNat 64 (15 * N - j) ∧ R .x18 = BitVec.ofNat 64 (14 * N - j) ∧
    R .x19 = BitVec.ofNat 64 (13 * N - j) ∧ R .x13 = BitVec.ofNat 64 (7 * N + j) ∧
    R .x7 = BitVec.ofNat 64 (8 * N + j) ∧ R .x14 = BitVec.ofNat 64 (9 * N + j) ∧
    R .x31 = BitVec.ofNat 64 (10 * N + j) ∧ R .x8 = BitVec.ofNat 64 (11 * N + j) ∧
    R .x16 = BitVec.ofNat 64 (12 * N + j) ∧ R .x17 = BitVec.ofNat 64 (13 * N + j) ∧
    R .x5 = BitVec.ofNat 64 (14 * N + j) ∧ R .x6 = BitVec.ofNat 64 (15 * N + j)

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
  unfold InvB InvS stores at hinv
  rv_introT hinv
  rv_symT hp through [434] with [hL] using [hpb]))

theorem sub_ofNat {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show a - b < 2 ^ 64 by omega),
    show 2 ^ 64 - b + a = (a - b) + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem dec_ofNat {a : Nat} (h1 : 1 ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a + 18446744073709551615#64 = BitVec.ofNat 64 (a - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    show a + 0xffffffffffffffff % 2 ^ 64 = (a - 1) + 2 ^ 64 by omega, Nat.add_mod_right]

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) :
    a = b := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem ofNat_le {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : BitVec.ofNat 64 a ≤ BitVec.ofNat 64 b) :
    a ≤ b := by
  have := BitVec.le_def.1 h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem shl_ofNat {a k : Nat} (h : a * 2 ^ k < 2 ^ 64) : BitVec.ofNat 64 a <<< k = BitVec.ofNat 64 (a * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (a := a) (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right a (Nat.two_pow_pos k)) h)]

theorem mul_ofNat (a b : Nat) : BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [← Nat.mul_mod]

theorem ofNat_add_ofNat (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [← Nat.add_mod]

/-- A register the entry computes from the length is the invariant's. -/
local macro "num_entry" : tactic => `(tactic| (
  repeat (first
    | rw [shl_ofNat (by omega)]
    | rw [mul_ofNat]
    | rw [ofNat_add_ofNat]
    | rw [sub_ofNat (by omega) (by omega)])
  congr 1; omega))

set_option hygiene false in
/-- An abort's branch condition is false: an index below the length, a count of words left not zero. -/
local macro "ab_close" : tactic => `(tactic| (guard_target = False; first
  | exact absurd (ofNat_inj (by omega) (by omega) hc) (by omega)
  | exact absurd (ofNat_le (by omega) (by omega) hc) (by omega)))

/-- A register the back edge steps is the invariant's at the next word. -/
local macro "num_close" : tactic => `(tactic| (first
  | exact (ofNat_add_ofNat _ _).trans (congrArg _ (by omega))
  | exact (dec_ofNat (by omega) (by omega)).trans (congrArg _ (by omega))))

-- The body's paths through the unrolled zero tests of slots `7` to `15`, each with its bounds checks' closers, exceed
-- the default budget.
set_option maxHeartbeats 800000 in
/-- **The loop is safe**, from its head with `k + 1` instructions to go. -/
theorem loopB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (ws : List Word) (N : Nat)
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {need needP : Nat} (hnP : 160 + needP ≤ need)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) (hsp16 : top.toNat % 16 = 0)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hst : env.Static m)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hW : Windows env top m) (hw : WordsAt m (regs .x10) ws)
    (hl : env.Live m (regs .x10) (8 * ws.length)) (hx1 : 0x10000000 ≤ (regs .x10).toNat)
    (hx8 : (regs .x10).toNat % 8 = 0) (hLN : ws.length = 16 * N) :
    ∀ k j R M, j + k + 1 = N → InvB env ws N ret top regs m j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 170, ret, top⟩ :: rest, R, M⟩ := by
  have h8N : 8 * N < 2 ^ 64 := by have := hw.1; omega
  have hx : (regs .x10).toNat + 8 * (16 * N) < 2 ^ 64 := by have := hw.1; omega
  have hlay := env.layout
  have hW1 := hW.heapEnd_le
  intro k
  induction k with
  | zero =>
    body_s
    all_goals first | exact absurd ((exit_iff h8N hjN).2 (by omega)) hc | ab_close
  | succ k ih =>
    body_s
    all_goals first
      | ab_close
      | (apply ih (j + 1) _ _ (by omega)
         rv_closeT
         all_goals first | num_close | assumption)

/-- A pointer the entry computes is its slot's. -/
local macro "addr_tac" : tactic => `(tactic| (
  unfold slotBase; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  omega))

/-- **`is_valid_encoding_of_a_leanisa_program` never aborts.** -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needP : Nat} (hnP : 160 + needP ≤ need) (hpb : Aborts env p L.panicBoundsCheck.idx needP) (ws : List Word) :
    HoldsT env p i need (PreT env ws) (fun _ _ _ _ => True) := by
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
  refine loopB env p i L ws (ws.length / 16) hp hL hnP hpb hstop hk hpre_11 hpre_3 hpre_4 hpre_5 hpre_12 hpre_7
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
    | num_entry


/-- `PreT` reads `NEXT`, not the heap's end: it holds at every lower heap end. -/
theorem preB_lower {env : Env} {ws : List Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : PreT env ws regs m) : PreT (env.lowerHeap hE) ws regs m := h

end Rv64mc.Proof.Bytecode.IsValidEncodingB

/-- info: 'Rv64mc.Proof.Bytecode.IsValidEncodingB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bytecode.IsValidEncodingB.total
