/-
  Rv64mc.Proof.Keccak.OpenT.Loop

  The loops of `keccak::open`'s total proof (`OpenT`): the entry checks (`p182`, `p194`), the loop over the
  segments (`OInv`, `Total.loop` on the segments left), over the claim's lanes (`MInv`, on the weights left), over a
  lane's weights (`IInv`, on the weights of the lane left), and the final copy of the row into the result (`p326`,
  `p338`).

  ## Main definitions

  * `F326`, `S194`, `OInv`

  ## Main results

  * `p182`, `p194`
-/

import Rv64mc.Proof.Keccak.OpenT.Head

namespace Rv64mc.Proof.Keccak.OpenT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Field.ESumWinT (TabW)
open Rv64mc.Gen.Verifier.Keccak.Open (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- The state at the row's copy (instruction 163): the stack pointer, `BaseM`, `SW`, the slot's challenges at
    `sp + 0x20`. -/
def F326 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709550320#64 ∧ BaseM env ret top regs m M ∧ SW top regs M ∧
    VecT env M (top + 18446744073709550352#64) 16

/-- Before the loops (instruction 97): `S172`'s facts, the segment index `a0 = 0`, the count not `0`, the claim's
    weights' length at `sp + 0x58` not `0`. -/
def S194 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  S172 env ret top regs m R M ∧ R .x10 = 0#64 ∧ regs .x16 ≠ 0#64 ∧
    M.getMem (top + 18446744073709550408#64) = m.getMem (regs .x14 + 64#64) ∧ m.getMem (regs .x14 + 64#64) ≠ 0#64

set_option rv_sym.heap true in
/-- The count and the claim's weights' length (instructions 91 to 96): either `0` to the copy (163), else on
    (97). -/
theorem p182 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, F326 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 326, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, S194 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 194, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S172 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 182, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, hK, hS, h1, h2, h3⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have h64 := claim_rdc hB hC (by omega) (c := 64#64) (by decide)
  obtain ⟨w64, a64⟩ := claim_dw hC hW (c := 64#64) (by decide) (by decide)
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hK (And.intro hS (And.intro h1 (And.intro h2 h3)))))
  clear hB hK hS h1 h2 h3
  rv_symT hp stop [326, 194] with [hlim]
  all_goals obtain ⟨hB, hK, hS, h1, h2, h3⟩ := hX.down
  · exact hfin _ _ ⟨rfl, hB, hS, h1⟩
  all_goals
    have hk : ∀ c : Word, c ≠ 18446744073709550408#64 →
        (M.setMem (top + 18446744073709550408#64) (M.getMem (regs .x14 + 64#64))).getMem (top + c) =
          M.getMem (top + c) := fun c h => Transcript.getMem_setMem_off h
    have hn2 : (env.next M).toNat ≤ (env.next (M.setMem (top + 18446744073709550408#64)
        (M.getMem (regs .x14 + 64#64)))).toNat := by
      simp (disch := first | exact hlim | decide) only [next_setMem_frame]; exact le_refl _
    have kv : ∀ {c : Word}, c ≠ 18446744073709550408#64 → c + 8#64 ≠ 18446744073709550408#64 →
        c + 16#64 ≠ 18446744073709550408#64 → VecT env M (top + c) 16 →
        VecT env (M.setMem (top + 18446744073709550408#64) (M.getMem (regs .x14 + 64#64))) (top + c) 16 :=
      fun h0 h8 h16 hv => vec_keep3 hv hn2 (hk _ h0) (by rw [BitVec.add_assoc]; exact hk _ h8)
        (by rw [BitVec.add_assoc]; exact hk _ h16)
  · exact hfin _ _ ⟨rfl, base_slot' hB hC.tO hlim hnx (by tn) (by tn), (hk _ (by decide)).trans hS,
      kv (by decide) (by decide) (by decide) h1⟩
  · exact hok _ _ ⟨⟨⟨rfl, rfl, rfl⟩, base_slot' hB hC.tO hlim hnx (by tn) (by tn),
      (hk _ (by decide)).trans hK, (hk _ (by decide)).trans hS, kv (by decide) (by decide) (by decide) h1,
      kv (by decide) (by decide) (by decide) h2, kv (by decide) (by decide) (by decide) h3⟩, rfl,
      fun h => hc_1 (by rw [hK]; exact h), by rw [MachineState.getMem_setMem_eq, h64], by rw [← h64]; exact hc⟩

/-- A vector's length times `16` below `2 ^ 63`. -/
theorem len16 {env : Env} {M : MachineState} {a : Word} (h : VecT env M a 16) :
    16 * (M.getMem (a + 16#64)).toNat < 2 ^ 63 := by
  have h2 := (Layout.FormReprT.vecT_buf h).2
  rw [Runtime.VecHdrT.vecLen_eq] at h2
  omega

/-- The loop over the segments at its head (instruction 105), segment `s`: the stack pointer, `s` below the count,
    the slots (`s4`, `s6`), the segments (`sp + 0x40`, `sp + 0x50`) and the claim's weights (`sp + 0x48`,
    `sp + 0x58`, not none, `16` times below `2 ^ 63`) `TabW`, `BaseM`, `CntW`, `SW`, the slot's challenges. -/
def OInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550320#64 ∧ R .x10 = s ∧ s.toNat < (regs .x16).toNat ∧
    s.toNat ≤ (M.getMem (top + 18446744073709550400#64)).toNat ∧ TabW env (R .x20) (R .x22) ∧
    TabW env (M.getMem (top + 18446744073709550384#64)) (M.getMem (top + 18446744073709550400#64)) ∧
    TabW env (M.getMem (top + 18446744073709550392#64)) (M.getMem (top + 18446744073709550408#64)) ∧
    M.getMem (top + 18446744073709550408#64) ≠ 0#64 ∧
    16 * (M.getMem (top + 18446744073709550408#64)).toNat < 2 ^ 63 ∧
    BaseM env ret top regs m M ∧ CntW top regs M ∧ SW top regs M ∧ VecT env M (top + 18446744073709550352#64) 16

set_option rv_sym.heap true in
/-- The loops' registers and frame words (instructions 97 to 104): the claim's weights' pointer, the segments' and
    the slots'. -/
theorem p194 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, OInv env ret top regs m 0#64 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 210, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S194 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 194, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hK, hS, h1, h2, h3⟩, h10, hcnt, h58, hw0⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have h56 := claim_rdc hB hC (by omega) (c := 56#64) (by decide)
  obtain ⟨w56, a56⟩ := claim_dw hC hW (c := 56#64) (by decide) (by decide)
  have hwt := tabW_of_vec hC.cC.2.2.2.2 hnx
  have hwl := len16 hC.cC.2.2.2.2
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hwt hwl
  have hsg := tabW_of_vec h2 hnM
  have hsl := tabW_of_vec h3 hnM
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsg hsl
  have hR' := And.intro hR h10
  rv_introT hR'
  have hX := PLift.up (And.intro hB (And.intro hK (And.intro hS (And.intro h1 (And.intro hwt (And.intro hsg
    (And.intro hsl h58)))))))
  clear hB hK hS h1 h2 h3 hwt hsg hsl h58
  rv_symT hp stop [210] with [hlim]
  obtain ⟨hB, hK, hS, h1, hwt, hsg, hsl, h58⟩ := hX.down
  have hk : ∀ c : Word, c ≠ 18446744073709550392#64 → c ≠ 18446744073709550384#64 →
      c ≠ 18446744073709550400#64 →
      (((M.setMem (top + 18446744073709550392#64) (M.getMem (regs .x14 + 56#64))).setMem
        (top + 18446744073709550384#64) (M.getMem (top + 18446744073709550448#64))).setMem
        (top + 18446744073709550400#64) (M.getMem (top + 18446744073709550456#64))).getMem (top + c) =
        M.getMem (top + c) := fun c h1 h2 h3 => by
    rw [Transcript.getMem_setMem_off h3, Transcript.getMem_setMem_off h2, Transcript.getMem_setMem_off h1]
  have hn3 : (env.next M).toNat ≤ (env.next (((M.setMem (top + 18446744073709550392#64)
      (M.getMem (regs .x14 + 56#64))).setMem (top + 18446744073709550384#64)
      (M.getMem (top + 18446744073709550448#64))).setMem (top + 18446744073709550400#64)
      (M.getMem (top + 18446744073709550456#64)))).toNat := by
    simp (disch := first | exact hlim | decide) only [next_setMem_frame]; exact le_refl _
  have e58 := hk 18446744073709550408#64 (by decide) (by decide) (by decide)
  have hpos : (0#64 : Word).toNat < (regs .x16).toNat := by
    have : (regs .x16).toNat ≠ 0 := fun h => hcnt (BitVec.eq_of_toNat_eq (by simpa using h))
    simp only [BitVec.toNat_ofNat]; omega
  refine hok _ _ ⟨rfl, rfl, hpos, by simp, hsl, ?_, ?_, by rw [e58, h58]; exact hw0,
    by rw [e58, h58]; exact hwl,
    base_slot' (a := top + 18446744073709550400#64) (v := M.getMem (top + 18446744073709550456#64))
      (base_slot' (a := top + 18446744073709550384#64) (v := M.getMem (top + 18446744073709550448#64))
        (base_slot' (a := top + 18446744073709550392#64) (v := M.getMem (regs .x14 + 56#64)) hB hC.tO hlim hnx
          (by tn) (by tn)) hC.tO hlim hnx (by tn) (by tn)) hC.tO hlim hnx (by tn) (by tn),
    (hk _ (by decide) (by decide) (by decide)).trans hK, (hk _ (by decide) (by decide) (by decide)).trans hS,
    vec_keep3 h1 hn3 (hk _ (by decide) (by decide) (by decide))
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hk _ (by decide) (by decide) (by decide))
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hk _ (by decide) (by decide) (by decide))⟩
  · simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    exact hsg
  · rw [e58, h58]
    simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    rw [h56]; exact hwt

/-- The segment's weight at `q`: both its doublewords in a window and aligned. -/
def ElW (q : Word) : Prop :=
  (inWindow q 8 = true ∧ q.toNat % 8 = 0) ∧ (inWindow (q + 8#64) 8 = true ∧ (q + 8#64).toNat % 8 = 0)

/-- What the inner loops keep of the frame: `BaseM`, `CntW`, `SW`, the slot's challenges, the segments and the
    claim's weights `TabW` (the weights not none, `16` times below `2 ^ 63`), the segment `s` below the count and
    the segments' length, `s + 1` at `sp + 0x70`. -/
def FrK (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word) (M : MachineState) : Prop :=
  s.toNat < (regs .x16).toNat ∧ s.toNat < (M.getMem (top + 18446744073709550400#64)).toNat ∧
    M.getMem (top + 18446744073709550432#64) = s + 1#64 ∧
    TabW env (M.getMem (top + 18446744073709550384#64)) (M.getMem (top + 18446744073709550400#64)) ∧
    TabW env (M.getMem (top + 18446744073709550392#64)) (M.getMem (top + 18446744073709550408#64)) ∧
    M.getMem (top + 18446744073709550408#64) ≠ 0#64 ∧
    16 * (M.getMem (top + 18446744073709550408#64)).toNat < 2 ^ 63 ∧
    BaseM env ret top regs m M ∧ CntW top regs M ∧ SW top regs M ∧ VecT env M (top + 18446744073709550352#64) 16

/-- The loop over the claim's lanes at its head (instruction 119), segment `s`, `r` weights left (not none): the
    stack pointer, the segment's weight's address `s3` (`ElW`), `s10 = r`, the weights' cursor `s11` at weight
    `len - r`, the slots `TabW`, `FrK`. -/
def MInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s r : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550320#64 ∧ ElW (R .x19) ∧ R .x26 = r ∧ r ≠ 0#64 ∧
    r.toNat ≤ (M.getMem (top + 18446744073709550408#64)).toNat ∧
    R .x27 = M.getMem (top + 18446744073709550392#64) +
      BitVec.ofNat 64 (16 * ((M.getMem (top + 18446744073709550408#64)).toNat - r.toNat)) ∧
    TabW env (R .x20) (R .x22) ∧ FrK env ret top regs m s M

set_option rv_sym.heap true in
/-- A segment's entry (instructions 105 to 118): its index against the segments' length (`panic_bounds_check`),
    `s + 1` into the frame, the segment's weight's address, the weights' cursor at their start. -/
theorem p210 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hnP : 1296 + needP ≤ need)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {s : Word}
    (hok : ∀ R M, MInv env ret top regs m s (M.getMem (top + 18446744073709550408#64)) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 238, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, OInv env ret top regs m s R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 210, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h10, hsc, hts, hsl, hsg, hwt, hw0, hwl, hB, hK, hS, h1⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have hR := And.intro h2 h10
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hK (And.intro hS (And.intro h1 (And.intro hsl (And.intro hts
    (And.intro hsg (And.intro hwt (And.intro hw0 hwl)))))))))
  clear hB hK hS h1 hsl hts hsg hwt hw0 hwl
  rv_symT hp stop [238] with [hL, hlim] using [hpb]
  obtain ⟨hB, hK, hS, h1, hsl, hts, hsg, hwt, hw0, hwl⟩ := hX.down
  have hlt : s.toNat < (M.getMem (top + 18446744073709550400#64)).toNat := by
    have : s.toNat ≠ (M.getMem (top + 18446744073709550400#64)).toNat := fun h => hc (BitVec.eq_of_toNat_eq h)
    omega
  have hk : ∀ c : Word, c ≠ 18446744073709550432#64 →
      (M.setMem (top + 18446744073709550432#64) (s + 1#64)).getMem (top + c) = M.getMem (top + c) :=
    fun c h => Transcript.getMem_setMem_off h
  have hn1 : (env.next M).toNat ≤ (env.next (M.setMem (top + 18446744073709550432#64) (s + 1#64))).toNat := by
    simp (disch := first | exact hlim | decide) only [next_setMem_frame]; exact le_refl _
  have e40 := hk 18446744073709550384#64 (by decide)
  have e48 := hk 18446744073709550392#64 (by decide)
  have e50 := hk 18446744073709550400#64 (by decide)
  have e58 := hk 18446744073709550408#64 (by decide)
  refine hok _ _ ⟨rfl, Field.ESumWinT.TabW.entry hsg hW hlt, by rw [e58]; rfl, by rw [e58]; exact hw0, by rw [e58],
    by rw [e48, e58, Nat.sub_self, Nat.mul_zero, BitVec.add_zero]; rfl, hsl, ?_⟩
  refine ⟨hsc, by rw [e50]; exact hlt, MachineState.getMem_setMem_eq, by rw [e40, e50]; exact hsg,
    by rw [e48, e58]; exact hwt, by rw [e58]; exact hw0, by rw [e58]; exact hwl,
    base_slot' hB hC.tO hlim hnx (by tn) (by tn), (hk _ (by decide)).trans hK, (hk _ (by decide)).trans hS,
    vec_keep3 h1 hn1 (hk _ (by decide)) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hk _ (by decide))
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hk _ (by decide))⟩

/-- A lane's entry before its loads (instruction 125): `MInv`, the lane's length `a4 = min(r, 64)`, the slot's
    index `a0` below the slots' length. -/
def MA (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s r : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  MInv env ret top regs m s r R M ∧ (R .x14).toNat = min r.toNat 64 ∧ R .x10 < R .x22

set_option rv_sym.heap true in
/-- A lane's length and slot index (instructions 119 to 124; the index out of the slots: `panic_bounds_check`). -/
theorem p238 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hnP : 1296 + needP ≤ need)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {s r : Word}
    (hok : ∀ R M, MA env ret top regs m s r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 250, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, MInv env ret top regs m s r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 238, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  obtain ⟨h2, he, h26, hr0, hrl, h27, hsl, hF⟩ := hI
  have hB := hF.2.2.2.2.2.2.2.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  have hR := And.intro h2 h26
  rv_introT hR
  have hX := PLift.up (And.intro he (And.intro hr0 (And.intro hrl (And.intro h27 (And.intro hsl hF)))))
  clear he hr0 hrl h27 hsl hF hB
  rv_symT hp stop [250] with [hL, hlim] using [hpb]
  all_goals obtain ⟨he, hr0, hrl, h27, hsl, hF⟩ := hX.down
  all_goals exact hok _ _ ⟨⟨rfl, he, rfl, hr0, hrl, h27, hsl, hF⟩, by
      first
      | (have := BitVec.lt_def.1 hc_1; simp only [Tactic.rf, BitVec.toNat_ofNat] at this ⊢; omega)
      | (have := BitVec.le_def.1 hc_1; simp only [Tactic.rf, BitVec.toNat_ofNat] at this ⊢; omega), hc⟩

set_option rv_sym.heap true in
/-- A lane's loads (instructions 125 to 130): the segment's weight and the slot's `eq`. -/
theorem p250 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hW : Windows env top m)
    {s r : Word}
    (hok : ∀ R M, MInv env ret top regs m s r R M ∧ (R .x14).toNat = min r.toNat 64 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 262, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, MA env ret top regs m s r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 250, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, he, h26, hr0, hrl, h27, hsl, hF⟩, h14, hlt⟩
  have hB := hF.2.2.2.2.2.2.2.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hWM : Windows env top M := hW.after hc0 hn0
  have he' := he
  obtain ⟨⟨w0, a0⟩, ⟨w8, a8⟩⟩ := he
  obtain ⟨⟨v0, b0⟩, ⟨v8, b8⟩⟩ := Field.ESumWinT.TabW.entry hsl hWM hlt
  have hR := And.intro h2 h26
  rv_introT hR
  have hX := PLift.up (And.intro hr0 (And.intro hrl (And.intro h27 (And.intro hsl (And.intro hF (And.intro h14
    he'))))))
  clear hr0 hrl h27 hsl hF hB h14 hlt he'
  rv_symT hp stop [262]
  all_goals try (first | with_reducible exact w0 | with_reducible exact w8 | with_reducible exact v0 |
    with_reducible exact v8)
  obtain ⟨hr0, hrl, h27, hsl, hF, h14, he⟩ := hX.down
  apply hok
  exact ⟨⟨rfl, he, rfl, hr0, hrl, h27, hsl, hF⟩, h14⟩

/-- A lane's length shifted, as a number. -/
theorem shl4n {n : Word} (_h : n.toNat ≤ 64) : n <<< 4 = BitVec.ofNat 64 (16 * n.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega

/-- A cursor's offset added to. -/
theorem addO (w : Word) (a : Nat) (b : Word) : w + BitVec.ofNat 64 a + b = w + BitVec.ofNat 64 (a + b.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- The loop over a lane's weights at its head (instruction 142), segment `s`, `r` weights left at the lane's
    entry, `e` of the lane's `min(r, 64)` done: the stack pointer, the segment's weight (`ElW`), the weights left
    after the lane in `s10`, the weights' cursor `s11` at weight `len - r + e` (`+ 8`), its end `s2`, the next lane's
    start `s5`, the row's cursor `s9` at entry `e` (`+ 8`), the slots `TabW`, `FrK`. -/
def IInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s r : Word) (e : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550320#64 ∧ ElW (R .x19) ∧ r ≠ 0#64 ∧
    r.toNat ≤ (M.getMem (top + 18446744073709550408#64)).toNat ∧
    (R .x26).toNat = r.toNat - min r.toNat 64 ∧ e < min r.toNat 64 ∧
    R .x27 = M.getMem (top + 18446744073709550392#64) + BitVec.ofNat 64
      (16 * ((M.getMem (top + 18446744073709550408#64)).toNat - r.toNat + e) + 8) ∧
    R .x18 = M.getMem (top + 18446744073709550392#64) + BitVec.ofNat 64
      (16 * ((M.getMem (top + 18446744073709550408#64)).toNat - r.toNat + min r.toNat 64) + 8) ∧
    R .x21 = M.getMem (top + 18446744073709550392#64) + BitVec.ofNat 64
      (16 * ((M.getMem (top + 18446744073709550408#64)).toNat - r.toNat + min r.toNat 64)) ∧
    R .x25 = top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e) ∧ TabW env (R .x20) (R .x22) ∧
    FrK env ret top regs m s M

/-- **`FrK` kept** by a call leaving every frame word as it was, `BaseM` given at the new memory. -/
theorem frk_keep {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {s : Word}
    (h : FrK env ret top regs m s M) (hB : BaseM env ret top regs m X) (htop : 1296 ≤ top.toNat)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (rd : ∀ a : Word, top.toNat - 1296 ≤ a.toNat → X.getMem a = M.getMem a) : FrK env ret top regs m s X := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, h9, h10, h11⟩ := h
  have r : ∀ (c : Word) (k : Nat), c.toNat + k = 18446744073709551616 → k ≤ 1296 →
      X.getMem (top + c) = M.getMem (top + c) := fun c k hck hk =>
    rd _ (by rw [fr (top := top) hck (by omega)]; omega)
  have e50 := r 18446744073709550400#64 1216 (by decide) (by decide)
  have e70 := r 18446744073709550432#64 1184 (by decide) (by decide)
  have e40 := r 18446744073709550384#64 1232 (by decide) (by decide)
  have e48 := r 18446744073709550392#64 1224 (by decide) (by decide)
  have e58 := r 18446744073709550408#64 1208 (by decide) (by decide)
  have e68 := r 18446744073709550424#64 1192 (by decide) (by decide)
  have e38 := r 18446744073709550376#64 1240 (by decide) (by decide)
  exact ⟨h1, by rw [e50]; exact h2, by rw [e70]; exact h3, by rw [e40, e50]; exact h4, by rw [e48, e58]; exact h5,
    by rw [e58]; exact h6, by rw [e58]; exact h7, hB, e68.trans h9, e38.trans h10,
    vec_rd h11 (by decide) htop hn rd⟩

/-- The inner loop's cursors at a lane's entry, as the code computes them. -/
theorem curs (w n : Word) (k : Nat) (hn : n.toNat ≤ 64) :
    w + BitVec.ofNat 64 (16 * k) + 8#64 = w + BitVec.ofNat 64 (16 * (k + 0) + 8) ∧
      w + BitVec.ofNat 64 (16 * k) + 8#64 + n <<< 4 = w + BitVec.ofNat 64 (16 * (k + n.toNat) + 8) ∧
      w + BitVec.ofNat 64 (16 * k) + n <<< 4 = w + BitVec.ofNat 64 (16 * (k + n.toNat)) := by
  rw [shl4n hn]
  refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] <;>
    omega

set_option rv_sym.heap true in
/-- A lane's scale (`segments[segment] * slots[...]`, instructions 131 to 141) and the inner loop's cursors. -/
theorem p262 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 1296 + needM ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {s r : Word}
    (hok : ∀ R M, IInv env ret top regs m s r 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 284, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, MInv env ret top regs m s r R M ∧ (R .x14).toNat = min r.toNat 64 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 262, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, he, h26, hr0, hrl, h27, hsl, hF⟩, h14⟩
  have hB := hF.2.2.2.2.2.2.2.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  have hR := And.intro h2 (And.intro h26 h27)
  rv_introT hR
  have hX := PLift.up (And.intro he (And.intro hr0 (And.intro hrl (And.intro hsl (And.intro hF h14)))))
  clear he hr0 hrl hsl hF hB h14
  rv_symT hp stop [284] with [hL, hlim] using [hmul]
  obtain ⟨he, hr0, hrl, hsl, hF, h14⟩ := hX.down
  obtain ⟨hB1, rd⟩ := base_none hF.2.2.2.2.2.2.2.1 hC hlim hret1_14 hret1_18 hret1_15 keep1_1 keep1_2
  have hF1 := frk_keep hF hB1 (by omega) hret1_14.1 rd
  have rw' : ∀ (c : Word) (k : Nat), c.toNat + k = 18446744073709551616 → k ≤ 1296 →
      m1.getMem (top + c) = M.getMem (top + c) := fun c k hck hk =>
    rd _ (by rw [fr (top := top) hck (by omega)]; omega)
  have e48 := rw' 18446744073709550392#64 1224 (by decide) (by decide)
  have e58 := rw' 18446744073709550408#64 1208 (by decide) (by decide)
  have hn64 : (R .x14).toNat ≤ 64 := by rw [h14]; omega
  obtain ⟨c1, c2, c3⟩ := curs (M.getMem (top + 18446744073709550392#64)) (R .x14)
    ((M.getMem (top + 18446744073709550408#64)).toNat - r.toNat) hn64
  rw [h14] at c2 c3
  have hr1 : 0 < r.toNat := Nat.pos_of_ne_zero fun h => hr0 (BitVec.eq_of_toNat_eq (by simpa using h))
  apply hok
  refine ⟨rfl, he, hr0, by rw [e58]; exact hrl, ?_, by omega, ?_, ?_, ?_, ?_, hsl, hF1⟩
  · show (r - R .x14).toNat = _
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 (by rw [h14]; omega)), h14]
  · rw [e48, e58]; exact c1
  · rw [e48, e58]; exact c2
  · rw [e48, e58]; exact c3
  · show _ = _ + BitVec.ofNat 64 0
    exact (BitVec.add_zero _).symm

end Rv64mc.Proof.Keccak.OpenT
