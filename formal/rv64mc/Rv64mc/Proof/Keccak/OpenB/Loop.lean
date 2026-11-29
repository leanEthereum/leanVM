/-
  Rv64mc.Proof.Keccak.OpenB.Loop

  The three nested loops of `keccak::open` with no abort (`OpenT.Loop`, `OpenT.Inner` with the stop `False`). The two
  bounds checks are refuted: the segment against the segments' length (`p210B`: the segment is below the count, at
  most that length) and the slot `25 (first + segment) + lane` against the slots' length (`p238B`: at most
  `25 + 24 < 64`). The loops' invariants carry, besides `OpenT`'s, the frame words those read (`FW`: `first`, `first
  + count ≤ 2`, the count within the segments' length, the claim's weights' length `1600`; and, for `open`'s
  postcondition, the slot's length `6` at `sp + 0x30` and the ground tag `0`, carried to the exit by `F326B`) and the
  lane's registers (`LW`: `x9 = 25 (first + segment)`, the lane `x8` with `64 x8 + r = 1600`, the slots' length `x22`
  at least `64`).

  ## Main definitions

  * `FW`, `LW`, `F326B`, `OInvB`, `MInvB`, `IInvB`, `IXB`

  ## Main results

  * `fw_keep`, `tag_lt`, `tag_store`, `slot_lt`, `p210B`, `p238B`, `p250B`, `p262B`, `p284B`, `p288B`, `innerB`,
    `p314B`, `middleB`, `outerB`
-/

import Rv64mc.Proof.Keccak.OpenT.Inner

namespace Rv64mc.Proof.Keccak.OpenB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Field.ESumWinT (TabW)
open Rv64mc.Proof.Keccak.OpenT (Ctx BaseM OInv MInv MA IInv IL IX FrK F326 ElW fr frk_keep frk_keep' base_none
  base_slot' vec_keep3 next_setMem_frame curs row_toNat frame_dw step16 wt_win p250 p284 p314)
open Rv64mc.Gen.Verifier.Keccak.Open (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- The frame words the loops' bounds read: `first` (`a5`) at `sp + 0x60`, `first + count ≤ 2`, the count within
    the segments' length (`sp + 0x50`), the claim's weights' length (`sp + 0x58`) `1600`; and what `open`'s
    postcondition reads after the loops: the slot's length (`sp + 0x30`) `6`, the transcript's ground tag `0`. -/
def FW (top : Word) (regs : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709550416#64) = regs .x15 ∧ (regs .x15).toNat + (regs .x16).toNat ≤ 2 ∧
    (regs .x16).toNat ≤ (M.getMem (top + 18446744073709550400#64)).toNat ∧
    (M.getMem (top + 18446744073709550408#64)).toNat = 1600 ∧
    M.getMem (top + 18446744073709550368#64) = 6#64 ∧ M.getMem (regs .x11) = 0#64

/-- The lane's registers: `x9 = 25 (first + s)`, the lane `x8` with `64 x8 + r = 1600 + 64 d` (`d = 1` once the
    lane's scale is taken), the slots' length `x22` at least `64`. -/
def LW (regs : Reg → Word) (s r : Word) (d : Nat) (R : Reg → Word) : Prop :=
  R .x9 = BitVec.ofNat 64 (25 * ((regs .x15).toNat + s.toNat)) ∧ (R .x8).toNat * 64 + r.toNat = 1600 + 64 * d ∧
    64 ≤ (R .x22).toNat

/-- `OpenT.F326`, the slot's length (`sp + 0x30`) `6`, the ground tag `0`. -/
def F326B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  F326 env ret top regs m R M ∧ M.getMem (top + 18446744073709550368#64) = 6#64 ∧ M.getMem (regs .x11) = 0#64

/-- `OpenT.OInv`, `FW`, the slots' length at least `64`. -/
def OInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  OInv env ret top regs m s R M ∧ FW top regs M ∧ 64 ≤ (R .x22).toNat

/-- `OpenT.MInv`, `FW`, `LW` before the lane's scale. -/
def MInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s r : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  MInv env ret top regs m s r R M ∧ FW top regs M ∧ LW regs s r 0 R

/-- `OpenT.IInv`, `FW`, `LW` after the lane's scale. -/
def IInvB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s r : Word) (e : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  IInv env ret top regs m s r e R M ∧ FW top regs M ∧ LW regs s r 1 R

/-- `OpenT.IX`, `FW`, `LW` after the lane's scale. -/
def IXB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s r : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  IX env ret top regs m s r R M ∧ FW top regs M ∧ LW regs s r 1 R

/-- **`FW` kept** by changes outside its frame words (`rd`: every frame word outside `[top - 1128, top - 104)` as
    before) and the ground tag (`hg`). -/
theorem fw_keep {top : Word} {regs : Reg → Word} {M X : MachineState} (h : FW top regs M) (htop : 1296 ≤ top.toNat)
    (rd : ∀ a : Word, top.toNat - 1296 ≤ a.toNat → (a.toNat < top.toNat - 1128 ∨ top.toNat - 104 ≤ a.toNat) →
      X.getMem a = M.getMem a) (hg : X.getMem (regs .x11) = M.getMem (regs .x11)) : FW top regs X := by
  have r : ∀ (c : Word) (k : Nat), c.toNat + k = 18446744073709551616 → 1128 + 8 ≤ k → k ≤ 1296 →
      X.getMem (top + c) = M.getMem (top + c) := fun c k hck hk1 hk =>
    rd _ (by rw [fr (top := top) hck (by omega)]; omega) (by rw [fr (top := top) hck (by omega)]; omega)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨(r 18446744073709550416#64 1200 (by decide) (by decide) (by decide)).trans h1, h2,
    by rw [r 18446744073709550400#64 1216 (by decide) (by decide) (by decide)]; exact h3,
    by rw [r 18446744073709550408#64 1208 (by decide) (by decide) (by decide)]; exact h4,
    (r 18446744073709550368#64 1248 (by decide) (by decide) (by decide)).trans h5, hg.trans h6⟩

/-- The transcript lies below `NEXT` (owned, so below it at the entry) or at or above `top`. -/
theorem tag_lt {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} (hC : Ctx env top regs m)
    (hB : BaseM env ret top regs m M) (htop : 1296 ≤ top.toNat) :
    (regs .x11).toNat < (env.next M).toNat ∨ (top + 18446744073709550320#64).toNat ≤ (regs .x11).toNat := by
  have hn0 := hB.1.1.1
  have h1 := hC.tO.1.1
  rw [fr (top := top) (k := 1296) (by decide) htop]
  simp only [Layouts.Transcript.byteSize] at h1
  omega

/-- The transcript's ground tag through a store into the frame. -/
theorem tag_store {env : Env} {ret top c v : Word} {regs : Reg → Word} {m M X : MachineState}
    (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat)
    (hc : 18446744073709550320 ≤ c.toNat) : (X.setMem (top + c) v).getMem (regs .x11) = X.getMem (regs .x11) := by
  have hlay := env.layout
  have hnx := le_trans hB.1.1.1 hB.1.1.2.1
  have h1 := hC.tO.1.1
  simp only [Layouts.Transcript.byteSize] at h1
  exact OpenT.getMem_setMem_frame hc (by omega) (by omega)

/-- **The slot's index is below `64`**: `x8 + x9 = lane + 25 (first + s)` with `lane ≤ 24` (`64 lane + r = 1600`,
    `r ≠ 0`) and `first + s ≤ 1`. -/
theorem slot_lt {regs : Reg → Word} {s r : Word} {R : Reg → Word} (hL : LW regs s r 0 R) (hr : r ≠ 0#64)
    (hs : s.toNat < (regs .x16).toNat) (h2 : (regs .x15).toNat + (regs .x16).toNat ≤ 2) :
    (R .x8 + R .x9).toNat < 64 := by
  obtain ⟨h9, h8, -⟩ := hL
  have hr1 : 0 < r.toNat := Nat.pos_of_ne_zero fun h => hr (BitVec.eq_of_toNat_eq (by simpa using h))
  have hb : 25 * ((regs .x15).toNat + s.toNat) ≤ 25 := by omega
  have h8' : (R .x8).toNat ≤ 24 := by omega
  rw [BitVec.toNat_add, h9, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 25 * ((regs .x15).toNat + s.toNat) <
    2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  omega

set_option rv_sym.heap true in
/-- A segment's entry with no abort (`OpenT.p210`): the segment below the count, at most the segments' length. -/
theorem p210B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hnP : 1296 + needP ≤ need)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {s : Word}
    (hok : ∀ R M, MInvB env ret top regs m s (M.getMem (top + 18446744073709550408#64)) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 238, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, OInvB env ret top regs m s R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 210, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h10, hsc, hts, hsl, hsg, hwt, hw0, hwl, hB, hK, hS, h1⟩, hFW, h22⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have hseg := hFW.2.2.1
  have hR := And.intro h2 h10
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hK (And.intro hS (And.intro h1 (And.intro hsl (And.intro hts
    (And.intro hsg (And.intro hwt (And.intro hw0 (And.intro hwl (And.intro hFW h22)))))))))))
  clear hB hK hS h1 hsl hts hsg hwt hw0 hwl hFW h22
  rv_symT hp stop [238] with [hL, hlim] using [hpb]
  obtain ⟨hB, hK, hS, h1, hsl, hts, hsg, hwt, hw0, hwl, hFW, h22⟩ := hX.down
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
  have e60 := hk 18446744073709550416#64 (by decide)
  have e30 := hk 18446744073709550368#64 (by decide)
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hFW
  refine hok _ _ ⟨⟨rfl, Field.ESumWinT.TabW.entry hsg hW hlt, by rw [e58]; rfl, by rw [e58]; exact hw0,
    by rw [e58], by rw [e48, e58, Nat.sub_self, Nat.mul_zero, BitVec.add_zero]; rfl, hsl, ?_⟩,
    ⟨by rw [e60]; exact f1, f2, by rw [e50]; exact f3, by rw [e58]; exact f4, by rw [e30]; exact f5,
      (tag_store hC hB hlim (by decide)).trans f6⟩, ?_, ?_, h22⟩
  · refine ⟨hsc, by rw [e50]; exact hlt, MachineState.getMem_setMem_eq, by rw [e40, e50]; exact hsg,
      by rw [e48, e58]; exact hwt, by rw [e58]; exact hw0, by rw [e58]; exact hwl,
      base_slot' hB hC.tO hlim hnx (by tn) (by tn), (hk _ (by decide)).trans hK, (hk _ (by decide)).trans hS,
      vec_keep3 h1 hn1 (hk _ (by decide))
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hk _ (by decide))
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hk _ (by decide))⟩
  · show (s + M.getMem (top + 18446744073709550416#64)) * 25#64 = _
    rw [f1]
    apply BitVec.eq_of_toNat_eq
    have hb : 25 * ((regs .x15).toNat + s.toNat) < 2 ^ 64 := by omega
    rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb,
      Nat.mod_eq_of_lt (by omega : s.toNat + (regs .x15).toNat < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [e58, f4]; rfl

/-- `OpenT.MA`, `FW`, `LW` before the lane's scale. -/
def MAB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s r : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  MA env ret top regs m s r R M ∧ FW top regs M ∧ LW regs s r 0 R

set_option rv_sym.heap true in
/-- A lane's length and slot index with no abort (`OpenT.p238`): the index below `64`, at most the slots' length. -/
theorem p238B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needP : Nat} (hnP : 1296 + needP ≤ need)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {s r : Word}
    (hok : ∀ R M, MAB env ret top regs m s r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 250, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, MInvB env ret top regs m s r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 238, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hI, hFW, hLW⟩
  obtain ⟨h2, he, h26, hr0, hrl, h27, hsl, hF⟩ := hI
  have hB := hF.2.2.2.2.2.2.2.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  have h64 := slot_lt hLW hr0 hF.1 hFW.2.1
  have h22 := hLW.2.2
  have hR := And.intro h2 h26
  rv_introT hR
  have hX := PLift.up (And.intro he (And.intro hr0 (And.intro hrl (And.intro h27 (And.intro hsl (And.intro hF
    (And.intro hFW hLW)))))))
  clear he hr0 hrl h27 hsl hF hB hFW hLW
  rv_symT hp stop [250] with [hL, hlim] using [hpb]
  all_goals obtain ⟨he, hr0, hrl, h27, hsl, hF, hFW, hLW⟩ := hX.down
  all_goals exact hok _ _ ⟨⟨⟨rfl, he, rfl, hr0, hrl, h27, hsl, hF⟩, by
      first
      | (have := BitVec.lt_def.1 hc_1; simp only [Tactic.rf, BitVec.toNat_ofNat] at this ⊢; omega)
      | (have := BitVec.le_def.1 hc_1; simp only [Tactic.rf, BitVec.toNat_ofNat] at this ⊢; omega), hc⟩, hFW, hLW⟩

set_option rv_sym.heap true in
/-- A lane's loads (`OpenT.p250`), `FW` and `LW` carried. -/
theorem p250B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hW : Windows env top m) {s r : Word}
    (hok : ∀ R M, (MInvB env ret top regs m s r R M ∧ (R .x14).toNat = min r.toNat 64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 262, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, MAB env ret top regs m s r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 250, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, he, h26, hr0, hrl, h27, hsl, hF⟩, h14, hlt⟩, hFW, hLW⟩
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
    (And.intro he' (And.intro hFW hLW))))))))
  clear hr0 hrl h27 hsl hF hB h14 hlt he' hFW hLW
  rv_symT hp stop [262]
  all_goals try (first | with_reducible exact w0 | with_reducible exact w8 | with_reducible exact v0 |
    with_reducible exact v8)
  obtain ⟨hr0, hrl, h27, hsl, hF, h14, he, hFW, hLW⟩ := hX.down
  apply hok
  exact ⟨⟨⟨rfl, he, rfl, hr0, hrl, h27, hsl, hF⟩, hFW, hLW⟩, h14⟩

set_option rv_sym.heap true in
/-- A lane's scale and the inner loop's cursors (`OpenT.p262`), the lane `x8` one on. -/
theorem p262B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 1296 + needM ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {s r : Word}
    (hok : ∀ R M, IInvB env ret top regs m s r 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 284, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, MInvB env ret top regs m s r R M ∧ (R .x14).toNat = min r.toNat 64 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 262, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, he, h26, hr0, hrl, h27, hsl, hF⟩, hFW, hLW⟩, h14⟩
  have hB := hF.2.2.2.2.2.2.2.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  obtain ⟨l9, l8, l22⟩ := hLW
  have hR := And.intro h2 (And.intro h26 h27)
  rv_introT hR
  have hX := PLift.up (And.intro he (And.intro hr0 (And.intro hrl (And.intro hsl (And.intro hF (And.intro h14
    hFW))))))
  clear he hr0 hrl hsl hF hB h14 hFW
  rv_symT hp stop [284] with [hL, hlim] using [hmul]
  obtain ⟨he, hr0, hrl, hsl, hF, h14, hFW⟩ := hX.down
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
  refine ⟨⟨rfl, he, hr0, by rw [e58]; exact hrl, ?_, by omega, ?_, ?_, ?_, ?_, hsl, hF1⟩,
    fw_keep hFW (by omega) (fun a h1 _ => rd a h1) (keep1_2 _ (tag_lt hC hF.2.2.2.2.2.2.2.1 (by omega))), ?_, ?_,
    ?_⟩
  · show (r - R .x14).toNat = _
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 (by rw [h14]; omega)), h14]
  · rw [e48, e58]; exact c1
  · rw [e48, e58]; exact c2
  · rw [e48, e58]; exact c3
  · show _ = _ + BitVec.ofNat 64 0
    exact (BitVec.add_zero _).symm
  · simp only [Tactic.rf]; exact l9
  · simp only [Tactic.rf]
    rw [toNat_add_ofNat (by omega)]
    omega
  · simp only [Tactic.rf]; exact l22

set_option rv_sym.heap true in
/-- The weight's load (`OpenT.p284`), `FW` and `LW` carried. -/
theorem p284B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hW : Windows env top m) {s r : Word} {e : Nat}
    (hok : ∀ R M, IInvB env ret top regs m s r e R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 288, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, IInvB env ret top regs m s r e R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 284, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hI, hFW, hLW⟩
  obtain ⟨h2, he, hr0, hrl, h26, hen, h27, h18, h21, h25, hsl, hF⟩ := hI
  have hB := hF.2.2.2.2.2.2.2.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hWM : Windows env top M := hW.after hc0 hn0
  obtain ⟨⟨w0, a0⟩, ⟨w8, a8⟩⟩ := wt_win (k := (M.getMem (top + 18446744073709550408#64)).toNat - r.toNat + e)
    (d := 18446744073709551608#64) hF.2.2.2.2.1 hWM (by omega) (by decide)
  have hR := And.intro h2 h27
  rv_introT hR
  have hX := PLift.up (And.intro he (And.intro hr0 (And.intro hrl (And.intro h26 (And.intro hen (And.intro h18
    (And.intro h21 (And.intro h25 (And.intro hsl (And.intro hF (And.intro hFW hLW)))))))))))
  clear he hr0 hrl h26 hen h18 h21 h25 hsl hF hB hFW hLW
  rv_symT hp stop [288]
  all_goals try (first | with_reducible exact w0 | with_reducible exact w8)
  obtain ⟨he, hr0, hrl, h26, hen, h18, h21, h25, hsl, hF, hFW, hLW⟩ := hX.down
  apply hok
  exact ⟨⟨rfl, he, hr0, hrl, h26, hen, rfl, h18, h21, h25, hsl, hF⟩, hFW, hLW⟩

set_option rv_sym.heap true in
/-- A weight times the lane's scale into the row (`OpenT.p288`), `FW` and `LW` carried. -/
theorem p288B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 1296 + needM ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {s r : Word} {e : Nat}
    (hloop : ∀ R M, IInvB env ret top regs m s r (e + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 284, ret, top⟩ :: rest, R, M⟩)
    (hout : ∀ R M, IXB env ret top regs m s r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 314, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, IInvB env ret top regs m s r e R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 288, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hI, hFW, hLW⟩
  obtain ⟨h2, he, hr0, hrl, h26, hen, h27, h18, h21, h25, hsl, hF⟩ := hI
  have hB := hF.2.2.2.2.2.2.2.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  have htop : 1296 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have he64 : e < 64 := by omega
  obtain ⟨l9, l8, l22⟩ := hLW
  obtain ⟨t8, t0⟩ := row_toNat (top := top) (c := 18446744073709550496#64) (d := 18446744073709551608#64) (k := 1120)
    (e := e) (by decide) (by decide) (by omega) (by omega)
  obtain ⟨w8, a8⟩ := frame_dw (a := top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e) +
    18446744073709551608#64) hW hlim (by omega) (by omega) (by omega)
  obtain ⟨w0, a0⟩ := frame_dw (a := top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e)) hW hlim (by omega)
    (by omega) (by omega)
  have hR := And.intro h2 (And.intro h27 (And.intro h18 h25))
  rv_introT hR
  have hX := PLift.up (And.intro he (And.intro hr0 (And.intro hrl (And.intro h26 (And.intro hen (And.intro h21
    (And.intro hsl (And.intro hF hFW))))))))
  clear he hr0 hrl h26 hen h21 hsl hF hB hFW
  rv_symT hp stop [284, 314] with [hL, hlim] using [hmul]
  all_goals
    obtain ⟨he, hr0, hrl, h26, hen, h21, hsl, hF, hFW⟩ := hX.down
    obtain ⟨hB1, rd⟩ := base_none hF.2.2.2.2.2.2.2.1 hC hlim hret1_14 hret1_18 hret1_15 keep1_1 keep1_2
    have rd2 : ∀ (X8 X0 : Word) (a : Word), top.toNat - 1296 ≤ a.toNat →
        (a.toNat < top.toNat - 1128 ∨ top.toNat - 104 ≤ a.toNat) →
        ((m1.setMem (top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e) + 18446744073709551608#64) X8).setMem
          (top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e)) X0).getMem a = M.getMem a :=
      fun X8 X0 a h1 h2 => by
        rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
        exact rd a h1
    have hn2 : ∀ X8 X0 : Word, (env.next M).toNat ≤ (env.next ((m1.setMem (top + 18446744073709550496#64 +
        BitVec.ofNat 64 (16 * e) + 18446744073709551608#64) X8).setMem
        (top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e)) X0)).toNat := fun X8 X0 => by
      have hlay := env.layout
      rw [Tactic.next_setMem (Tactic.ne_of_toNat (by omega)), Tactic.next_setMem (Tactic.ne_of_toNat (by omega))]
      exact hret1_14.1
    have hrw : ∀ (X8 X0 c : Word) (k : Nat), c.toNat + k = 18446744073709551616 → 1136 ≤ k → k ≤ 1296 →
        ((m1.setMem (top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e) + 18446744073709551608#64) X8).setMem
          (top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e)) X0).getMem (top + c) = M.getMem (top + c) :=
      fun X8 X0 c k hck hk1 hk2 => rd2 X8 X0 _ (by rw [fr (top := top) hck (by omega)]; omega)
        (by rw [fr (top := top) hck (by omega)]; omega)
    have bF : ∀ X8 X0 : Word, FrK env ret top regs m s
        ((m1.setMem (top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e) + 18446744073709551608#64) X8).setMem
          (top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e)) X0) := fun X8 X0 =>
      frk_keep' hF (base_slot' (base_slot' hB1 hC.tO hlim hnx (by omega) (by omega)) hC.tO hlim hnx (by omega)
        (by omega)) htop (hn2 X8 X0) (rd2 X8 X0)
    have hg := keep1_2 _ (tag_lt hC hF.2.2.2.2.2.2.2.1 htop)
    have h1 := hC.tO.1.1
    have hlay := env.layout
    simp only [Layouts.Transcript.byteSize] at h1
    have bW : ∀ X8 X0 : Word, FW top regs
        ((m1.setMem (top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e) + 18446744073709551608#64) X8).setMem
          (top + 18446744073709550496#64 + BitVec.ofNat 64 (16 * e)) X0) := fun X8 X0 =>
      fw_keep hFW htop (rd2 X8 X0) (by
        rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
        exact hg)
  · apply hloop
    have hne : e + 1 ≠ min r.toNat 64 := fun h => hc (by
      rw [step16, show 16 * ((M.getMem (top + 18446744073709550408#64)).toNat - r.toNat + e) + 8 + 16 =
        16 * ((M.getMem (top + 18446744073709550408#64)).toNat - r.toNat + min r.toNat 64) + 8 by omega])
    refine ⟨⟨rfl, he, hr0, ?_, h26, by omega, ?_, ?_, ?_, ?_, hsl, bF _ _⟩, bW _ _, ?_, ?_, ?_⟩
    · rw [hrw _ _ _ 1208 (by decide) (by decide) (by decide)]; exact hrl
    · rw [hrw _ _ _ 1224 (by decide) (by decide) (by decide), hrw _ _ _ 1208 (by decide) (by decide) (by decide)]
      show _ + _ + 16#64 = _
      rw [step16, show 16 * ((M.getMem (top + 18446744073709550408#64)).toNat - r.toNat + e) + 8 + 16 =
        16 * ((M.getMem (top + 18446744073709550408#64)).toNat - r.toNat + (e + 1)) + 8 by omega]
    · rw [hrw _ _ _ 1224 (by decide) (by decide) (by decide), hrw _ _ _ 1208 (by decide) (by decide) (by decide)]
      rfl
    · rw [hrw _ _ _ 1224 (by decide) (by decide) (by decide), hrw _ _ _ 1208 (by decide) (by decide) (by decide)]
      exact h21
    · show _ + _ + 16#64 = _
      rw [step16, show 16 * e + 16 = 16 * (e + 1) by omega]
    all_goals simp only [Tactic.rf]
    · exact l9
    · exact l8
    · exact l22
  · apply hout
    refine ⟨⟨rfl, he, hr0, ?_, h26, ?_, hsl, bF _ _⟩, bW _ _, ?_, ?_, ?_⟩
    · rw [hrw _ _ _ 1208 (by decide) (by decide) (by decide)]; exact hrl
    · rw [hrw _ _ _ 1224 (by decide) (by decide) (by decide), hrw _ _ _ 1208 (by decide) (by decide) (by decide)]
      exact h21
    all_goals simp only [Tactic.rf]
    · exact l9
    · exact l8
    · exact l22

set_option rv_sym.heap true in
/-- **The loop over a lane's weights** with `FW` and `LW` (`OpenT.inner`). -/
theorem innerB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM : 1296 + needM ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {s r : Word}
    (hout : ∀ R M, IXB env ret top regs m s r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 314, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, (∃ e, IInvB env ret top regs m s r e R M ∧ min r.toNat 64 - e = k) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 284, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun k R M => ∃ e, IInvB env ret top regs m s r e R M ∧ min r.toNat 64 - e = k)
    fun _ R M ⟨e, hI, _⟩ ih => ?_
  exact p284B env p i L hp hW (p288B env p i L hp hL hnM hmul hstk hal hW hC
    (fun R' M' h => ih (min r.toNat 64 - (e + 1)) R' M' (by have := h.1.2.2.2.2.2.1; omega) ⟨e + 1, h, rfl⟩)
    hout) R M hI

set_option rv_sym.heap true in
/-- Out of a lane (`OpenT.p314`): the next lane, the next segment, or the row's copy, `FW` and `LW` carried. -/
theorem p314B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {s r : Word}
    (hmid : ∀ R M, MInvB env ret top regs m s (R .x26) R M ∧ (R .x26).toNat < r.toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 238, ret, top⟩ :: rest, R, M⟩)
    (hnext : ∀ R M, OInvB env ret top regs m (s + 1#64) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 210, ret, top⟩ :: rest, R, M⟩)
    (hfin : ∀ R M, F326B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 326, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, IXB env ret top regs m s r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 314, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, he, hr0, hrl, h26, h21, hsl, hF⟩, hFW, l9, l8, l22⟩
  obtain ⟨hsc, hsg, h70, htg, htw, hw0, hwl, hB, hK, hS, h1⟩ := hF
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  rv_introT h2
  have hX := PLift.up (And.intro he (And.intro hr0 (And.intro hrl (And.intro h26 (And.intro h21 (And.intro hsl
    (And.intro hsc (And.intro hsg (And.intro h70 (And.intro htg (And.intro htw (And.intro hw0 (And.intro hwl
    (And.intro hB (And.intro hK (And.intro hS (And.intro h1 (And.intro hFW (And.intro l9 (And.intro l8
    l22))))))))))))))))))))
  clear he hr0 hrl h26 h21 hsl hsc hsg h70 htg htw hw0 hwl hB hK hS h1 hFW l9 l8 l22
  rv_symT hp stop [238, 210, 326] with [hlim]
  all_goals obtain ⟨he, hr0, hrl, h26, h21, hsl, hsc, hsg, h70, htg, htw, hw0, hwl, hB, hK, hS, h1, hFW, l9, l8,
    l22⟩ := hX.down
  · apply hmid
    have hr1 : 0 < r.toNat := Nat.pos_of_ne_zero fun h => hr0 (BitVec.eq_of_toNat_eq (by simpa using h))
    refine ⟨⟨⟨rfl, he, rfl, hc, by show (R .x26).toNat ≤ _; omega, ?_, hsl, ⟨hsc, hsg, h70, htg, htw, hw0, hwl, hB,
      hK, hS, h1⟩⟩, hFW, l9, by show (R .x8).toNat * 64 + (R .x26).toNat = _; omega, l22⟩,
      by show (R .x26).toNat < _; omega⟩
    show R .x21 = _
    rw [h21, show (M.getMem (top + 18446744073709550408#64)).toNat - r.toNat + min r.toNat 64 =
      (M.getMem (top + 18446744073709550408#64)).toNat - (R .x26).toNat by omega]
    rfl
  · apply hnext
    have e1 : (s + 1#64).toNat = s.toNat + 1 := by
      have := (regs .x16).isLt
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have hne : (s + 1#64).toNat ≠ (regs .x16).toNat := fun h => hc (by rw [h70, hK]; exact BitVec.eq_of_toNat_eq h)
    refine ⟨⟨rfl, ?_, by omega, by omega, hsl, htg, htw, hw0, hwl, hB, hK, hS, h1⟩, hFW, l22⟩
    show M.getMem _ = _
    exact h70
  · apply hfin
    exact ⟨⟨rfl, hB, hS, h1⟩, hFW.2.2.2.2.1, hFW.2.2.2.2.2⟩

set_option rv_sym.heap true in
/-- **The loop over the claim's lanes** with no abort (`OpenT.middle`). -/
theorem middleB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needP : Nat} (hnM : 1296 + needM ≤ need) (hnP : 1296 + needP ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {s : Word}
    (hnext : ∀ R M, OInvB env ret top regs m (s + 1#64) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 210, ret, top⟩ :: rest, R, M⟩)
    (hfin : ∀ R M, F326B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 326, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, (∃ r, MInvB env ret top regs m s r R M ∧ r.toNat = k) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 238, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  refine Total.loop (I := rvIsa) (fun k R M => ∃ r, MInvB env ret top regs m s r R M ∧ r.toNat = k)
    fun k R M ⟨r, hI, hk⟩ ih => ?_
  exact p238B env p i L hp hL hnP hpb hstop hstk hal hW (p250B env p i L hp hW (p262B env p i L hp hL hnM hmul hstk
    hal hW hC (fun R' M' h => innerB env p i L hp hL hnM hmul hstk hal hW hC
      (p314B env p i L hp hlim hal hW (fun R'' M'' h' => ih _ R'' M'' (by rw [← hk]; exact h'.2) ⟨_, h'.1, rfl⟩)
        hnext hfin) _ R' M' ⟨0, h, rfl⟩))) R M hI

set_option rv_sym.heap true in
/-- **The loop over the segments** with no abort (`OpenT.outer`). -/
theorem outerB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needP : Nat} (hnM : 1296 + needM ≤ need) (hnP : 1296 + needP ≤ need)
    (hmul : Field.EMulT.specT env p L.mul.idx needM) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', False → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, F326B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 326, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, (∃ s, OInvB env ret top regs m s R M ∧ (regs .x16).toNat - s.toNat = k) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 210, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa)
    (fun k R M => ∃ s, OInvB env ret top regs m s R M ∧ (regs .x16).toNat - s.toNat = k)
    fun k R M ⟨s, hI, hk⟩ ih => ?_
  have hsc := hI.1.2.2.1
  exact p210B env p i L hp hL hnP hpb hstop hstk hal hW hC (fun R' M' h => middleB env p i L hp hL hnM hnP hmul hpb
    hstop hstk hal hW hC (fun R'' M'' h' => ih _ R'' M'' (by
      have h1 := h'.1.2.2.1
      have e1 : (s + 1#64).toNat = s.toNat + 1 := by
        have := (regs .x16).isLt
        rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
      omega) ⟨_, h', rfl⟩) hfin _ R' M' ⟨_, h, rfl⟩) R M hI

end Rv64mc.Proof.Keccak.OpenB
