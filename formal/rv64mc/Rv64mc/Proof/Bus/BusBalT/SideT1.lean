/-
  Rv64mc.Proof.Bus.BusBalT.SideT1

  The side loop's body of `verify_bus_balance` (template label = program counter / 2), its start: side `k`'s record
  address (`t1e_ok`, labels 477 to 482) and the record's reads (`t1r_ok`, 482 to 502; a size overflow ends in
  `handle_error`); `reserve`'s contract at the temporary header `sp + 0x3d0` (`rs_sealed`, the no-growth case every
  table of the body takes, the capacity being the additional count).

  Every part of the body before the block loop keeps `BodyK`: `BaseM`, `LInv k` at the iteration's start `M1`, the
  frame words the body never writes (`BKeep`, the totals' header and pointer copy) and the heap allocated before
  `M1` (`HKeep`), `NEXT` no lower.

  ## Main definitions

  * `RW`, `BLA`, `BodyK`, `SlotFree`, `SlA`, `EInv1`, `RInv1`, `RsPre`, `RsPost`

  ## Main results

  * `bodyK_slot`, `bodyK_fresh`, `bodyK_none`, `rec_eq`, `rec_rd`, `bl_rd`, `rec_bl`, `rs_sealed`
  * `t1e_ok`, `t1r_ok`
-/

import Rv64mc.Proof.Bus.BusBalT.SideInv
import Rv64mc.Proof.Runtime.ReserveT
import Rv64mc.Proof.Runtime.AllocT
import Rv64mc.Proof.Multilinear.EqAboveSafeT

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

set_option hygiene false in
/-- Reads at `top + c` through stores at `top + d` (`d ≠ c` by `decide`), the address kept as written. -/
local macro "rds" : tactic => `(tactic|
  simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off])

/-- Side `k`'s record word at offset `c` in `M1` (the record at `sp + 0x2d8 + 80 k`). -/
abbrev RW (top : Word) (k c : Nat) (M1 : MachineState) : Word :=
  M1.getMem (top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * k + c))

/-- **What side `k`'s body keeps** from the iteration's start `M1` to `M`, before the block loop: `BaseM`, `LInv k`
    at `M1`, `BKeep`, the totals' header (`sp + 0x280`) and pointer copy (`sp + 0x68`), the heap allocated before
    `M1`, `NEXT` no lower. -/
def BodyK (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 M : MachineState) :
    Prop :=
  BaseM env ret top regs m M ∧ (∃ R1, LInv env ret top regs m k R1 M1) ∧ BKeep top M1 M ∧
    FR (top.toNat - 512) (top.toNat - 488) M1 M ∧ FR (top.toNat - 1048) (top.toNat - 1040) M1 M ∧
    HKeep env m M1 M ∧ (env.next M1).toNat ≤ (env.next M).toNat

/-- A frame slot `top + c` (`c` as a number) apart from every range `BodyK` keeps. -/
def SlotFree (c : Nat) : Prop :=
  (1056 ≤ 2 ^ 64 - c ∨ 2 ^ 64 - c ≤ 1040) ∧ (1000 ≤ 2 ^ 64 - c ∨ 2 ^ 64 - c ≤ 984) ∧
    (976 ≤ 2 ^ 64 - c ∨ 2 ^ 64 - c ≤ 904) ∧ (872 ≤ 2 ^ 64 - c ∨ 2 ^ 64 - c ≤ 184)

instance (c : Nat) : Decidable (SlotFree c) := by unfold SlotFree; infer_instance

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

theorem BodyK.lt {k : Nat} {M1 M : MachineState} (h : BodyK env ret top regs m k M1 M) :
    (env.next m).toNat ≤ (env.next M1).toNat := by
  obtain ⟨R1, hI⟩ := h.2.1
  exact hI.2.2.2.2.2.2.1.1.1.1

/-- **`BodyK` across a store into a free frame slot.** -/
theorem bodyK_slot {k : Nat} {M1 M : MachineState} {c v : Word} (hO : OwnedT env m top (regs .x12))
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hc1 : 18446744073709550464 ≤ c.toNat) (hc2 : c.toNat ≤ 18446744073709551504) (hd : SlotFree c.toNat)
    (h : BodyK env ret top regs m k M1 M) : BodyK env ret top regs m k M1 (M.setMem (top + c) v) := by
  obtain ⟨hB, hI, ⟨k1, k2, k3, k4⟩, k5, k6, hH, hn⟩ := h
  have hlay := env.layout
  have hnx := hB.1.1.2.1
  have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by
    have := c.isLt; rw [BitVec.toNat_add]; omega
  have hN := next_slot (X := M) (v := v) hlim hc1
  unfold SlotFree at hd
  refine ⟨bs_slot hO hlim hc1 hc2 hB, hI, ⟨k1.set (by omega), k2.set (by omega), k3.set (by omega),
    k4.set (by omega)⟩, k5.set (by omega), k6.set (by omega), fun a h1 h2 => ?_, by rw [hN]; exact hn⟩
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  exact hH a h1 h2

/-- **`BodyK` across a store into what the body allocated** (at or above `NEXT` at `M1`). -/
theorem bodyK_fresh {k : Nat} {M1 M : MachineState} {a v : Word} (hO : OwnedT env m top (regs .x12))
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hlo : (env.next M1).toNat ≤ a.toNat)
    (hhi : a.toNat + 8 ≤ (env.next M).toNat) (h : BodyK env ret top regs m k M1 M) :
    BodyK env ret top regs m k M1 (M.setMem a v) ∧ env.next (M.setMem a v) = env.next M := by
  have hlt := h.lt
  obtain ⟨hB, hI, ⟨k1, k2, k3, k4⟩, k5, k6, hH, hn⟩ := h
  have hlay := env.layout
  have hnx := hB.1.1.2.1
  obtain ⟨b, n1⟩ := base_fresh hO hB hlim (a := a) (v := v) (by omega) hhi
  refine ⟨⟨b, hI, ⟨k1.set (by omega), k2.set (by omega), k3.set (by omega), k4.set (by omega)⟩,
    k5.set (by omega), k6.set (by omega), fun x h1 h2 => ?_, by rw [n1]; exact hn⟩, n1⟩
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  exact hH x h1 h2

/-- **`BodyK` across a call writing nothing of the caller's.** -/
theorem bodyK_none {k : Nat} {M1 M X : MachineState} (hO : OwnedT env m top (regs .x12))
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (h : BodyK env ret top regs m k M1 M)
    (hf : env.Frame (top + 18446744073709550464#64) (fun _ => False) M X) (hc : X.code = M.code)
    (hs : env.Static X) (hk : ∀ a : Word, top + 18446744073709550464#64 ≤ a → X.getMem a = M.getMem a) :
    BodyK env ret top regs m k M1 X ∧
      ∀ a : Word, (a.toNat < (env.next M).toNat ∨ top.toNat - 1152 ≤ a.toNat) → X.getMem a = M.getMem a := by
  obtain ⟨hB, hI, ⟨k1, k2, k3, k4⟩, k5, k6, hH, hn⟩ := h
  obtain ⟨b, kk⟩ := base_none hO hB hlim hf hc hs hk
  have hf1 := hf.1
  have fr : ∀ {a b : Nat}, top.toNat - 1152 ≤ a → FR a b M X := fun ha x h1 _ => kk x (.inr (by omega))
  refine ⟨⟨b, hI, ⟨k1.trans (fr (by omega)), k2.trans (fr (by omega)), k3.trans (fr (by omega)),
    k4.trans (fr (by omega))⟩, k5.trans (fr (by omega)), k6.trans (fr (by omega)), fun x h1 h2 => ?_,
    by omega⟩, kk⟩
  rw [kk x (.inl (by omega))]
  exact hH x h1 h2

/-- The record's address, `S + (k << 6) + (k << 4)`. -/
theorem rec_eq (top : Word) (k : Nat) :
    top + 18446744073709551192#64 + (BitVec.ofNat 64 k <<< 6 + BitVec.ofNat 64 k <<< 4) =
      top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * k) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- At the record's address (label 482): `LInv`'s registers, `x10` the record, `BodyK`, `16 k` at `sp + 0xf8`. -/
def EInv1 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
    R .x24 = 9223372036854775800#64 ∧ R .x10 = top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * k) ∧ k < 3 ∧
    BodyK env ret top regs m k M1 M ∧ M.getMem (top + 18446744073709550712#64) = BitVec.ofNat 64 k <<< 4

set_option rv_sym.heap true in
/-- **The record's address** (labels 477 to 482). -/
theorem t1e_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) (k : Nat)
    (hnext : ∀ M1 R M, EInv1 env ret top regs m k M1 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 964, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, LInv env ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  obtain ⟨h2, h8, h9, h23, h24, hk3, hB, -⟩ := id hI
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x9 = top + 18446744073709551192#64 ∧
    R .x23 = BitVec.ofNat 64 k ∧ R .x24 = 9223372036854775800#64 := ⟨h2, h8, h9, h23, h24⟩
  have hK : BodyK env ret top regs m k M M :=
    ⟨hB, ⟨R, hI⟩, BKeep.refl, FR.refl, FR.refl, fun _ _ _ => rfl, le_refl _⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up hK
  clear hB h2 h8 h9 h23 h24 hI hK
  generalize hkw : BitVec.ofNat 64 k = kw at hR
  rv_introT hR
  rv_symT hp stop [964] with [hlim]
  subst hkw
  refine hnext M _ _ ?_
  refine ⟨rfl, rfl, rfl, rfl, rec_eq top k, hk3,
    bodyK_slot (c := 18446744073709550712#64) hC.tO hlim (by decide) (by decide) (by decide) hX.down, by rdf⟩

/-- Side `k`'s bus layout (`sp + 0x120 + 56 k`). -/
abbrev BLA (top : Word) (k : Nat) : Word := top + 18446744073709550752#64 + BitVec.ofNat 64 (56 * k)

/-- **A record word read** through `BodyK` (the sides lie in `BKeep`'s fourth range). -/
theorem rec_rd {k : Nat} {M1 M : MachineState} (h : BodyK env ret top regs m k M1 M) (hk : k < 3)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) {c : Nat} (hc : c ≤ 72) :
    M.getMem (top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * k) + BitVec.ofNat 64 c) = RW top k c M1 := by
  rw [BitVec.add_assoc (top + _), ← BitVec.ofNat_add]
  have e : (top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * k + c)).toNat = top.toNat - 424 + 80 * k + c := by
    rw [toNat_add_ofNat (by tn)]; tn
  exact h.2.2.1.2.2.2 _ (by omega) (by omega)

/-- **A bus layout word read** through `BodyK` (the bus layouts lie in `BKeep`'s third range). -/
theorem bl_rd {k : Nat} {M1 M : MachineState} (h : BodyK env ret top regs m k M1 M) (hk : k < 3)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) {c : Nat} (hc : c ≤ 48) :
    M.getMem (BLA top k + BitVec.ofNat 64 c) = M1.getMem (BLA top k + BitVec.ofNat 64 c) := by
  have e : (BLA top k + BitVec.ofNat 64 c).toNat = top.toNat - 864 + 56 * k + c := by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by tn)]; tn), toNat_add_ofNat (by tn)]; tn
  exact h.2.2.1.2.2.1 _ (by omega) (by omega)

/-- Side `k`'s bus layout pointer in its record (`SideOk`'s fourth conjunct). -/
theorem rec_bl {k : Nat} {M1 M : MachineState} (h : BodyK env ret top regs m k M1 M) (hk : k < 3)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) :
    M.getMem (top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * k) + 40#64) = BLA top k := by
  rw [rec_rd h hk hlim htop (c := 40) (by omega)]
  obtain ⟨R1, hI⟩ := h.2.1
  exact ((linv_lframe hI).2.2.2.2.1 k hk).2.2.2.1

/-- The frame words the first table's setup leaves for later: `16 k` at `sp + 0xf8`, the blocks' pointer at
    `sp + 0xa8`, the weights' length at `sp + 0x80`, `beta`'s high word at `sp + 0xb0`. -/
def SlA (top : Word) (k : Nat) (M1 M : MachineState) : Prop :=
  M.getMem (top + 18446744073709550712#64) = BitVec.ofNat 64 k <<< 4 ∧
    M.getMem (top + 18446744073709550632#64) = RW top k 24 M1 ∧
    M.getMem (top + 18446744073709550592#64) = RW top k 56 M1 ∧
    M.getMem (top + 18446744073709550640#64) = RW top k 72 M1

/-- After the record's reads (label 502): the bus layout `x18`, its first vector's length `x22` and its bytes `x27`,
    pointer `x9`; the fingerprints' pointer `x21` and length `x25`, the blocks' length `x20`, the weights' pointer
    `x19`, `beta`'s low word `x26`; `BodyK`, `SlA`. -/
def RInv1 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
    R .x24 = 9223372036854775800#64 ∧ k < 3 ∧ R .x18 = BLA top k ∧ R .x22 = vecLen M1 (BLA top k) ∧
    R .x27 = vecLen M1 (BLA top k) <<< 4 ∧ R .x9 = vecPtr M1 (BLA top k) ∧ R .x21 = RW top k 8 M1 ∧
    R .x25 = RW top k 16 M1 ∧ R .x20 = RW top k 32 M1 ∧ R .x19 = RW top k 48 M1 ∧ R .x26 = RW top k 64 M1 ∧
    BodyK env ret top regs m k M1 M ∧ SlA top k M1 M

set_option rv_sym.heap true in
/-- **The record's reads** (labels 482 to 502); a size overflow ends in `handle_error`. -/
theorem t1r_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needH : Nat} (hnH : 1152 + needH ≤ need)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState)
    (hnext : ∀ R M, RInv1 env ret top regs m k M1 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1004, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, EInv1 env ret top regs m k M1 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 964, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h23, h24, h10, hk3, hK, hf8⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hlay := env.layout
  have hna := hW.nextAddr_ge
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
    R .x24 = 9223372036854775800#64 ∧ R .x10 = top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * k) :=
    ⟨h2, h8, h23, h24, h10⟩
  have hB := hK.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hbl := rec_bl hK hk3 hlim htop
  have hblN : (BLA top k).toNat = top.toNat - 864 + 56 * k := by
    rw [toNat_add_ofNat (by tn)]; tn
  have hrN : (top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * k)).toNat = top.toNat - 424 + 80 * k := by
    rw [toNat_add_ofNat (by tn)]; tn
  have hX := PLift.up (And.intro hK hf8)
  clear hB h2 h8 h23 h24 h10 hK hf8
  generalize hrec : top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * k) = rec at hR hbl hrN
  have hrw : 0xa0000000 ≤ rec.toNat ∧ rec.toNat + 80 ≤ 0xc0000000 := by omega
  have hra : rec.toNat % 8 = 0 := by omega
  have hbw : 0xa0000000 ≤ (M.getMem (rec + 40#64)).toNat ∧ (M.getMem (rec + 40#64)).toNat + 56 ≤ 0xc0000000 := by
    rw [hbl]; omega
  have hba : (M.getMem (rec + 40#64)).toNat % 8 = 0 := by rw [hbl]; omega
  have rr : ∀ (X : MachineState) (c v : Word) (d : Nat), d ≤ 72 → 2 ^ 64 - 1152 ≤ c.toNat →
      c.toNat ≤ 2 ^ 64 - 904 → (X.setMem (top + c) v).getMem (rec + BitVec.ofNat 64 d) =
        X.getMem (rec + BitVec.ofNat 64 d) := fun X c v d hd h1 h2 => by
    have := c.isLt
    refine MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)
    rw [toNat_add_ofNat (by omega), BitVec.toNat_add]; omega
  have rb : ∀ (X : MachineState) (c v : Word) (d : Nat), d ≤ 48 → 2 ^ 64 - 1152 ≤ c.toNat →
      c.toNat ≤ 2 ^ 64 - 904 → (X.setMem (top + c) v).getMem (BLA top k + BitVec.ofNat 64 d) =
        X.getMem (BLA top k + BitVec.ofNat 64 d) := fun X c v d hd h1 h2 => by
    have := c.isLt
    have e1 : (BLA top k + BitVec.ofNat 64 d).toNat = top.toNat - 864 + 56 * k + d := by
      rw [toNat_add_ofNat (by omega), hblN]
    have e2 : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by rw [BitVec.toNat_add]; omega
    exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e1, e2]; omega))
  have hX' := PLift.up (And.intro hblN rb)
  clear hblN hrN rb
  rv_introT hR
  rv_symT hp stop [1004] with [hL, hlim] using [hhe]
  obtain ⟨hK, hf8⟩ := hX.down
  simp (disch := decide) only [rr]
  rw [hbl]
  simp (disch := decide) only [hX'.down.2]
  subst hrec
  refine hnext _ _ ⟨rfl, rfl, rfl, rfl, hk3, rfl, bl_rd hK hk3 hlim htop (c := 16) (by omega),
    by rw [bl_rd hK hk3 hlim htop (c := 16) (by omega)]; rfl, bl_rd hK hk3 hlim htop (c := 8) (by omega),
    rec_rd hK hk3 hlim htop (c := 8) (by omega), rec_rd hK hk3 hlim htop (c := 16) (by omega),
    rec_rd hK hk3 hlim htop (c := 32) (by omega), rec_rd hK hk3 hlim htop (c := 48) (by omega),
    rec_rd hK hk3 hlim htop (c := 64) (by omega), ?_, by rdf; exact hf8,
    by rds; exact rec_rd hK hk3 hlim htop (c := 24) (by omega),
    by rds; exact rec_rd hK hk3 hlim htop (c := 56) (by omega),
    by rds; exact rec_rd hK hk3 hlim htop (c := 72) (by omega)⟩
  refine bodyK_slot (c := 18446744073709550640#64) hC.tO hlim (by decide) (by decide) (by decide) ?_
  refine bodyK_slot (c := 18446744073709550592#64) hC.tO hlim (by decide) (by decide) (by decide) ?_
  exact bodyK_slot (c := 18446744073709550632#64) hC.tO hlim (by decide) (by decide) (by decide) hK

/-- `reserve`'s arguments, sealed: the stack pointer, the temporary header `sp + 0x3d0` holding `(n, buffer, 0)`
    with the buffer `BufT`, the additional `n`; `BaseM`. -/
@[irreducible] def RsPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (n : Word)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709550464#64 ∧ r .x10 = top + 18446744073709551440#64 ∧ r .x11 = n ∧
    M'.getMem (top + 18446744073709551440#64) = n ∧ M'.getMem (top + 18446744073709551456#64) = 0#64 ∧
    BufT env M' n (M'.getMem (top + 18446744073709551448#64)) 16 ∧ n.toNat * 16 < 2 ^ 63 ∧
    BaseM env ret top regs m M'

/-- After `reserve`, sealed: `BaseM`, the frame but the header's capacity and pointer kept, the function's heap
    kept, the header's capacity and pointer kept. -/
@[irreducible] def RsPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (_r : Reg → Word)
    (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  BaseM env ret top regs m m' ∧ FKeep top (top.toNat - 176) (top.toNat - 160) M' m' ∧ HKeep env m M' m' ∧
    m'.getMem (top + 18446744073709551440#64) = M'.getMem (top + 18446744073709551440#64) ∧
    m'.getMem (top + 18446744073709551448#64) = M'.getMem (top + 18446744073709551448#64)

/-- **`reserve`'s contract at the temporary header** (`sp + 0x3d0`), from `RsPre` to `RsPost`: no growth, as the
    capacity is the additional count. -/
theorem rs_sealed {p : Lprog (Op Reg) Reg} {j needR : Nat} (hrs : Runtime.ReserveT.ReserveSpecT env 8 16 p j needR)
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) (n : Word) :
    HoldsT env p j needR (RsPre env ret top regs m n) (RsPost env ret top regs m) GrowOut (Stop := AbortStop) := by
  have hsl : (top + 18446744073709551440#64).toNat = top.toNat - 176 := by tn
  have ec : rvCapAt (top + 18446744073709551440#64) = top + 18446744073709551440#64 := by
    simp only [rvCapAt, Layouts.RawVecInner.cap]; exact BitVec.add_zero _
  have ep : rvPtrAt (top + 18446744073709551440#64) = top + 18446744073709551448#64 := by
    simp only [rvPtrAt, Layouts.RawVecInner.ptr, BitVec.add_assoc]; rfl
  have el : top + 18446744073709551440#64 + 16#64 = top + 18446744073709551456#64 := by
    rw [BitVec.add_assoc]; rfl
  have ep8 : top + 18446744073709551440#64 + 8#64 = top + 18446744073709551448#64 := by
    rw [BitVec.add_assoc]; rfl
  refine Isa.TContract.mono hrs (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold RsPre at hcp
    obtain ⟨e2, e10, e11, h0, h16, hb, hk, hB⟩ := hcp
    obtain ⟨hw, ho, -, -⟩ := frs hO hB hlim htop (a := top + 18446744073709551440#64) (n := 24) (by omega)
      (by omega)
    unfold ReservePre GrowPre
    rw [e2, e10, ec, ep, Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq, el, h0, h16]
    have h24 : Layouts.Vec.byteSize = 24 := rfl
    have h16' : Layouts.RawVecInner.byteSize = 16 := rfl
    have own16 : env.Owned M' (top + 18446744073709550464#64) (top + 18446744073709551440#64) 16 :=
      ⟨ho.1.imp (fun h => by omega) id, by have := ho.2; omega⟩
    have hvt := GkrT.vecT_of hw (by rw [hsl]; omega) h0 (by rw [ep8]) (by rw [el, h16])
      (⟨hb, by simp, by omega⟩ : VecOk env M' _ _ _)
    rw [h24, h16']
    refine ⟨⟨ho, ⟨own16, by decide, by decide, by decide, ?_, by omega⟩, by simp⟩, hvt⟩
    rcases hb with hb | hb
    · exact .inl hb
    · exact .inr hb.2.1
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold RsPre at hcp
    obtain ⟨e2, e10, e11, h0, h16, -, hk, hB⟩ := hcp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold RsPost
    obtain ⟨⟨-, hkp, -⟩, -⟩ := hP
    rw [e10, e11, Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq, el, h0, h16] at hkp
    obtain ⟨k1, k2⟩ := hkp (by simp)
    simp only [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecPtr_eq, ep8] at k1 k2
    have ho : ∀ a, GrowOut r M' a → top.toNat - 176 ≤ a.toNat ∧ a.toNat < top.toNat - 160 := fun a h => by
      unfold GrowOut at h
      rw [e10, ec, ep] at h
      rcases h with h | h <;> rw [h]
      · rw [hsl]; omega
      · have : (top + 18446744073709551448#64).toNat = top.toNat - 168 := by tn
        rw [this]; omega
    refine ⟨base_post hO hB hlim hf hc hst
      (fun a h => .inl ⟨(ho a h).1.trans' (by omega), by have := ho a h; omega⟩)
      (sponge_keep hB hlim (fun a h1 h2 => ?_) fun a h => .inl ⟨(ho a h).1.trans' (by omega),
        by have := ho a h; omega⟩),
      fkeep_of (lo := top.toNat - 176) (hi := top.toNat - 160) hO hB hlim hf (fun a h => .inl (ho a h)),
      hkeep_of hO hB hlim hf (fun a h => .inl ((ho a h).1.trans' (by omega))), ?_, ?_⟩
    · rcases h1 with h1 | h1
      · exact hf.getMem_below_next hB.1.1.2.1 h1 h2
      · exact hf.getMem_above (by tn) h1 h2
    · rw [k1, h0]
    · exact k2

end Rv64mc.Proof.Bus.BusBalT
