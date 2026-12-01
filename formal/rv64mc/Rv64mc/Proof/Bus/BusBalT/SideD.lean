/-
  Rv64mc.Proof.Bus.BusBalT.SideD

  The side loop's body of `verify_bus_balance`, from `dot` to the block loop (template labels 649 to 674, or to 794
  with no block): `dot(T1, n1, T3, n3)` (`DotAnyPre`, the tables `OwnSlice` by `TabOk`), the block count
  `min(n2, blocks' length)`, the block loop's setup stores (`dot`'s value at `sp + 0x10`, `0x18`, the weights'
  cursor at `sp + 0x78`, their bound at `sp + 0x70`, the count at `sp + 0x88`).

  From here on `add_scaled` writes the forms, so the body's `HKeep` (the function's heap kept since the iteration's
  start) no longer holds: `DMem` keeps instead the claims at `LInv`'s snapshot (`Since`, `ClaimsT`, the claims'
  header) and the forms and totals at the current memory (`Pieces`), with the three tables by place alone
  (`TabOk`: nothing reads their values after `dot` but `E::sum`'s chain, which needs none).

  ## Main definitions

  * `SlT`, `SlL`, `FRD`, `DMem`, `BLInv`, `TlInv`

  ## Main results

  * `bodyK_low`, `dmem_of`, `dmem_none`, `dmem_slot`, `slT_keep`, `slL_keep`, `own_tab`, `sd_ok`
-/

import Rv64mc.Proof.Bus.BusBalT.SideT3L
import Rv64mc.Proof.Bus.BusBalT.SideDot

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

set_option hygiene false in
/-- Reads at `top + c` through stores at `top + d` (`d ≠ c` by `decide`), the address kept as written. -/
local macro "rds" : tactic => `(tactic|
  simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off])

/-- The frame words the tail reads (labels 782 to 842): the first table's pointer (`sp + 0x58`), length
    (`sp + 0x50`) and capacity (`sp + 0x30`), the second's length (`sp + 0x40`) and capacity (`sp + 0x28`) and
    pointer (`sp + 0x98`), the size bound (`sp + 0x20`), `16 k` (`sp + 0xf8`). -/
def SlT (top : Word) (k : Nat) (M1 M : MachineState) (t1 t2 : Word) : Prop :=
  M.getMem (top + 18446744073709550552#64) = t1 ∧ M.getMem (top + 18446744073709550544#64) = vecLen M1 (BLA top k) ∧
    M.getMem (top + 18446744073709550512#64) = vecLen M1 (BLA top k) ∧
    M.getMem (top + 18446744073709550528#64) = M1.getMem (BLA top k + 40#64) ∧
    M.getMem (top + 18446744073709550504#64) = M1.getMem (BLA top k + 40#64) ∧
    M.getMem (top + 18446744073709550616#64) = t2 ∧
    M.getMem (top + 18446744073709550496#64) = 9223372036854775800#64 ∧
    M.getMem (top + 18446744073709550712#64) = BitVec.ofNat 64 k <<< 4

/-- The frame words the block loop reads: `beta` (`sp + 0x90`, `sp + 0xb0`), the blocks' pointer (`sp + 0xa8`), the
    weights' length (`sp + 0x80`), cursor (`sp + 0x78`) and bound (`sp + 0x70`), the block count (`sp + 0x88`). -/
def SlL (top : Word) (k : Nat) (M1 M : MachineState) (cnt : Word) : Prop :=
  M.getMem (top + 18446744073709550608#64) = RW top k 64 M1 ∧
    M.getMem (top + 18446744073709550632#64) = RW top k 24 M1 ∧
    M.getMem (top + 18446744073709550640#64) = RW top k 72 M1 ∧
    M.getMem (top + 18446744073709550592#64) = RW top k 56 M1 ∧
    M.getMem (top + 18446744073709550584#64) = RW top k 48 M1 + 8#64 ∧
    M.getMem (top + 18446744073709550576#64) = RW top k 56 M1 + 1#64 ∧
    M.getMem (top + 18446744073709550600#64) = cnt

/-- The frame words of `SlT` and `SlL` agree: `[sp + 0x20, sp + 0x68)` and `[sp + 0x70, sp + 0x100)`. -/
def FRD (top : Word) (X Y : MachineState) : Prop :=
  FR (top.toNat - 1120) (top.toNat - 1048) X Y ∧ FR (top.toNat - 1040) (top.toNat - 896) X Y

theorem FRD.refl {top : Word} {X : MachineState} : FRD top X X := ⟨FR.refl, FR.refl⟩

theorem FRD.trans {top : Word} {X Y Z : MachineState} (h1 : FRD top X Y) (h2 : FRD top Y Z) : FRD top X Z :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- `FRD` across a store into a frame slot `top + c` apart from its ranges. -/
theorem FRD.slot {top : Word} {X Y : MachineState} {c v : Word} (h : FRD top X Y) (hlim : 1152 ≤ top.toNat)
    (hc1 : 18446744073709550464 ≤ c.toNat)
    (hd : (2 ^ 64 - c.toNat ≥ 1128 ∨ 2 ^ 64 - c.toNat ≤ 1048) ∧
      (2 ^ 64 - c.toNat ≥ 1048 ∨ 2 ^ 64 - c.toNat ≤ 896)) :
    FRD top X (Y.setMem (top + c) v) := by
  have := c.isLt
  have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by rw [BitVec.toNat_add]; omega
  exact ⟨h.1.set (by rw [e]; omega), h.2.set (by rw [e]; omega)⟩

/-- `FRD` across a call keeping what is at or above the frame's stack pointer. -/
theorem frd_call {top : Word} {X Y : MachineState}
    (h : ∀ a : Word, top + 18446744073709550464#64 ≤ a → Y.getMem a = X.getMem a) (hlim : 1152 ≤ top.toNat) :
    FRD top X Y := by
  have e : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
  exact ⟨fun x h1 _ => h x (Tactic.le_of_toNat (by omega)), fun x h1 _ => h x (Tactic.le_of_toNat (by omega))⟩

/-- **`SlT` kept** by `FRD`. -/
theorem slT_keep {top : Word} {k : Nat} {M1 X Y : MachineState} {t1 t2 : Word} (hlim : 1152 ≤ top.toNat)
    (h : FRD top X Y) (hS : SlT top k M1 X t1 t2) : SlT top k M1 Y t1 t2 := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hS
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1 _ (by tn) (by tn)]; exact a1
  · rw [h1 _ (by tn) (by tn)]; exact a2
  · rw [h1 _ (by tn) (by tn)]; exact a3
  · rw [h1 _ (by tn) (by tn)]; exact a4
  · rw [h1 _ (by tn) (by tn)]; exact a5
  · rw [h2 _ (by tn) (by tn)]; exact a6
  · rw [h1 _ (by tn) (by tn)]; exact a7
  · rw [h2 _ (by tn) (by tn)]; exact a8

/-- **`SlL` kept** by `FRD`. -/
theorem slL_keep {top : Word} {k : Nat} {M1 X Y : MachineState} {cnt : Word} (hlim : 1152 ≤ top.toNat)
    (h : FRD top X Y) (hS : SlL top k M1 X cnt) : SlL top k M1 Y cnt := by
  obtain ⟨-, h2⟩ := h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hS
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h2 _ (by tn) (by tn)]; exact a1
  · rw [h2 _ (by tn) (by tn)]; exact a2
  · rw [h2 _ (by tn) (by tn)]; exact a3
  · rw [h2 _ (by tn) (by tn)]; exact a4
  · rw [h2 _ (by tn) (by tn)]; exact a5
  · rw [h2 _ (by tn) (by tn)]; exact a6
  · rw [h2 _ (by tn) (by tn)]; exact a7

/-- **What side `k`'s body keeps from `dot` on**, from the iteration's start `M1` to `M`: `BaseM`, `LInv k` at
    `M1`, `BKeep`, `NEXT` no lower, the three tables by place, the claims at `LInv`'s snapshot `M0` (`NEXT` at the
    entry no higher, `Since`, `ClaimsT`, the claims' header), the forms and the totals (`Pieces`) at `M`. -/
def DMem (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 : Word) (M : MachineState) : Prop :=
  BaseM env ret top regs m M ∧ (∃ R1, LInv env ret top regs m k R1 M1) ∧ BKeep top M1 M ∧
    (env.next M1).toNat ≤ (env.next M).toNat ∧ TabOk env M1 M t1 (vecLen M1 (BLA top k)).toNat ∧
    TabOk env M1 M t2 (M1.getMem (BLA top k + 40#64)).toNat ∧ TabOk env M1 M t3 (RW top k 16 M1).toNat ∧
    ∃ M0, (env.next m).toNat ≤ (env.next M0).toNat ∧ Since env m M0 M ∧
      ClaimsT env M0 (top + 18446744073709550968#64) ∧ FR (top.toNat - 648) (top.toNat - 624) M0 M ∧
      Pieces env top (env.next M0) M (vecPtr M (top + 18446744073709551128#64))
        (vecLen M (top + 18446744073709551128#64)).toNat k

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- A word below `NEXT` at the entry is kept between two memories the function's frame relates to the entry. -/
theorem base_low {M X : MachineState} (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hM : BaseM env ret top regs m M) (hX : BaseM env ret top regs m X) {c : Word}
    (hc : c.toNat < (env.next m).toNat) : X.getMem c = M.getMem c := by
  have hlay := env.layout
  have hnm := hM.1.1.2.1
  have hnm0 := hM.1.1.1
  have nw : ∀ Y : MachineState, ¬ env.MayWrite top (Out regs m) m Y c := fun Y h => by
    rcases h with h | h | h | h
    · omega
    · omega
    · rw [h] at hc; omega
    · have := out_ge hC (by omega) h; omega
  rw [hX.1.1.2.2 c (nw X), hM.1.1.2.2 c (nw M)]

/-- **The body's words below `NEXT` at the iteration's start kept**: the function's by `HKeep`, the caller's by
    the function's frame. -/
theorem bodyK_low {k : Nat} {M1 M : MachineState} (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (h : BodyK env ret top regs m k M1 M) {c : Word}
    (hc : c.toNat < (env.next M1).toNat) : M.getMem c = M1.getMem c := by
  obtain ⟨R1, hI⟩ := h.2.1
  by_cases h1 : (env.next m).toNat ≤ c.toNat
  · exact h.2.2.2.2.2.1 c h1 hc
  · exact base_low hC hlim hI.2.2.2.2.2.2.1 h.1 (by omega)

/-- The forms' header words, kept by `BKeep`. -/
theorem forms_hdr {M1 M : MachineState} (hk : BKeep top M1 M) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) :
    vecPtr M (top + 18446744073709551128#64) = vecPtr M1 (top + 18446744073709551128#64) ∧
      vecLen M (top + 18446744073709551128#64) = vecLen M1 (top + 18446744073709551128#64) := by
  have hlay := env.layout
  have eF : (top + 18446744073709551128#64).toNat = top.toNat - 488 := by tn
  refine ⟨?_, FR.len hk.2.2.2 (by omega) (by omega) (by omega)⟩
  rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]
  exact hk.2.2.2 _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)

/-- **`DMem` and `SlT` from the three tables' state** (before `dot`). -/
theorem dmem_of {k : Nat} {M1 M : MachineState} {t1 t2 t3 : Word} (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (h : T3Mem env ret top regs m k M1 t1 t2 M)
    (h3 : TabOk env M1 M t3 (RW top k 16 M1).toNat) :
    DMem env ret top regs m k M1 t1 t2 t3 M ∧ SlT top k M1 M t1 t2 := by
  obtain ⟨hK, ⟨⟨a1, -, -, -⟩, -, c1, c2⟩, ⟨-, b2, b3, b4, b5, b6⟩, hT1, hT2⟩ := h
  have hlow : ∀ c : Word, c.toNat < (env.next M1).toNat → M.getMem c = M1.getMem c := fun c hc =>
    bodyK_low hC hlim hK hc
  obtain ⟨hB, ⟨R1, hI⟩, hk, fT, f68, -, hn⟩ := hK
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hBF, -, -, -, -, M0, hm0, hS0, hCl, hFc, hFS, hTO⟩ := id hI
  have hlay := env.layout
  have eT : (top + 18446744073709551104#64).toNat = top.toNat - 512 := by tn
  have hP : Pieces env top (env.next M0) M (vecPtr M1 (top + 18446744073709551128#64))
      (vecLen M1 (top + 18446744073709551128#64)).toNat k :=
    pieces_congr ⟨hFS, hBF, hTO⟩ hn (fun c hc => hlow c (hFS.1 c hc).2)
      (fun c h1 h2 => fT c (by omega) (by omega)) (f68 _ (by tn) (by tn))
  rw [← (forms_hdr hk hlim).1, ← (forms_hdr hk hlim).2] at hP
  exact ⟨⟨hB, ⟨R1, hI⟩, hk, hn, hT1, hT2, h3, M0, hm0,
    since_add hS0 hn (fun c hc => hlow c (by have := hS0.1; omega)),
    hCl, hFc.trans (hk.2.2.1.sub (by omega) (by omega)), hP⟩, c1, c2, b3, b6, b4, b5, b2, a1⟩

/-- **`DMem` across a call writing nothing of the caller's.** -/
theorem dmem_none {k : Nat} {M1 M X : MachineState} {t1 t2 t3 : Word} (hO : OwnedT env m top (regs .x12))
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (h : DMem env ret top regs m k M1 t1 t2 t3 M)
    (hf : env.Frame (top + 18446744073709550464#64) (fun _ => False) M X) (hc : X.code = M.code)
    (hs : env.Static X) (hk : ∀ a : Word, top + 18446744073709550464#64 ≤ a → X.getMem a = M.getMem a) :
    DMem env ret top regs m k M1 t1 t2 t3 X ∧
      ∀ a : Word, (a.toNat < (env.next M).toNat ∨ top.toNat - 1152 ≤ a.toNat) → X.getMem a = M.getMem a := by
  obtain ⟨hB, hI, hK, hn, hT1, hT2, hT3, M0, hm0, hS0, hCl, hFc, hP⟩ := h
  obtain ⟨b, kk⟩ := base_none hO hB hlim hf hc hs hk
  have hf1 := hf.1
  have hlay := env.layout
  have hnx := hB.1.1.2.1
  have fr : ∀ {a b : Nat}, top.toNat - 1152 ≤ a → FR a b M X := fun ha x h1 _ => kk x (.inr (by omega))
  have kF : BKeep top M X := ⟨fr (by omega), fr (by omega), fr (by omega), fr (by omega)⟩
  have eT : (top + 18446744073709551104#64).toNat = top.toNat - 512 := by tn
  have hP' := pieces_low hP hf1 (fun c hc => kk c (.inl hc)) (fun c h1 _ => kk c (.inr (by omega)))
    (kk _ (.inr (by tn)))
  rw [← (forms_hdr kF hlim).1, ← (forms_hdr kF hlim).2] at hP'
  exact ⟨⟨b, hI, hK.trans kF, by omega, hT1.mono hf1, hT2.mono hf1, hT3.mono hf1, M0, hm0,
    since_add hS0 hf1 (fun c hc => kk c (.inl (by have := hS0.1; omega))), hCl, hFc.trans (fr (by omega)), hP'⟩,
    kk⟩

/-- **`DMem` across a store into a free frame slot.** -/
theorem dmem_slot {k : Nat} {M1 M : MachineState} {t1 t2 t3 c v : Word} (hO : OwnedT env m top (regs .x12))
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hc1 : 18446744073709550464 ≤ c.toNat) (hc2 : c.toNat ≤ 18446744073709551504) (hd : SlotFree c.toNat)
    (h : DMem env ret top regs m k M1 t1 t2 t3 M) :
    DMem env ret top regs m k M1 t1 t2 t3 (M.setMem (top + c) v) := by
  obtain ⟨hB, hI, hK, hn, hT1, hT2, hT3, M0, hm0, hS0, hCl, hFc, hP⟩ := h
  have hlay := env.layout
  have hnx := hB.1.1.2.1
  have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by have := c.isLt; rw [BitVec.toNat_add]; omega
  have hN := next_slot (X := M) (v := v) hlim hc1
  unfold SlotFree at hd
  have kF : BKeep top M (M.setMem (top + c) v) :=
    ⟨FR.refl.set (by omega), FR.refl.set (by omega), FR.refl.set (by omega), FR.refl.set (by omega)⟩
  have eT : (top + 18446744073709551104#64).toNat = top.toNat - 512 := by tn
  have e68 : (top + 18446744073709550568#64).toNat = top.toNat - 1048 := by tn
  have hP' := pieces_low hP (by rw [hN])
    (fun c' hc' => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)))
    (fun c' h1 h2 => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)))
    (MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)))
  rw [← (forms_hdr kF hlim).1, ← (forms_hdr kF hlim).2] at hP'
  refine ⟨bs_slot hO hlim hc1 hc2 hB, hI, hK.trans kF, by rw [hN]; exact hn, hT1.mono (by rw [hN]),
    hT2.mono (by rw [hN]), hT3.mono (by rw [hN]), M0, hm0,
    since_add hS0 (by rw [hN]) (fun c' hc' => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
      have := hS0.1; omega))), hCl, hFc.set (by omega), hP'⟩

/-- A table by place is an `OwnSlice`. -/
theorem own_tab {M1 M : MachineState} {t top' : Word} {n : Nat} (h : TabOk env M1 M t n)
    (h1 : 0x10000000 ≤ (env.next M1).toNat) (h2 : (env.next M).toNat ≤ env.heapEnd.toNat) :
    OwnSlice env M top' t n :=
  h.imp_right fun ⟨a, b, c⟩ =>
    ⟨⟨.inl b, by have := env.heapEnd.isLt; omega⟩, .inl ⟨by omega, by omega⟩, c⟩

/-- The block loop's setup stores (labels 661 to 673): `dot`'s value at `sp + 0x10`, `sp + 0x18`, the weights'
    cursor at `sp + 0x78`, their bound at `sp + 0x70`, the count at `sp + 0x88`. -/
abbrev St5 (top : Word) (X : MachineState) (u v w1 w2 c : Word) : MachineState :=
  ((((X.setMem (top + 18446744073709550480#64) u).setMem (top + 18446744073709550488#64) v).setMem
    (top + 18446744073709550584#64) w1).setMem (top + 18446744073709550576#64) w2).setMem
    (top + 18446744073709550600#64) c

/-- **The memory facts after the block loop's setup stores.** -/
theorem sd_mem {k : Nat} {M1 M X : MachineState} {t1 t2 t3 u v w1 w2 c : Word}
    (hO : OwnedT env m top (regs .x12)) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hD : DMem env ret top regs m k M1 t1 t2 t3 X) (hS : SlT top k M1 X t1 t2) (fr : FRD top M X)
    (s90 : M.getMem (top + 18446744073709550608#64) = RW top k 64 M1)
    (sA : M.getMem (top + 18446744073709550632#64) = RW top k 24 M1)
    (sC : M.getMem (top + 18446744073709550640#64) = RW top k 72 M1)
    (sB : M.getMem (top + 18446744073709550592#64) = RW top k 56 M1)
    (hw1 : w1 = RW top k 48 M1 + 8#64) (hw2 : w2 = RW top k 56 M1 + 1#64) :
    DMem env ret top regs m k M1 t1 t2 t3 (St5 top X u v w1 w2 c) ∧ SlT top k M1 (St5 top X u v w1 w2 c) t1 t2 ∧
      SlL top k M1 (St5 top X u v w1 w2 c) c := by
  have hl : 1152 ≤ top.toNat := by omega
  refine ⟨?_, ?_, ?_⟩
  · refine dmem_slot (c := 18446744073709550600#64) hO hlim (by decide) (by decide) (by decide) ?_
    refine dmem_slot (c := 18446744073709550576#64) hO hlim (by decide) (by decide) (by decide) ?_
    refine dmem_slot (c := 18446744073709550584#64) hO hlim (by decide) (by decide) (by decide) ?_
    refine dmem_slot (c := 18446744073709550488#64) hO hlim (by decide) (by decide) (by decide) ?_
    exact dmem_slot (c := 18446744073709550480#64) hO hlim (by decide) (by decide) (by decide) hD
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hS
    exact ⟨by rds; exact a1, by rds; exact a2, by rds; exact a3, by rds; exact a4,
      by rds; exact a5, by rds; exact a6, by rds; exact a7, by rds; exact a8⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by rds⟩
    · rds; rw [fr.2 _ (by tn) (by tn)]; exact s90
    · rds; rw [fr.2 _ (by tn) (by tn)]; exact sA
    · rds; rw [fr.2 _ (by tn) (by tn)]; exact sC
    · rds; rw [fr.2 _ (by tn) (by tn)]; exact sB
    · rds; exact hw1
    · rds; exact hw2

/-- At the block loop's head (label 674), `j` of the `cnt` blocks done (`cnt` the least of the second table's
    length and the blocks'): the stack pointer, the result `x8`, `k` in `x23`, `j` in `x24`, `beta`'s low word in
    `x13`; `DMem`, the frame words. -/
def BLInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 cnt : Word) (j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧ k < 3 ∧
    R .x24 = BitVec.ofNat 64 j ∧ R .x13 = RW top k 64 M1 ∧ j < cnt.toNat ∧
    cnt.toNat ≤ (M1.getMem (BLA top k + 40#64)).toNat ∧ cnt.toNat ≤ (RW top k 32 M1).toNat ∧
    DMem env ret top regs m k M1 t1 t2 t3 M ∧ SlT top k M1 M t1 t2 ∧ SlL top k M1 M cnt

/-- At the tail's join (label 794): the stack pointer, the result `x8`, `k` in `x23`, the second table's length
    `x10`, the first's length `x11` and capacity `x13`, the values' length `x9`; `DMem`, `SlT`. -/
def TlInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 : Word) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧ k < 3 ∧
    R .x10 = M1.getMem (BLA top k + 40#64) ∧ R .x11 = vecLen M1 (BLA top k) ∧ R .x13 = vecLen M1 (BLA top k) ∧
    R .x9 = M1.getMem (top + 18446744073709550624#64) ∧ DMem env ret top regs m k M1 t1 t2 t3 M ∧
    SlT top k M1 M t1 t2

set_option rv_sym.heap true in
/-- **`dot` and the block loop's setup** (labels 649 to 674, or to 794 with no block). -/
theorem sd_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nD : Nat} (hnD : 1152 + nD ≤ need)
    (hdot : HoldsT env p L.dot.idx nD (DotAnyPre env) (fun _ _ _ _ => True) (Stop := AbortStop))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 : Word)
    (hloop : ∀ t3 cnt R M, BLInv env ret top regs m k M1 t1 t2 t3 cnt 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1348, ret, top⟩ :: rest, R, M⟩)
    (htail : ∀ t3 R M, TlInv env ret top regs m k M1 t1 t2 t3 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1588, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, T3Inv env ret top regs m k M1 t1 t2 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1298, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h23, hk3, h13, hT, hT3⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have htop := hW.top_le
  obtain ⟨hD, hS⟩ := dmem_of hC hlim hT hT3
  obtain ⟨hK, ⟨⟨-, sA, sB, sC⟩, ⟨-, s100, s78⟩, -, -⟩, ⟨s90, -⟩, hT1, -⟩ := hT
  have hge : 268435456 ≤ (env.next M1).toNat := by have := hW.next_ge; have := hK.lt; omega
  have hnx := hK.1.1.1.2.1
  have o1 : OwnSlice env M (top + 18446744073709550464#64) t1 (vecLen M1 (BLA top k)).toNat :=
    own_tab hT1 hge hnx
  have o3 : OwnSlice env M (top + 18446744073709550464#64) (R .x12) (RW top k 16 M1).toNat :=
    own_tab hT3 hge hnx
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
      R .x13 = RW top k 16 M1 := ⟨h2, h8, h23, h13⟩
  have hB := hD.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have e58 : M.getMem (top + 18446744073709550552#64) = t1 := hS.1
  have e50 : M.getMem (top + 18446744073709550544#64) = vecLen M1 (BLA top k) := hS.2.1
  have hX := PLift.up (And.intro hD hS)
  clear hB h2 h8 h23 h13 hK hT1 hT3 hD hS
  rv_introT hR
  rv_symT hp stop [1348, 1588] with [hL, hlim] using [hdot]
  · exact o3
  all_goals
    obtain ⟨hD, hS⟩ := hX.down
    obtain ⟨d1, -⟩ := dmem_none hC.tO hlim hD hret1_14 hret1_16 hret1_15 keep1_1
    have fr1 : FRD top M m1 := frd_call keep1_1 (by omega)
    have g40 := hS.2.2.2.1
    have g30 := hS.2.2.1
    have gA0 := hD.2.2.1.1 (top + 18446744073709550624#64) (by tn) (by tn)
    rw [g40] at hc_1
  · rw [g40, e50, g30, gA0]
    exact htail _ _ _ ⟨rfl, rfl, rfl, hk3, rfl, rfl, rfl, rfl, d1, slT_keep (by omega) fr1 hS⟩
  · rw [s100] at hc_1
    rw [g40] at hc ⊢
    rw [s90]
    obtain ⟨q1, q2, q3⟩ := sd_mem (u := r1 .x10) (v := r1 .x11)
      (w1 := M.getMem (top + 18446744073709550584#64) + 8#64)
      (w2 := M.getMem (top + 18446744073709550592#64) + 1#64) (c := M1.getMem (BLA top k + 40#64)) hC.tO hlim d1
      (slT_keep (by omega) fr1 hS) fr1 s90 sA sC sB (by rw [s78]) (by rw [sB])
    refine hloop _ _ _ _ ⟨rfl, rfl, rfl, hk3, rfl, rfl, ?_, le_refl _, le_of_lt (BitVec.lt_def.mp hc_1), q1, q2, q3⟩
    exact Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  · rw [g40, e50, g30, gA0]
    exact htail _ _ _ ⟨rfl, rfl, rfl, hk3, rfl, rfl, rfl, rfl, d1, slT_keep (by omega) fr1 hS⟩
  · rw [s100] at hc_1 hc ⊢
    rw [s90]
    obtain ⟨q1, q2, q3⟩ := sd_mem (u := r1 .x10) (v := r1 .x11)
      (w1 := M.getMem (top + 18446744073709550584#64) + 8#64)
      (w2 := M.getMem (top + 18446744073709550592#64) + 1#64) (c := RW top k 32 M1) hC.tO hlim d1
      (slT_keep (by omega) fr1 hS) fr1 s90 sA sC sB (by rw [s78]) (by rw [sB])
    refine hloop _ _ _ _ ⟨rfl, rfl, rfl, hk3, rfl, rfl, ?_, BitVec.le_def.mp hc_1, le_refl _, q1, q2, q3⟩
    exact Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl))

/-- **The body's start through `dot`**: from `LInv k` (label 477) to the block loop's head (`BLInv`, label 674) or
    the tail's join (`TlInv`, label 794), or the guest's abort. -/
theorem side_d (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH needR needE nD : Nat} (hnA : 1152 + needA ≤ need) (hnH : 1152 + needH ≤ need)
    (hnR : 1152 + needR ≤ need) (hnE : 1152 + needE ≤ need) (hnD : 1152 + nD ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA) (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hrs : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (heq : Multilinear.EqAboveT.specT env p L.eqAbove.idx needE)
    (hdot : HoldsT env p L.dot.idx nD (DotAnyPre env) (fun _ _ _ _ => True) (Stop := AbortStop))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat)
    (hloop : ∀ M1 t1 t2 t3 cnt R M, BLInv env ret top regs m k M1 t1 t2 t3 cnt 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1348, ret, top⟩ :: rest, R, M⟩)
    (htail : ∀ M1 t1 t2 t3 R M, TlInv env ret top regs m k M1 t1 t2 t3 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1588, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, LInv env ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩ :=
  side_t3 env p i L hp hL hnA hnH hnR hnE hal hhe hrs heq hstop hstk h16 hW hC k fun M1 t1 t2 =>
    sd_ok env p i L hp hL hnD hdot hstop hstk h16 hW hC k M1 t1 t2 (hloop M1 t1 t2) (htail M1 t1 t2)

end Rv64mc.Proof.Bus.BusBalT
