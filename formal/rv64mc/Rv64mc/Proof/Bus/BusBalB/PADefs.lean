/-
  Rv64mc.Proof.Bus.BusBalB.PADefs

  What part A of `verify_bus_balance`'s no-abort proof (`BusBalB.PartA`, instructions 14 to 266) shares: its
  callees' second contracts in their `Table` theorems' forms, the running budget, the heap kept below `NEXT` (`HK`),
  the three bus layouts with their placements' blocks below `NEXT` (`BLK`, what `LayM` needs at the end), the stream
  `Placed` at every part's memory (`sp_at`), and `bus_layout`'s sealed contract with no abort (`bl_sealedB`), whose
  framework sizes and blocks are the Model layout's (`Ent` at its three calls, `ent_at`).

  ## Main definitions

  * `BlW`, `GbW`, `GcW`, `SaW`, `SmW`, `GkW`, `NssW`, `NsW`, `TmW`, `FrW`, `CcW`, `GoW`, `ImW`
  * `blN`, `cBl`, `cGk`, `cSc`, `cC1`, `cC2`, `HK`, `PlLive`, `BLOneK`, `BLK`
  * `slotOf`, `fwOf`, `bsOf`, `BlPreB`, `BlPostB`

  ## Main results

  * `c_valsA`, `cC2_le`, `gk_le`, `HK.trans`, `HK.set`, `hk_frame`, `BLOneK.keep`, `BLK.keep`, `BLK.blm`,
    `sp_at`, `ent_at`, `bl_sealedB`
-/

import Rv64mc.Proof.Bus.BusBalB.Defs
import Rv64mc.Proof.Bus.BusLayoutBF
import Rv64mc.Proof.Bus.GkrBV
import Rv64mc.Proof.Transcript.NextScalarsEB
import Rv64mc.Proof.Transcript.SamplesB
import Rv64mc.Proof.Transcript.SampleB
import Rv64mc.Proof.Transcript.GrindCheckB
import Rv64mc.Proof.Transcript.NextScalarB
import Rv64mc.Proof.Bus.TryMapB
import Rv64mc.Proof.Bus.ClaimsFromB
import Rv64mc.Proof.Bus.ColumnClaimB
import Rv64mc.Proof.Runtime.GrowOneB
import Rv64mc.Proof.Layout.LayoutOkModel

namespace Rv64mc.Proof.Bus.BusBalB.PA

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Bus.GkrT (HKeep)
open Rv64mc.Proof.Bus.BusBalT
open LeanVM.Protocol.Verifier (BusBlock)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-! ## The callees' second contracts (the `Table` theorems' forms) -/

/-- `bus_layout` with no abort and its value (`BoolB2c6PA.busLayoutBFE`). -/
abbrev BlW := BusLayoutBF.SpecBF

/-- `bus_grinding_bits` with its heap use (`BoolB2c6PA.busGrindingBitsW`). -/
def GbW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need Spec.Bus.BusGrindingBits.Pre
    (fun r m r' m' => Spec.Bus.BusGrindingBits.Post r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)

/-- `grind_check` with no abort (`BoolB1c.grindCheckW`). -/
def GcW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Transcript.GrindCheckB.PreBP env)
    (fun r m r' m' => Transcript.GrindCheckB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
    GrindCheck.Out

/-- `samples` with no abort (`BoolB1c.samplesW`). -/
def SaW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Transcript.SamplesB.PreB env)
    (fun r m r' m' => Transcript.SamplesB.PostB env r m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Transcript.SamplesB.samplesBudget r m)
    (NextScalar.Out Layouts.Vec.byteSize)

/-- `Sponge::sample` with no abort (`BoolB1c.sampleW`). -/
def SmW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Transcript.SampleT.PreT env)
    (fun r m r' m' => Transcript.SampleB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
    Sample.Out

/-- `verify_gkr_grand_products` with no abort and its values' length (`BoolB2c3.verifyGkrWV`). -/
def GkW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (GkrB.PreB env)
    (fun r m r' m' => GkrBV.PostBV env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + GkrB.gkBudget r m)
    GkrT.Out

/-- `next_scalars` with no abort and its length the count (`BoolB2b2.nextScalarsWE`). -/
def NssW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Transcript.NextScalarsB.PreB env)
    (fun r m r' m' => Transcript.NextScalarsEB.PostE env r m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Transcript.NextScalarsB.nsBudget r m)
    (NextScalar.Out Layouts.ResultVecE.byteSize)

/-- `next_scalar` with no abort (`BoolB1c.nextScalarW`). -/
def NsW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Transcript.NextScalarB.PreBP env)
    (fun r m r' m' => Transcript.NextScalarB.PostB env r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
    (NextScalar.Out Layouts.ResultE.byteSize)

/-- `try_map` with no abort (`BoolB1a4.tryMapClaimsW`). -/
def TmW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (TryMapB.PreB env)
    (fun regs m r' m' => TryMapT.PostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + TryMapB.tmBudget regs m)
    (fun regs _ => InRange (regs .x10) (2 * Layouts.ColumnClaim.byteSize))

/-- `Vec<ColumnClaim>::from` with no abort (`BoolB1a3.claimsFromW`). -/
def FrW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (ClaimsFromB.FromPreB env)
    (fun regs m r' m' => ClaimsFromT.FromPostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + ClaimsFromB.claimsBudget regs m) SretVecOut

/-- The claim closure with no abort (`BoolB2c.columnClaimW`). -/
def CcW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (ColumnClaimB.ClaimPreB env)
    (fun regs m r' m' => ColumnClaimT.ClaimPostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + ColumnClaimB.claimBudget regs m)
    (fun regs _ => InRange (regs .x10) Layouts.ColumnClaim.byteSize)

/-- `RawVec<ColumnClaim>::grow_one` with no abort (`BoolB1a2.growOneColumnClaimW`). -/
def GoW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Runtime.GrowOneB.GrowOnePreB env Layouts.ColumnClaim.byteAlign Layouts.ColumnClaim.byteSize)
    (fun regs m r' m' => Runtime.GrowOneB.GrowOnePostB env Layouts.ColumnClaim.byteSize regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat +
        Runtime.GrowOneB.growOneBudget Layouts.ColumnClaim.byteSize regs m)
    GrowOut

/-- `index_mle` with its heap use (`BoolB1b.indexMleW`). -/
def ImW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ xs, HoldsT env p i need (Multilinear.IndexMleOwnT.PreT env xs)
    (fun r m r' m' => Spec.Multilinear.IndexMle.Post xs r m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)

/-! ## The budget -/

/-- One `bus_layout`'s charge, at most `1027` sizes (`LayoutBounds.counts`). -/
def blN : Nat := 74050
/-- After the three bus layouts. -/
def cBl : Nat := 3 * blN
/-- After `samples(16)` and the batched GKR at a depth below `64`. -/
def cGk : Nat := cBl + 1184 + GkrB.gk 63
/-- After `next_scalars(2)`. -/
def cSc : Nat := cGk + 565
/-- After `try_map` (`log_memory` at most `30`) and `From`. -/
def cC1 : Nat := cSc + 974 + 103
/-- After the two claim closures (`log_memory`, `log_bytecode` at most `30`) and two `grow_one`s (at a capacity of
    `2` and `3`). -/
def cC2 : Nat := cC1 + 487 + 727 + 487 + 871

theorem gk63 : GkrB.gk 63 = 60311593 := by
  unfold GkrB.gk; rw [(GkrB.c_vals 63).2.2.2.2.2.2.2.2]

theorem c_valsA : blN = 74050 ∧ cBl = 222150 ∧ cGk = 60534927 ∧ cSc = 60535492 ∧ cC1 = 60536569 ∧
    cC2 = 60539141 := by
  unfold cC2 cC1 cSc cGk cBl blN; rw [gk63]; omega

/-- **Part A's charges fit its allowance.** -/
theorem cC2_le : cC2 ≤ cA := by rw [c_valsA.2.2.2.2.2, c_vals.1]; omega

/-- `gk` grows with the depth. -/
theorem gk_le {d : Nat} (h : d < 64) : GkrB.gk d ≤ GkrB.gk 63 := by
  have h1 := (GkrB.c_vals d).2.2.2.2.2.2.2.2
  have h2 := (GkrB.c_vals 63).2.2.2.2.2.2.2.2
  have : d * GkrB.pL d ≤ 63 * GkrB.pL 63 := Nat.mul_le_mul (by omega) (by omega)
  unfold GkrB.gk; omega

/-! ## The heap below `NEXT` kept -/

/-- **Every word below `NEXT` at `M` kept in `X`**, `NEXT` no lower. -/
def HK (env : Env) (M X : MachineState) : Prop :=
  (env.next M).toNat ≤ (env.next X).toNat ∧ ∀ a : Word, a.toNat < (env.next M).toNat → X.getMem a = M.getMem a

theorem HK.refl {env : Env} {M : MachineState} : HK env M M := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem HK.trans {env : Env} {M X Y : MachineState} (h1 : HK env M X) (h2 : HK env X Y) : HK env M Y :=
  ⟨Nat.le_trans h1.1 h2.1, fun a ha => (h2.2 a (by have := h1.1; omega)).trans (h1.2 a ha)⟩

/-- `HK` across a store at or above the stack's limit. -/
theorem HK.set {env : Env} {M X : MachineState} {a v : Word} (h : HK env M X) (hn : (env.next X).toNat ≤
    env.heapEnd.toNat) (ha : env.stackLimit.toNat ≤ a.toNat) : HK env M (X.setMem a v) := by
  have hl := env.layout
  have e : env.next (X.setMem a v) = env.next X := GkrT.next_set (.inr (by omega))
  refine ⟨by rw [e]; exact h.1, fun b hb => ?_⟩
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by have := h.1; omega))]
  exact h.2 b hb

/-- **`HK` from a call's frame** writing nothing below the heap's end but what it allocates. -/
theorem hk_frame {env : Env} {sp : Word} {out' : Word → Prop} {M X : MachineState}
    (hf : env.Frame sp out' M X) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hout : ∀ a, out' a → env.heapEnd.toNat ≤ a.toNat) : HK env M X :=
  ⟨hf.1, fun a ha => hf.getMem_below_next hnx ha fun h => by have := hout a h; omega⟩

/-! ## The bus layouts kept -/

/-- **A placements' block below `NEXT`**, unless empty. -/
def PlLive (env : Env) (M : MachineState) (Q : Word) (n : Nat) : Prop :=
  n = 0 ∨ Q.toNat + 16 * n ≤ (env.next M).toNat

/-- **One bus layout at `S`, kept**: `BLOne` and both placements' blocks below `NEXT`. -/
def BLOneK (env : Env) (M : MachineState) (S : Word) (fw : List Nat) (bs : List BusBlock) : Prop :=
  BLOne M S fw bs ∧ PlLive env M (vecPtr M S) (Model.busLayoutRust fw bs).framework.length ∧
    PlLive env M (vecPtr M (S + 24#64)) (Model.busLayoutRust fw bs).tables.length

/-- **The three bus layouts, kept.** -/
def BLK (env : Env) (top : Word) (l : Model.LayoutRust) (M : MachineState) : Prop :=
  BLOneK env M (top + 18446744073709550752#64) [0, l.logMemory, l.logBytecode] l.push ∧
    BLOneK env M (top + 18446744073709550808#64) [0, l.logMemory, l.logBytecode] l.pull ∧
    BLOneK env M (top + 18446744073709550864#64) [] l.count

theorem BLK.blm {env : Env} {top : Word} {l : Model.LayoutRust} {M : MachineState} (h : BLK env top l M) :
    BLM top l M :=
  ⟨h.1.1, h.2.1.1, h.2.2.1⟩

/-- Placements read through `HK`. -/
theorem plW_keep {env : Env} {M X : MachineState} {Q : Word} {ps : List Model.PlacementRust}
    (h : BusLayoutW.PlW M Q ps) (hL : PlLive env M Q ps.length) (hk : HK env M X) : BusLayoutW.PlW X Q ps := by
  refine ⟨h.1, fun j hj => ?_⟩
  have h1 := h.1
  rcases hL with hL | hL
  · omega
  have e0 : (Q + BitVec.ofNat 64 (16 * j)).toNat = Q.toNat + 16 * j := toNat_add_ofNat (by omega)
  have e8 : (Q + BitVec.ofNat 64 (16 * j + 8)).toNat = Q.toNat + 16 * j + 8 := toNat_add_ofNat (by omega)
  rw [hk.2 _ (by rw [e0]; omega), hk.2 _ (by rw [e8]; omega)]
  exact h.2 j hj

/-- **`BLOneK` kept** by a memory agreeing on its 56 header bytes and keeping the heap below `NEXT`. -/
theorem BLOneK.keep {env : Env} {M X : MachineState} {S : Word} {fw : List Nat} {bs : List BusBlock}
    (h : BLOneK env M S fw bs) (hS : S.toNat + 56 < 2 ^ 64)
    (hh : ∀ b : Word, S.toNat ≤ b.toNat → b.toNat < S.toNat + 56 → X.getMem b = M.getMem b)
    (hk : HK env M X) : BLOneK env X S fw bs := by
  obtain ⟨⟨p1, p2, p3⟩, l1, l2⟩ := h
  have e8 : vecPtr X S = vecPtr M S := hh _ (by simp only [Layouts.Vec.ptr]; rw [toNat_add_ofNat (by omega)]; omega)
    (by simp only [Layouts.Vec.ptr]; rw [toNat_add_ofNat (by omega)]; omega)
  have e32 : vecPtr X (S + 24#64) = vecPtr M (S + 24#64) := by
    unfold vecPtr
    simp only [Layouts.Vec.ptr, BitVec.add_assoc, BitVec.reduceAdd]
    exact hh _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  have e48 : X.getMem (S + 48#64) = M.getMem (S + 48#64) :=
    hh _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  have n := hk.1
  refine ⟨⟨by rw [e8]; exact plW_keep p1 l1 hk, by rw [e32]; exact plW_keep p2 l2 hk, by rw [e48]; exact p3⟩,
    ?_, ?_⟩
  · rw [e8]; rcases l1 with l1 | l1; exact .inl l1; exact .inr (by omega)
  · rw [e32]; rcases l2 with l2 | l2; exact .inl l2; exact .inr (by omega)

/-- **`BLK` kept** by a memory agreeing on the frame's `[sp + 0x120, sp + 0x1c8)` and keeping the heap below
    `NEXT`. -/
theorem BLK.keep {env : Env} {top : Word} {l : Model.LayoutRust} {M X : MachineState} (h : BLK env top l M)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hh : FR (top.toNat - 1152 + 288) (top.toNat - 1152 + 456) M X) (hk : HK env M X) : BLK env top l X :=
  ⟨h.1.keep (by tn) (fun b h1 h2 => hh b (by revert h1; tn) (by revert h2; tn)) hk,
    h.2.1.keep (by tn) (fun b h1 h2 => hh b (by revert h1; tn) (by revert h2; tn)) hk,
    h.2.2.keep (by tn) (fun b h1 h2 => hh b (by revert h1; tn) (by revert h2; tn)) hk⟩

/-! ## The stream `Placed` -/

/-- **The stream `Placed` at every part's memory**, from the entry's through `BaseM`'s frame. -/
theorem sp_at {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} (hCB : CtxB env top regs m)
    (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) :
    StreamPlaced env M (regs .x12) := by
  have hlay := env.layout
  have hnx := le_trans hB.1.1.1 hB.1.1.2.1
  obtain ⟨⟨hO1, hO2⟩, ⟨hP1, hP2⟩⟩ := id hC.tO
  have hA := hC.tT.2.2.1
  have hS := hC.apST
  have hSP := hC.apSP
  have ha := hC.tT.2.1.lt
  have hq := hC.tT.2.2.2.2.1.lt
  have hlt := hC.lts (by omega)
  have hTt := hC.hT
  have hSt := hC.hS
  unfold Apart at hA hS hSP
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at hA hS hSP hO1 hO2 hP1 hP2 ha hq
  have h336 : (regs .x12 + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat = (regs .x12).toNat + 336 :=
    toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)
  refine Transcript.TranscriptOkB.StreamPlaced.frame hCB.sp hC.tO hB.1.1 hnx (by omega) ?_ fun k hk => ?_
  · simp only [Out, InRange, Layouts.Sponge.byteSize, not_or]
    rw [toNat_add_ofNat (by omega)]
    refine ⟨by omega, by omega, fun h => ?_⟩
    have := congrArg BitVec.toNat h
    rw [h336, toNat_add_ofNat (by omega)] at this
    omega
  · simp only [Out, InRange, Layouts.Sponge.byteSize, not_or]
    rw [toNat_add_ofNat (by omega)]
    refine ⟨by omega, by omega, fun h => ?_⟩
    have := congrArg BitVec.toNat h
    rw [h336, toNat_add_ofNat (by omega)] at this
    omega

/-! ## `bus_layout`'s three calls -/

/-- The `k`-th bus layout's slot, `top + slotOf k`. -/
def slotOf : Nat → Word
  | 0 => 18446744073709550752#64
  | 1 => 18446744073709550808#64
  | _ => 18446744073709550864#64

/-- The `k`-th bus layout's framework sizes. -/
def fwOf (l : Model.LayoutRust) : Nat → List Nat
  | 0 => [0, l.logMemory, l.logBytecode]
  | 1 => [0, l.logMemory, l.logBytecode]
  | _ => []

/-- The `k`-th bus layout's blocks. -/
def bsOf (l : Model.LayoutRust) : Nat → List BusBlock
  | 0 => l.push
  | 1 => l.pull
  | _ => l.count

/-- The slots are apart. -/
theorem slotOf_inj {top : Word} {j k : Nat} (hj : j < 3) (hk : k < 3) (h : top + slotOf j = top + slotOf k) :
    j = k := by
  have e := (BitVec.add_right_inj top).1 h
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> first | rfl | exact absurd e (by decide)

/-- **A side's blocks as `bus_layout`'s `Ent` reads them**, at a memory with `BaseM`: their count the header's
    length word, their `log_rows` at word `3` of each 48-byte block at the header's pointer. -/
theorem blocks_ent {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {c : Nat}
    {bs : List BusBlock} (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hB : BaseM env ret top regs m M)
    (hb : Spec.Bus.BlocksAt env m (regs .x11 + BitVec.ofNat 64 c) bs) :
    bs.length = (m.getMem (regs .x11 + BitVec.ofNat 64 (c + 16))).toNat ∧ (∀ b ∈ bs, b.logRows < 2 ^ 64) ∧
      ∀ j (h : j < bs.length), M.getMem (m.getMem (regs .x11 + BitVec.ofNat 64 (c + 8)) +
        BitVec.ofNat 64 (48 * j + 24)) = BitVec.ofNat 64 bs[j].logRows := by
  obtain ⟨ptr, cap, hV, hL⟩ := hb
  have hw := hC.lay.1.lt
  have hn := (env.next m).isLt
  unfold Env.Live at hL
  simp only [Layouts.BusBlock.byteSize] at hL
  have e8 : m.getMem (regs .x11 + BitVec.ofNat 64 (c + 8)) = ptr := by
    rw [← hV.ptr_eq, vecPtr, BitVec.add_assoc, ← BitVec.ofNat_add]
  have e16 : m.getMem (regs .x11 + BitVec.ofNat 64 (c + 16)) = BitVec.ofNat 64 bs.length := by
    rw [← hV.len_eq, vecLen, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨by rw [e16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], fun b hb' => ?_, fun j hj => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb'
    exact (hV.elems k hk).2.2.1
  · rw [e8]
    have hE := (hV.elems j hj).2.1
    simp only [Layouts.BusBlock.byteSize, Layouts.BusBlock.log_rows] at hE
    have e : ptr + BitVec.ofNat 64 (48 * j) + 24#64 = ptr + BitVec.ofNat 64 (48 * j + 24) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e] at hE
    rw [keep_low hC hlim hB (by rw [toNat_add_ofNat (by omega)]; omega)]
    exact hE

/-- **The framework sizes `[0, log_memory, log_bytecode]` at `sp + 0x108`.** -/
def FwW (top : Word) (l : Model.LayoutRust) (M : MachineState) : Prop :=
  WordsAt M (top + 18446744073709550728#64) (BusLayoutW.fwW [0, l.logMemory, l.logBytecode])

/-- `FwW` from its three words. -/
theorem fwW_of {top : Word} {l : Model.LayoutRust} {M : MachineState} (hlim : 1152 ≤ top.toNat)
    (h0 : M.getMem (top + 18446744073709550728#64) = 0#64)
    (h1 : M.getMem (top + 18446744073709550736#64) = BitVec.ofNat 64 l.logMemory)
    (h2 : M.getMem (top + 18446744073709550744#64) = BitVec.ofNat 64 l.logBytecode) : FwW top l M := by
  refine ⟨by simp only [List.length_map, List.length_cons, List.length_nil]; tn, fun k hk => ?_⟩
  simp only [List.length_map, List.length_cons, List.length_nil] at hk
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · simpa using h0
  · simpa [BitVec.add_assoc] using h1
  · simpa [BitVec.add_assoc] using h2

/-- `FwW` kept by a memory agreeing on its 24 bytes. -/
theorem FwW.keep {top : Word} {l : Model.LayoutRust} {M X : MachineState} (h : FwW top l M)
    (hk : FR (top.toNat - 888) (top.toNat - 864) M X) (hlim : 1152 ≤ top.toNat) : FwW top l X := by
  refine WordsAt.keep h fun b hb => hk b ?_ ?_ <;> unfold InRange at hb <;>
    simp only [List.length_map, List.length_cons, List.length_nil] at hb <;> revert hb <;> tn

/-- The sizes' count at most `1027`. -/
theorem n_le {env : Env} {M : MachineState} {r : Reg → Word} {l : Model.LayoutRust} {k : Nat}
    (hE : BusLayoutW.Ent env M r (fwOf l k) (bsOf l k)) (hk : k < 3)
    (hcnt : ∀ k, k < 3 → (bsOf l k).length ≤ 1024) : (r .x14).toNat + (r .x12).toNat ≤ 1027 := by
  have h1 := hE.1
  have h2 := hE.2.2.2.2.1
  have h3 := hcnt k hk
  have h4 : (fwOf l k).length ≤ 3 := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> simp [fwOf]
  omega

/-- `bus_layout`'s arguments with no abort, sealed: `BlPre`, the heap holding `blN`, and the call one of the three
    (`k`), its sizes and blocks the Model layout's (`Ent`). -/
@[irreducible] def BlPreB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (l : Model.LayoutRust) (r : Reg → Word) (M' : MachineState) : Prop :=
  BlPre env ret top regs m r M' ∧ (env.next M').toNat + blN ≤ env.heapEnd.toNat ∧
    ∃ k, k < 3 ∧ r .x10 = top + slotOf k ∧ BusLayoutW.Ent env M' r (fwOf l k) (bsOf l k)

/-- After `bus_layout` with no abort, sealed: `BlPost`, `NEXT` at most `blN` higher, the heap below `NEXT` and the
    transcript's tag kept, the value of the call's side. -/
@[irreducible] def BlPostB (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (l : Model.LayoutRust) (r : Reg → Word) (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  BlPost env ret top regs m r M' r' m' ∧ (env.next m').toNat ≤ (env.next M').toNat + blN ∧ HK env M' m' ∧
    m'.getMem (regs .x12) = M'.getMem (regs .x12) ∧
    ∀ k, k < 3 → r .x10 = top + slotOf k → BusLayoutBF.PostV (fwOf l k) (bsOf l k) r M' r' m'

/-- **`bus_layout`'s contract with no abort at its calls**, from `BlPreB` to `BlPostB`. -/
theorem bl_sealedB {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState} {l : Model.LayoutRust}
    {p : Lprog (Op Reg) Reg} {j needB : Nat} (hbl : BlW env p j needB) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hcnt : ∀ k, k < 3 → (bsOf l k).length ≤ 1024) :
    HoldsT env p j needB (BlPreB env ret top regs m l) (BlPostB env ret top regs m l) (Spec.Whir.SretOut 56) := by
  have hO := hC.tO
  have hg := HoldsT.exists_ghost (env := env) (p := p) (f := j) (need := needB)
    (P := fun k r M => BusLayoutBF.PreBF env (fwOf l k) (bsOf l k) r M ∧ k < 3 ∧ r .x10 = top + slotOf k)
    (R := fun k => BusLayoutBF.PostBF env (fwOf l k) (bsOf l k)) (Out := Spec.Whir.SretOut 56)
    (Stop := fun _ _ _ _ => False)
    fun k => Isa.TContract.mono (hbl (fwOf l k) (bsOf l k))
      (fun _ _ _ _ ⟨⟨he, hs, hst, hn, hP, hal⟩, hw⟩ => ⟨⟨he, hs, hst, hn, hP.1, hal⟩, hw⟩)
      (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h
  refine Isa.TContract.mono hg (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold BlPreB at hcp
    obtain ⟨hbp, hfit, k, hk, hx, hE⟩ := hcp
    unfold BlPre at hbp
    obtain ⟨e2, l1, l2, al, hw, hb, hB⟩ := hbp
    obtain ⟨hwS, hoS, -, -⟩ := frs hO hB hlim htop (a := r .x10) (n := 56) l1 (by omega)
    have hn := n_le hE hk hcnt
    refine ⟨k, ⟨⟨?_, ?_⟩, hE, ?_⟩, hk, hx⟩
    · unfold BusLayoutT.PreT
      rw [← e2] at hoS
      exact ⟨hoS, hwS, al, hw, hb⟩
    · unfold Fits BusLayoutB.blBudget BusLayoutB.nOf; unfold blN at hfit; omega
    · rw [e2]; tn
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    obtain ⟨g, ⟨⟨-, hEg, -⟩, hg3, hgx⟩, ⟨hPT, hN⟩, hV⟩ := hP
    unfold BlPreB at hcp
    obtain ⟨hbp, -, -⟩ := hcp
    unfold BlPre at hbp
    obtain ⟨e2, l1, l2, -, -, -, hB⟩ := hbp
    have e2' : top' = top + 18446744073709550464#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold BlPostB BlPost
    obtain ⟨b, k1, k2⟩ := slot_post (S := r .x10) (kS := (r .x10).toNat - (top.toNat - 1152)) (n := 56) hO hB hlim
      hf hc hst (by omega) (by omega) fun a h => by unfold Spec.Whir.SretOut at h; exact h
    have hnx := hB.1.1.2.1
    have hlay := env.layout
    have hsp : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
    have hT := hC.hT
    refine ⟨⟨b, k1, k2, hPT.1, hPT.2.1, hPT.2.2.2.1, hPT.2.2.2.2.1⟩, ?_, hk_frame hf hnx fun a h => ?_,
      hf.getMem_above (by omega) (by omega) fun h => ?_, fun k hk hx => ?_⟩
    · have := n_le hEg hg3 hcnt
      unfold BusLayoutB.blBudget BusLayoutB.nOf at hN; unfold blN; omega
    · unfold Spec.Whir.SretOut InRange at h; omega
    · unfold Spec.Whir.SretOut InRange at h; omega
    · obtain rfl := slotOf_inj hk hg3 (hx.symm.trans hgx)
      exact hV

end Rv64mc.Proof.Bus.BusBalB.PA
