/-
  Rv64mc.Proof.Whir.VerifyStackedOpeningT.Defs

  The contract of `verify_stacked_opening` (`lib.rs`, function 66) and the invariant its parts share. Arguments: the
  transcript `a0`, the root `a1` (a pointer to a 32-byte `Digest` that `verify_whir` overwrites), `log_n` `a2`,
  `log_inv_rate` `a3`, the claims `a4`, `a5` (a slice of `(StackWeight, E)`, 80 bytes each). It collects the claims'
  values into a vector, refuses more than `512` claims (`a0 = 29`), samples `gamma`, takes `scales = powers(gamma, n)`
  and the target `dot(scales, values)`, then returns what `verify_whir` (74) returns, with the captures (the claims'
  pointer and count, the scales' address) at `sp + 0x18`. It returns the `Result<(), VerifierError>` in `a0`; it
  writes at most the transcript and the root besides its stack and what it allocates (`Out`, 74's).

  `PreT` carries what 74 asks that the function cannot build, from its one caller `walk` (42): the transcript
  `TranscriptAtT`, owned and in a caller's frame, its proof's openings `OpeningsT`; the root in a window, 8-byte
  aligned, in a caller's frame, apart from the transcript and its proof; the claims a slice of 80-byte elements
  (`SliceN`), each claim's weight `WeightT`, its 64 bytes apart from the transcript and the root.

  ## Main definitions

  * `PreT`, `Out`, `PostT`, `specT`, `Mem`, `BaseM`

  ## Main results

  * `slots`, `base_call`, `tr_frame`, `base_store`, `base_slot`, `base_fresh`, `base_weight`, `base_openings`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.Defs
import Rv64mc.Proof.Whir.InducedWeightT
import Rv64mc.Proof.Runtime.FromIterET

namespace Rv64mc.Proof.Whir.VerifyStackedOpeningT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.SavedT (SlotsIn slots_le)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (OpeningsT)
open Rv64mc.Proof.Whir.EvaluateBasisT (WeightT)
open Rv64mc.Proof.Whir.InducedWeightT (SliceN)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)

/-- **The total precondition**: the transcript (`a0`) `TranscriptAtT`, owned with its proof and in a caller's frame,
    its proof's openings `OpeningsT`; the root (`a1`, 32 bytes) in a window, 8-byte aligned, in a caller's frame,
    apart from the transcript and its proof; the claims (`a4`, `a5`) a slice of 80-byte elements, each claim's
    weight (its first 64 bytes) `WeightT` and apart from the transcript and the root. -/
def PreT (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  TranscriptAtT env m (regs .x10) ∧ OwnedT env m (regs .x2) (regs .x10) ∧ (regs .x2).toNat ≤ (regs .x10).toNat ∧
    OpeningsT env m (m.getMem (regs .x10 + 328#64)) ∧
    InWin env (regs .x11) 32 ∧ (regs .x11).toNat % 8 = 0 ∧ (regs .x2).toNat ≤ (regs .x11).toNat ∧
    Apart (regs .x11) 32 (regs .x10) Layouts.Transcript.byteSize ∧
    Apart (regs .x11) 32 (m.getMem (regs .x10 + 328#64)) Layouts.Proof.byteSize ∧
    SliceN env (regs .x14) (regs .x15) 80 ∧
    ∀ j, j < (regs .x15).toNat → WeightT env m (regs .x2) (regs .x14 + BitVec.ofNat 64 (80 * j)) ∧
      Apart (regs .x14 + BitVec.ofNat 64 (80 * j)) 64 (regs .x10) Layouts.Transcript.byteSize ∧
      Apart (regs .x14 + BitVec.ofNat 64 (80 * j)) 64 (regs .x11) 32

/-- What it writes besides its stack and its allocations: the transcript and the root (74's `Out`). -/
def Out (regs : Reg → Word) (_m : MachineState) (b : Word) : Prop :=
  InRange (regs .x10) Layouts.Transcript.byteSize b ∨ InRange (regs .x11) 32 b

/-- **The total postcondition**: the transcript `TranscriptAtT` and owned again, its proof's address kept. -/
def PostT (env : Env) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  TranscriptAtT env m' (regs .x10) ∧ OwnedT env m' (regs .x2) (regs .x10) ∧
    m'.getMem (regs .x10 + 328#64) = m.getMem (regs .x10 + 328#64)

/-- **The total contract of `verify_stacked_opening`**: `PreT` to `PostT`, writing at most the transcript and the
    root (`Out`), or ending the run with `a0 = 2`. -/
def specT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostT env) Out (Stop := AbortStop)

/-- What every part keeps of memory: `SavedT.MemOk` with the ten saved registers' slots, from `top - 8` (the return
    address) down to `top - 80` (`s8`). -/
abbrev Mem (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  Runtime.SavedT.MemOk env top (Out regs m)
    [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64, 18446744073709551584#64,
      18446744073709551576#64, 18446744073709551568#64, 18446744073709551560#64, 18446744073709551552#64,
      18446744073709551544#64, 18446744073709551536#64]
    [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20, regs .x21, regs .x22, regs .x23, regs .x24] m M

/-- The saved slots lie in the `80` bytes below `top`. -/
theorem slots : SlotsIn 80
    [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64, 18446744073709551584#64,
      18446744073709551576#64, 18446744073709551568#64, 18446744073709551560#64, 18446744073709551552#64,
      18446744073709551544#64, 18446744073709551536#64] :=
  slots_le

/-- **What the parts keep**: `Mem`, the transcript `TranscriptAtT` and owned, its proof's address. -/
def BaseM (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  Mem env ret top regs m M ∧ TranscriptAtT env M (regs .x10) ∧ OwnedT env M top (regs .x10) ∧
    M.getMem (regs .x10 + 328#64) = m.getMem (regs .x10 + 328#64)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`BaseM` across a call** from `sp` (`top - 128`) writing at most words of the frame below the slots, the
    transcript and the root, and leaving the transcript `TranscriptAtT` with its proof's address; every other word
    of the frame read as before. -/
theorem base_call {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {out' : Word → Prop}
    (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 128 ≤ top.toNat)
    (htr : top.toNat ≤ (regs .x10).toNat) (hro : top.toNat ≤ (regs .x11).toNat)
    (hf : env.Frame (top + 18446744073709551488#64) out' M X) (hc : X.code = M.code) (hs : env.Static X)
    (hout : ∀ a, out' a → (top.toNat - 128 ≤ a.toNat ∧ a.toNat + 80 < top.toNat) ∨
      InRange (regs .x10) Layouts.Transcript.byteSize a ∨ InRange (regs .x11) 32 a)
    (hk : ∀ a : Word, top + 18446744073709551488#64 ≤ a → ¬ out' a → X.getMem a = M.getMem a)
    (hT : TranscriptAtT env X (regs .x10)) (hP : X.getMem (regs .x10 + 328#64) = M.getMem (regs .x10 + 328#64)) :
    BaseM env ret top regs m X ∧ ∀ a : Word, top.toNat - 128 ≤ a.toNat → ¬ out' a → X.getMem a = M.getMem a := by
  obtain ⟨hM, -, hO, hP0⟩ := hB
  have hsp : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
  have rd : ∀ a : Word, top.toNat - 128 ≤ a.toNat → ¬ out' a → X.getMem a = M.getMem a := fun a h1 h2 =>
    hk a (Tactic.le_of_toNat (by omega)) h2
  refine ⟨⟨hM.call slots (by omega) (by omega) hf hc hs (fun a ha => ?_) (fun a h1 h2 => rd a (by omega)
    fun h => ?_), hT, OwnedT.of_next hO hf.1 hP, hP.trans hP0⟩, rd⟩
  · rcases hout a ha with h | h | h
    · exact Tactic.mw_stack ⟨by omega, by omega⟩
    · exact Tactic.mw_out (Or.inl h)
    · exact Tactic.mw_out (Or.inr h)
  · rcases hout a h with h | h | h
    · omega
    · unfold InRange at h; omega
    · unfold InRange at h; omega

/-- **A call writing nothing of the transcript keeps it**: from a stack pointer at most `top`, writing at most words
    allocated since the entry or below `top`. -/
theorem tr_frame {env : Env} {ret top sp : Word} {regs : Reg → Word} {m M X : MachineState} {out' : Word → Prop}
    (hB : BaseM env ret top regs m M) (hO0 : OwnedT env m top (regs .x10)) (hsp : sp.toNat ≤ top.toNat)
    (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hf : env.Frame sp out' M X) (hout : ∀ a, out' a → (env.next m).toNat ≤ a.toNat ∧ a.toNat < top.toNat) :
    TranscriptAtT env X (regs .x10) ∧ X.getMem (regs .x10 + 328#64) = M.getMem (regs .x10 + 328#64) := by
  obtain ⟨hM, hT, -, hP⟩ := hB
  have hw := Rv64mc.Proof.Transcript.SumcheckRoundPolyT.tr_words hO0 hT hP
  have hlay := env.layout
  have hn := hM.1.1
  have hX := hf.2.1
  have hnM := hM.1.2.1
  have rd : ∀ x : Word, (x = regs .x10 ∨ x = regs .x10 + 320#64 ∨ x = regs .x10 + 328#64 ∨
      x = M.getMem (regs .x10 + 328#64) + 8#64 ∨ x = M.getMem (regs .x10 + 328#64) + 16#64) →
      X.getMem x = M.getMem x := fun x hx => hf.2.2 x fun h => by
    have h1 := hw x hx
    rcases h with h | h | h | h
    · omega
    · omega
    · rw [h] at h1; omega
    · have := hout x h; omega
  have r328 := rd _ (.inr (.inr (.inl rfl)))
  exact ⟨hT.of_get (rd _ (.inl rfl)) (rd _ (.inr (.inl rfl))) r328 (rd _ (.inr (.inr (.inr (.inl rfl)))))
    (rd _ (.inr (.inr (.inr (.inr rfl))))), r328⟩

/-- **`BaseM` across a store** at a word allocated since the entry or in the frame below the slots. -/
theorem base_store {env : Env} {ret top a v : Word} {regs : Reg → Word} {m M : MachineState}
    (hB : BaseM env ret top regs m M) (hO : OwnedT env m top (regs .x10))
    (hM' : Mem env ret top regs m (M.setMem a v)) (hn : env.next (M.setMem a v) = env.next M)
    (ha : (env.next m).toNat ≤ a.toNat ∧ a.toNat + 8 ≤ top.toNat) : BaseM env ret top regs m (M.setMem a v) := by
  obtain ⟨-, hT, hO', hP⟩ := hB
  have hw := Rv64mc.Proof.Transcript.SumcheckRoundPolyT.tr_words hO hT hP
  have rd : ∀ x : Word, (x = regs .x10 ∨ x = regs .x10 + 320#64 ∨ x = regs .x10 + 328#64 ∨
      x = M.getMem (regs .x10 + 328#64) + 8#64 ∨ x = M.getMem (regs .x10 + 328#64) + 16#64) →
      (M.setMem a v).getMem x = M.getMem x := fun x hx =>
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by have := hw x hx; omega))
  have r328 := rd _ (.inr (.inr (.inl rfl)))
  exact ⟨hM', hT.of_get (rd _ (.inl rfl)) (rd _ (.inr (.inl rfl))) r328 (rd _ (.inr (.inr (.inr (.inl rfl)))))
    (rd _ (.inr (.inr (.inr (.inr rfl))))), OwnedT.of_next hO' (by rw [hn]) r328, r328.trans hP⟩

/-- **`BaseM` across a store into the frame** below the slots. -/
theorem base_slot {env : Env} {ret top a v : Word} {regs : Reg → Word} {m M : MachineState}
    (hB : BaseM env ret top regs m M) (hO : OwnedT env m top (regs .x10))
    (hlim : env.stackLimit.toNat + 128 ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hlo : top.toNat - 128 ≤ a.toNat) (hhi : a.toNat + 88 ≤ top.toNat) :
    BaseM env ret top regs m (M.setMem a v) ∧ env.next (M.setMem a v) = env.next M := by
  have hlay := env.layout
  obtain ⟨h1, n1⟩ := hB.1.slot (a := a) (v := v) slots (F := 128) hlim hlo (by omega)
  exact ⟨base_store hB hO h1 n1 ⟨by omega, by omega⟩, n1⟩

/-- **`BaseM` across a store into what the function allocated.** -/
theorem base_fresh {env : Env} {ret top a v : Word} {regs : Reg → Word} {m M : MachineState}
    (hB : BaseM env ret top regs m M) (hO : OwnedT env m top (regs .x10))
    (hlim : env.stackLimit.toNat + 128 ≤ top.toNat) (hlo : (env.next m).toNat ≤ a.toNat)
    (hhi : a.toNat + 8 ≤ (env.next M).toNat) :
    BaseM env ret top regs m (M.setMem a v) ∧ env.next (M.setMem a v) = env.next M := by
  have hlay := env.layout
  have hnM := hB.1.1.2.1
  obtain ⟨h1, n1⟩ := hB.1.fresh (a := a) (v := v) slots (by omega) hlo hhi
  exact ⟨base_store hB hO h1 n1 ⟨hlo, by omega⟩, n1⟩

/-- **Each claim's weight at any later memory**, from a stack top no higher than the entry's. -/
theorem base_weight {env : Env} {ret top top' : Word} {regs : Reg → Word} {m M : MachineState}
    (hB : BaseM env ret top regs m M) (hpre : PreT env regs m) (hre : regs .x2 = top)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (ht : top'.toNat ≤ top.toNat) {j : Nat} (hj : j < (regs .x15).toNat) :
    WeightT env M top' (regs .x14 + BitVec.ofNat 64 (80 * j)) := by
  obtain ⟨hw, h1, h2⟩ := hpre.2.2.2.2.2.2.2.2.2.2 j hj
  rw [hre] at hw
  exact VerifyWhirT.weight_keep hw hB.1.1 hnx hlim ht fun b hb hb' =>
    hb'.elim (VerifyWhirT.not_in_of_apart h1 hb) (VerifyWhirT.not_in_of_apart h2 hb)

/-- **The proof's openings at any later memory.** -/
theorem base_openings {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}
    (hB : BaseM env ret top regs m M) (hpre : PreT env regs m) (hre : regs .x2 = top)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat ≤ top.toNat) :
    OpeningsT env M (M.getMem (regs .x10 + 328#64)) := by
  obtain ⟨hTr, hO, htr, hOp, hrw, -, hro, hrT, hrP, -⟩ := hpre
  rw [hre] at hO htr hro
  have hF := hB.1.1
  have hlay := env.layout
  have houtT : ∀ b, Out regs m b → top.toNat ≤ b.toNat := fun b h => by
    rcases h with h | h <;> (unfold InRange at h; omega)
  rw [hB.2.2.2]
  obtain ⟨⟨-, -⟩, ⟨hP1, hP2⟩⟩ := id hO
  have hq := hTr.2.2.2.2.1.lt
  unfold Apart at hrP
  simp only [Layouts.Proof.byteSize] at hP1 hP2 hq hrP
  have kq : ∀ c : Nat, c + 8 ≤ 48 → M.getMem (m.getMem (regs .x10 + 328#64) + BitVec.ofNat 64 c) =
      m.getMem (m.getMem (regs .x10 + 328#64) + BitVec.ofNat 64 c) := fun c hc =>
    Runtime.ReserveT.getMem_owned hF ⟨hP1, hP2⟩ hnx hlim
      ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩ fun h => by
        rcases h with h | h
        · obtain ⟨⟨hO1, -⟩, -⟩ := hO
          have hA := hTr.2.2.1
          unfold Apart at hA
          unfold InRange at h
          simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at h hA
          rw [toNat_add_ofNat (by omega)] at h; omega
        · unfold InRange at h; rw [toNat_add_ofNat (by omega)] at h; omega
  exact VerifyWhirT.openings_keep hOp (fun a ha => VerifyWhirT.heap_keep hF hnx hlim houtT ha) (kq 32 (by omega))
    (kq 40 (by omega)) hF.1

/-! ## The parts' states -/

/-- The state at step 59 (pc 118): the claims' values copied (`q` their block, `n ≤ 512` of them), before
    `sample`. -/
def MInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (q : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551488#64 ∧ R .x8 = regs .x11 ∧ R .x9 = regs .x13 ∧ R .x18 = regs .x12 ∧
    R .x19 = regs .x10 ∧ R .x20 = regs .x15 ∧ R .x21 = regs .x14 ∧ R .x22 = q ∧ R .x23 = regs .x15 ∧
    R .x24 = regs .x15 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27 ∧
    (regs .x15).toNat ≤ 512 ∧ BaseM env ret top regs m M ∧ OwnSlice env M top q (regs .x15).toNat

/-- The copy loop's head (step 46, pc 92) with `k + 1` claims left: `j = n - (k + 1)` copied, the store cursor
    `q + 16 j + 8` in `a0`, the load cursor `c + 80 j + 72` in `a1`, the end `q + 16 n + 8` in `s8`. -/
def LInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (q : Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551488#64 ∧ R .x8 = regs .x11 ∧ R .x9 = regs .x13 ∧ R .x18 = regs .x12 ∧
    R .x19 = regs .x10 ∧ R .x20 = regs .x15 ∧ R .x21 = regs .x14 ∧ R .x22 = q ∧ R .x23 = regs .x15 ∧
    R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27 ∧
    k + 1 ≤ (regs .x15).toNat ∧
    (R .x10).toNat = q.toNat + 16 * ((regs .x15).toNat - (k + 1)) + 8 ∧
    (R .x11).toNat = (regs .x14).toNat + 80 * ((regs .x15).toNat - (k + 1)) + 72 ∧
    (R .x24).toNat = q.toNat + 16 * (regs .x15).toNat + 8 ∧
    BaseM env ret top regs m M ∧ (env.next m).toNat ≤ q.toNat ∧
    q.toNat + 16 * (regs .x15).toNat ≤ (env.next M).toNat ∧ q.toNat % 8 = 0
/-- **Two stores into the block** at `x - 8` and `x`, allocated since the entry: `BaseM` kept, `NEXT` too. -/
theorem two_fresh {env : Env} {ret top x v1 v2 : Word} {regs : Reg → Word} {m M : MachineState}
    (hB : BaseM env ret top regs m M) (hO : OwnedT env m top (regs .x10))
    (hlim : env.stackLimit.toNat + 128 ≤ top.toNat) (hlo : (env.next m).toNat + 8 ≤ x.toNat)
    (hhi : x.toNat + 8 ≤ (env.next M).toNat) :
    BaseM env ret top regs m ((M.setMem (x + 18446744073709551608#64) v1).setMem x v2) ∧
      env.next ((M.setMem (x + 18446744073709551608#64) v1).setMem x v2) = env.next M := by
  have hx8 : (x + 18446744073709551608#64).toNat = x.toNat - 8 := Runtime.CloneT.toNat_add_neg rfl (by omega)
  obtain ⟨h1, n1⟩ := base_fresh hB hO hlim (a := x + 18446744073709551608#64) (v := v1) (by omega) (by omega)
  obtain ⟨h2, n2⟩ := base_fresh h1 hO hlim (a := x) (v := v2) (by omega) (by rw [n1]; omega)
  exact ⟨h2, n2.trans n1⟩

/-- `BaseM` from a frame writing nothing outside the stack and what was allocated. -/
theorem base_of {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}
    (hF : env.Frame top Tactic.F m M) (hc : M.code = m.code) (hs : env.Static M)
    (hS : Runtime.SavedT.Saved top
      [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64, 18446744073709551584#64,
        18446744073709551576#64, 18446744073709551568#64, 18446744073709551560#64, 18446744073709551552#64,
        18446744073709551544#64, 18446744073709551536#64]
      [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20, regs .x21, regs .x22, regs .x23, regs .x24] M)
    (hT : TranscriptAtT env m (regs .x10)) (hO : OwnedT env m top (regs .x10))
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat ≤ top.toNat) :
    BaseM env ret top regs m M := by
  obtain ⟨a, b, c⟩ := hT.frameF hO hF hnx hlim
  exact ⟨⟨⟨hF.1, hF.2.1, fun x hx => hF.2.2 x fun hw => hx (hw.imp_right (·.imp_right (·.imp_right False.elim)))⟩,
    hc, hs, hS⟩, a, b, c⟩

/-- The header the code builds at `sp + 0x18`: capacity `c`, pointer `q`, length `0`. -/
abbrev hdr (N : MachineState) (top c q : Word) : MachineState :=
  ((N.setMem (top + 18446744073709551512#64) c).setMem (top + 18446744073709551520#64) q).setMem
    (top + 18446744073709551528#64) 0#64

theorem hdr_reads (N : MachineState) (t c q : Word) :
    vecCap (hdr N t c q) (t + 18446744073709551512#64) = c ∧ vecPtr (hdr N t c q) (t + 18446744073709551512#64) = q ∧
      vecLen (hdr N t c q) (t + 18446744073709551512#64) = 0#64 := by
  obtain ⟨-, -, h1, h2, h3⟩ := Runtime.SavedT.hdr_at t 18446744073709551512#64 (hdr N t c q)
  rw [h1, h2, h3, show (18446744073709551512#64 : Word) + 8#64 = 18446744073709551520#64 from rfl,
    show (18446744073709551512#64 : Word) + 16#64 = 18446744073709551528#64 from rfl]
  simp only [hdr]
  refine ⟨?_, ?_, MachineState.getMem_setMem_eq⟩
  · rw [MachineState.getMem_setMem_ne (Tactic.add_ne_add (by decide)),
      MachineState.getMem_setMem_ne (Tactic.add_ne_add (by decide)), MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (Tactic.add_ne_add (by decide)), MachineState.getMem_setMem_eq]

/-- `reserve`'s `out`, the header's two words at `sp + 0x18`, lies in the frame below the slots. -/
theorem grow_stack {env : Env} {top b : Word} {R : Reg → Word} {M : MachineState}
    (hlim : env.stackLimit.toNat + 128 ≤ top.toNat) (hx : R .x10 = top + 18446744073709551512#64)
    (hb : GrowOut R M b) : env.stackLimit.toNat ≤ b.toNat ∧ b.toNat + 80 < top.toNat := by
  have s : (top + 18446744073709551512#64).toNat = top.toNat - 104 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have := Runtime.SpecExtendT.grow_in hx (by omega) hb
  unfold InRange at this
  omega

end Rv64mc.Proof.Whir.VerifyStackedOpeningT
