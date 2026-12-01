/-
  Rv64mc.Proof.Whir.VerifyWhirT.Defs

  The contract of `verify_whir::<verify_stacked_opening::{closure#1}>` (`whir.rs` `verify_whir`, function 74) and the
  invariant its parts share. Arguments: the transcript `a0`, `log_n` `a1`, `log_inv_rate` `a2`, the target `E` in
  `a3`, `a4`, the root `a5` (a pointer to a 32-byte `Digest` the function owns and overwrites with each level's root,
  `memcpy` at template step 613), the closure's captures `a6` (`verify_stacked_opening`'s `sp + 0x18`: the claims'
  pointer and count and the scales' vector's address, which `evaluate_basis` (88) reads at step 815). It returns the
  `Result<(), VerifierError>` in `a0`; it writes at most the transcript and the root besides its stack and what it
  allocates (`Out`).

  `PreT` carries what its callees ask that the function cannot build: the transcript `TranscriptAtT`, owned with its
  proof and in a caller's frame (`Transcript::merkle` asks the last), the proof's openings (`MerkleT.OpeningsT`), the
  root's 32 bytes in a window, 8-byte aligned (`memcpy`'s `DwordsOf`), in a caller's frame, apart from the transcript
  and its proof, and the captures as `EvaluateBasisT.PreT` asks them (`CapT`) with the words it reads apart from the
  transcript and the root (`CapAway`), so that they survive every call: the captures' facts are
  `verify_stacked_opening`'s callers', taken from them, not proved here.

  ## Main definitions

  * `CapT`, `CapAway`, `PreT`, `Out`, `PostT`, `specT`, `Mem`, `BaseM`, `Fr`

  ## Main results

  * `slots`, `weight_keep`, `cap_keep`, `heap_keep`, `openings_keep`, `base_call`, `tr_frame`, `base_slot`,
    `base_fresh`, `base_cap`, `base_openings`
-/

import Rv64mc.Proof.Whir.EvaluateBasisT
import Rv64mc.Proof.Transcript.MerkleT
import Rv64mc.Proof.Transcript.SumcheckRoundPolyT.Parts
import Rv64mc.Proof.Runtime.SavedT
import Rv64mc.Gen.Tmpl.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.SavedT (SlotsIn slots_le)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.MerkleT (OpeningsT PathsT PathT)
open Rv64mc.Proof.Whir.EvaluateBasisT (WeightT)

/-- **The closure's captures at `e`**, as `evaluate_basis` (`EvaluateBasisT.PreT`) reads them, the point left out:
    `e`'s 24 bytes (the claims' pointer `c`, their count `n`, the scales' vector's address `s`) in a window, aligned,
    owned; each claim's weight at `c + 80 j`, `j < n`, `WeightT`; the scales' header at `s` in a window, aligned,
    owned, its length `n`, its buffer `OwnSlice` of `n` elements. -/
def CapT (env : Env) (m : MachineState) (top e : Word) : Prop :=
  InWin env e 24 ∧ e.toNat % 8 = 0 ∧ env.Owned m top e 24 ∧
    (∀ j, j < (m.getMem (e + 8#64)).toNat → WeightT env m top (m.getMem e + BitVec.ofNat 64 (80 * j))) ∧
    InWin env (m.getMem (e + 16#64)) 24 ∧ (m.getMem (e + 16#64)).toNat % 8 = 0 ∧
    env.Owned m top (m.getMem (e + 16#64)) 24 ∧
    m.getMem (m.getMem (e + 16#64) + 16#64) = m.getMem (e + 8#64) ∧
    OwnSlice env m top (m.getMem (m.getMem (e + 16#64) + 8#64)) (m.getMem (e + 8#64)).toNat

/-- The words `CapT` reads (the captures, the scales' header, each claim's 64 bytes) apart from `[x, x + k)`. -/
def CapAway (m : MachineState) (e x : Word) (k : Nat) : Prop :=
  Apart e 24 x k ∧ Apart (m.getMem (e + 16#64)) 24 x k ∧
    ∀ j, j < (m.getMem (e + 8#64)).toNat → Apart (m.getMem e + BitVec.ofNat 64 (80 * j)) 64 x k

/-- **The total precondition**: the transcript (`a0`) `TranscriptAtT`, owned with its proof and in a caller's frame,
    its proof's openings `OpeningsT`; the root (`a5`, 32 bytes) in a window, 8-byte aligned, in a caller's frame,
    apart from the transcript and its proof; the captures (`a6`) `CapT`, their words apart from the transcript and
    the root. -/
def PreT (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  TranscriptAtT env m (regs .x10) ∧ OwnedT env m (regs .x2) (regs .x10) ∧ (regs .x2).toNat ≤ (regs .x10).toNat ∧
    OpeningsT env m (m.getMem (regs .x10 + 328#64)) ∧
    InWin env (regs .x15) 32 ∧ (regs .x15).toNat % 8 = 0 ∧ (regs .x2).toNat ≤ (regs .x15).toNat ∧
    Apart (regs .x15) 32 (regs .x10) Layouts.Transcript.byteSize ∧
    Apart (regs .x15) 32 (m.getMem (regs .x10 + 328#64)) Layouts.Proof.byteSize ∧
    CapT env m (regs .x2) (regs .x16) ∧ CapAway m (regs .x16) (regs .x10) Layouts.Transcript.byteSize ∧
    CapAway m (regs .x16) (regs .x15) 32

/-- What it writes besides its stack and its allocations: the transcript (its sponge and its stream and opening
    offsets) and the root. -/
def Out (regs : Reg → Word) (_m : MachineState) (b : Word) : Prop :=
  InRange (regs .x10) Layouts.Transcript.byteSize b ∨ InRange (regs .x15) 32 b

/-- **The total postcondition**: the transcript `TranscriptAtT` and owned again, its proof's address kept. -/
def PostT (env : Env) (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  TranscriptAtT env m' (regs .x10) ∧ OwnedT env m' (regs .x2) (regs .x10) ∧
    m'.getMem (regs .x10 + 328#64) = m.getMem (regs .x10 + 328#64)

/-- **The total contract of `verify_whir::<verify_stacked_opening::{closure#1}>`**: `PreT` to `PostT`, writing at
    most the transcript and the root (`Out`), or ending the run with `a0 = 2`. -/
def specT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostT env) Out (Stop := AbortStop)

/-- What every part keeps of memory: `SavedT.MemOk` with the thirteen saved registers' slots, from `top - 8` (the
    return address) down to `top - 104` (`s11`). -/
abbrev Mem (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  Runtime.SavedT.MemOk env top (Out regs m)
    [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64, 18446744073709551584#64,
      18446744073709551576#64, 18446744073709551568#64, 18446744073709551560#64, 18446744073709551552#64,
      18446744073709551544#64, 18446744073709551536#64, 18446744073709551528#64, 18446744073709551520#64,
      18446744073709551512#64]
    [ret, regs .x8, regs .x9, regs .x18, regs .x19, regs .x20, regs .x21, regs .x22, regs .x23, regs .x24,
      regs .x25, regs .x26, regs .x27] m M

/-- The saved slots lie in the `104` bytes below `top`. -/
theorem slots : SlotsIn 104
    [18446744073709551608#64, 18446744073709551600#64, 18446744073709551592#64, 18446744073709551584#64,
      18446744073709551576#64, 18446744073709551568#64, 18446744073709551560#64, 18446744073709551552#64,
      18446744073709551544#64, 18446744073709551536#64, 18446744073709551528#64, 18446744073709551520#64,
      18446744073709551512#64] :=
  slots_le

/-- **What the parts keep**: `Mem`, the transcript `TranscriptAtT` and owned, its proof's address. -/
def BaseM (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  Mem env ret top regs m M ∧ TranscriptAtT env M (regs .x10) ∧ OwnedT env M top (regs .x10) ∧
    M.getMem (regs .x10 + 328#64) = m.getMem (regs .x10 + 328#64)

/-- The frame's word `sp + c` (`sp = top - 704`), as the code addresses it. -/
abbrev Fr (top : Word) (c : Nat) : Word := top + 18446744073709550912#64 + BitVec.ofNat 64 c

/-! ## Keeping the entry's facts -/

/-- **A weight kept** across a frame whose `out` misses its 64 bytes, from a stack top no lower. -/
theorem weight_keep {env : Env} {m M : MachineState} {top top' w : Word} {out : Word → Prop}
    (h : WeightT env m top w) (hF : env.Frame top out m M) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (ht : top'.toNat ≤ top.toNat)
    (hout : ∀ b, InRange w 64 b → ¬ out b) : WeightT env M top' w := by
  obtain ⟨hw, ha, ho, he, hr, hpl⟩ := h
  have hl := ho.2
  have kp : ∀ b : Word, w.toNat ≤ b.toNat → b.toNat < w.toNat + 64 → M.getMem b = m.getMem b :=
    fun b h1 h2 => Runtime.ReserveT.getMem_owned hF ho hnx hlim ⟨h1, h2⟩ (hout b ⟨h1, h2⟩)
  have k0 := kp w (Nat.le_refl _) (by omega)
  have ko : ∀ c : Nat, c ≤ 56 → M.getMem (w + BitVec.ofNat 64 c) = m.getMem (w + BitVec.ofNat 64 c) :=
    fun c hc => kp _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  have vk : ∀ c : Nat, c ≤ 40 → VecT env m (w + BitVec.ofNat 64 c) 16 → VecT env M (w + BitVec.ofNat 64 c) 16 :=
    fun c hc hv => Layout.FormReprT.vecT_keep hv hF.1 fun b h1 h2 => kp b
      (by rw [toNat_add_ofNat (by omega)] at h1; omega) (by rw [toNat_add_ofNat (by omega)] at h2; omega)
  have hz : w + BitVec.ofNat 64 0 = w := by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine ⟨hw, ha, ho.frame hF ht, fun h => ?_, fun h => ?_, fun h1 h2 => ?_⟩
  · rw [k0] at h
    rw [ko 16 (by omega), ko 24 (by omega)]
    exact (he h).frame hF ht
  · rw [k0] at h
    exact ⟨vk 8 (by omega) (hr h).1, vk 32 (by omega) (hr h).2⟩
  · rw [k0] at h1 h2
    refine ⟨?_, vk 24 (by omega) (hpl h1 h2).2⟩
    rw [← hz]
    exact vk 0 (by omega) (by rw [hz]; exact (hpl h1 h2).1)

/-- `[a, a + n)` apart from `[x, x + k)`, `b` in the first: not in the second. -/
theorem not_in_of_apart {a x b : Word} {n k : Nat} (h : Apart a n x k) (hb : InRange a n b) : ¬ InRange x k b := by
  unfold Apart at h; unfold InRange at hb ⊢; omega

/-- **The captures kept** across a frame whose `out` lies in `[x, x + k)` or `[y, y + l)`, both apart from the
    words `CapT` reads, from a stack top no lower. -/
theorem cap_keep {env : Env} {m M : MachineState} {top top' e x y : Word} {k l : Nat} {out : Word → Prop}
    (h : CapT env m top e) (hx : CapAway m e x k) (hy : CapAway m e y l) (hF : env.Frame top out m M)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (ht : top'.toNat ≤ top.toNat) (hout : ∀ b, out b → InRange x k b ∨ InRange y l b) : CapT env M top' e := by
  obtain ⟨hw, ha, ho, hW, hsw, hsa, hso, hsl, hss⟩ := h
  have miss : ∀ a n, Apart a n x k → Apart a n y l → ∀ b, InRange a n b → ¬ out b := fun a n h1 h2 b hb hb' =>
    (hout b hb').elim (not_in_of_apart h1 hb) (not_in_of_apart h2 hb)
  have hl := ho.2
  have hsl' := hso.2
  have kE : ∀ c : Nat, c ≤ 16 → M.getMem (e + BitVec.ofNat 64 c) = m.getMem (e + BitVec.ofNat 64 c) :=
    fun c hc => Runtime.ReserveT.getMem_owned hF ho hnx hlim
      ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
      (miss _ _ hx.1 hy.1 _ ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩)
  have hz : e + BitVec.ofNat 64 0 = e := by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have k0 : M.getMem e = m.getMem e := by have := kE 0 (by omega); rwa [hz] at this
  have k8 : M.getMem (e + 8#64) = m.getMem (e + 8#64) := kE 8 (by omega)
  have k16 : M.getMem (e + 16#64) = m.getMem (e + 16#64) := kE 16 (by omega)
  have kS : ∀ c : Nat, c ≤ 16 → M.getMem (m.getMem (e + 16#64) + BitVec.ofNat 64 c) =
      m.getMem (m.getMem (e + 16#64) + BitVec.ofNat 64 c) :=
    fun c hc => Runtime.ReserveT.getMem_owned hF hso hnx hlim
      ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩
      (miss _ _ hx.2.1 hy.2.1 _ ⟨by rw [toNat_add_ofNat (by omega)]; omega, by rw [toNat_add_ofNat (by omega)]; omega⟩)
  refine ⟨hw, ha, ho.frame hF ht, fun j hj => ?_, by rwa [k16], by rwa [k16], by rw [k16]; exact hso.frame hF ht, ?_,
    ?_⟩
  · rw [k8] at hj
    rw [k0]
    exact weight_keep (hW j hj) hF hnx hlim ht (miss _ _ (hx.2.2 j hj) (hy.2.2 j hj))
  · rw [k16, k8, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, kS 16 (by omega)]; exact hsl
  · rw [k16, k8, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, kS 8 (by omega)]; exact hss.frame hF ht

/-- **A word below `NEXT` at the entry is kept** by a frame whose `out` lies at or above `top`. -/
theorem heap_keep {env : Env} {m M : MachineState} {top a : Word} {out : Word → Prop}
    (hF : env.Frame top out m M) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hout : ∀ b, out b → top.toNat ≤ b.toNat)
    (ha : a.toNat < (env.next m).toNat) : M.getMem a = m.getMem a := by
  have := env.layout
  exact hF.getMem_below_next hnx ha fun h => by have := hout a h; omega

/-- **The proof's openings kept** by a memory agreeing below `NEXT` and on the proof's two words. -/
theorem openings_keep {env : Env} {m M : MachineState} {q : Word} (h : OpeningsT env m q)
    (hk : ∀ a : Word, a.toNat < (env.next m).toNat → M.getMem a = m.getMem a)
    (h32 : M.getMem (q + 32#64) = m.getMem (q + 32#64)) (h40 : M.getMem (q + 40#64) = m.getMem (q + 40#64))
    (hn : (env.next m).toNat ≤ (env.next M).toNat) : OpeningsT env M q := by
  unfold OpeningsT at h ⊢
  rw [h32, h40]
  refine h.imp id fun ⟨ha, hl, hw, hP⟩ => ⟨ha, by unfold Env.Live at hl ⊢; omega, hw, fun k hk' => ?_⟩
  have hp := hP k hk'
  unfold Env.Live at hl
  set o := m.getMem (q + 32#64) + BitVec.ofNat 64 (24 * k)
  have eo : o.toNat = (m.getMem (q + 32#64)).toNat + 24 * k := toNat_add_ofNat (by have := hw.lt; omega)
  have k8 : M.getMem (o + 8#64) = m.getMem (o + 8#64) := hk _ (by rw [toNat_add_ofNat (by omega)]; omega)
  have k16 : M.getMem (o + 16#64) = m.getMem (o + 16#64) := hk _ (by rw [toNat_add_ofNat (by omega)]; omega)
  unfold PathsT at hp ⊢
  rw [k8, k16]
  refine hp.imp id fun ⟨pa, pl, pw, pP⟩ => ⟨pa, by unfold Env.Live at pl ⊢; omega, pw, fun j hj => ?_⟩
  have hq := pP j hj
  unfold Env.Live at pl
  set a := m.getMem (o + 8#64) + BitVec.ofNat 64 (56 * j)
  have ea : a.toNat = (m.getMem (o + 8#64)).toNat + 56 * j := toNat_add_ofNat (by have := pw.lt; omega)
  exact Rv64mc.Proof.Transcript.MerkleT.PathT.keep hq (fun c hc => hk _ (by rw [toNat_add_ofNat (by omega)]; omega)) hn

/-! ## The invariant across calls and stores -/

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`BaseM` across a call** from `sp` (`top - 704`) writing at most words of the frame below the slots, the
    transcript and the root, and leaving the transcript `TranscriptAtT` with its proof's address; every other word
    of the frame read as before. -/
theorem base_call {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {out' : Word → Prop}
    (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 704 ≤ top.toNat)
    (htr : top.toNat ≤ (regs .x10).toNat) (hro : top.toNat ≤ (regs .x15).toNat)
    (hf : env.Frame (top + 18446744073709550912#64) out' M X) (hc : X.code = M.code) (hs : env.Static X)
    (hout : ∀ a, out' a → (top.toNat - 704 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) ∨
      InRange (regs .x10) Layouts.Transcript.byteSize a ∨ InRange (regs .x15) 32 a)
    (hk : ∀ a : Word, top + 18446744073709550912#64 ≤ a → ¬ out' a → X.getMem a = M.getMem a)
    (hT : TranscriptAtT env X (regs .x10)) (hP : X.getMem (regs .x10 + 328#64) = M.getMem (regs .x10 + 328#64)) :
    BaseM env ret top regs m X ∧ ∀ a : Word, top.toNat - 704 ≤ a.toNat → ¬ out' a → X.getMem a = M.getMem a := by
  obtain ⟨hM, -, hO, hP0⟩ := hB
  have hsp : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
  have rd : ∀ a : Word, top.toNat - 704 ≤ a.toNat → ¬ out' a → X.getMem a = M.getMem a := fun a h1 h2 =>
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
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hlo : top.toNat - 704 ≤ a.toNat) (hhi : a.toNat + 112 ≤ top.toNat) :
    BaseM env ret top regs m (M.setMem a v) ∧ env.next (M.setMem a v) = env.next M := by
  have hlay := env.layout
  obtain ⟨h1, n1⟩ := hB.1.slot (a := a) (v := v) slots (F := 704) hlim hlo (by omega)
  exact ⟨base_store hB hO h1 n1 ⟨by omega, by omega⟩, n1⟩

/-- **`BaseM` across a store into what the function allocated.** -/
theorem base_fresh {env : Env} {ret top a v : Word} {regs : Reg → Word} {m M : MachineState}
    (hB : BaseM env ret top regs m M) (hO : OwnedT env m top (regs .x10))
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat) (hlo : (env.next m).toNat ≤ a.toNat)
    (hhi : a.toNat + 8 ≤ (env.next M).toNat) :
    BaseM env ret top regs m (M.setMem a v) ∧ env.next (M.setMem a v) = env.next M := by
  have hlay := env.layout
  have hnM := hB.1.1.2.1
  obtain ⟨h1, n1⟩ := hB.1.fresh (a := a) (v := v) slots (by omega) hlo hhi
  exact ⟨base_store hB hO h1 n1 ⟨hlo, by omega⟩, n1⟩

/-- **The captures at any later memory**, from a stack top no higher than the entry's. -/
theorem base_cap {env : Env} {ret top top' : Word} {regs : Reg → Word} {m M : MachineState}
    (hB : BaseM env ret top regs m M) (hpre : PreT env regs m) (hre : regs .x2 = top)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (ht : top'.toNat ≤ top.toNat) : CapT env M top' (regs .x16) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hC, hx, hy⟩ := hpre
  rw [hre] at hC
  exact cap_keep hC hx hy hB.1.1 hnx hlim ht fun _ h => h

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
  exact openings_keep hOp (fun a ha => heap_keep hF hnx hlim houtT ha) (kq 32 (by omega)) (kq 40 (by omega)) hF.1

end Rv64mc.Proof.Whir.VerifyWhirT
