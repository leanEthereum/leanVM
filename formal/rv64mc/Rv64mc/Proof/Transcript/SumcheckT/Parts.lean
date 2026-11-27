/-
  Rv64mc.Proof.Transcript.SumcheckT.Parts

  The parts of `verifier::transcript::sumcheck`'s total proof (`SumcheckT`), each from one program counter to the next
  ones over at most one call, with the invariant `BaseM` (`SavedT.MemOk` with the thirteen saved slots, the transcript
  `TranscriptAtT` and owned, its proof's address, the result's address at `sp`) carried across calls by `base_call`
  and across stores by `base_slot`, `base_fresh`. The loop over the rounds (`LInv`, `j` rounds done) is cut into the
  round polynomial's call (`rp_ok`), the challenge's sample (`smp_ok`: the challenges' vector never full, so
  `grow_one`'s branch is refuted) and the challenge's push with the claim's update (`push_ok`, in `SumcheckT.Push`).

  ## Main definitions

  * `Out`, `Ctx`, `Mem`, `BaseM`, `Hdr`, `FInv`, `ERegs`, `LRegs`, `LInv`, `PInv`

  ## Main results

  * `base_call`, `sponge_keep`, `base_none`, `base_store`, `base_slot`, `base_fresh`, `n_small`, `shl4`, `bytes24`,
    `hdrV_at`, `eq_elem`, `ent_ok`, `rp_ok`, `smp_ok`
-/

import Rv64mc.Proof.Transcript.SumcheckRoundPolyT
import Rv64mc.Proof.Transcript.SampleT
import Rv64mc.Proof.Multilinear.PolyEvalSafeT
import Rv64mc.Spec.Transcript.Sumcheck
import Rv64mc.Gen.Tmpl.Verifier.Transcript.Sumcheck

namespace Rv64mc.Proof.Transcript.SumcheckT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Runtime.SavedT (SlotsIn slots_le)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.SumcheckRoundPolyT (HdrV Blk)
open Rv64mc.Gen.Verifier.Transcript.Sumcheck (Link tmpl)

/-- What `sumcheck` writes besides its stack and what it allocates: the 40-byte result, the sponge, the stream
    offset. -/
abbrev Out (regs : Reg → Word) (m : MachineState) : Word → Prop := NextScalar.Out 40 regs m

/-- The entry's facts the parts carry whole: the transcript and its proof, the result's 40 bytes in a window,
    aligned, owned, apart from both, and the `eq_factors` slice (`a5`, `a6` elements of 24 bytes) empty or in a
    window and aligned. -/
structure Ctx (env : Env) (top : Word) (regs : Reg → Word) (m : MachineState) : Prop where
  tT : TranscriptAtT env m (regs .x11)
  tO : OwnedT env m top (regs .x11)
  wS : InWin env (regs .x10) 40
  aS : (regs .x10).toNat % 8 = 0
  oS : env.Owned m top (regs .x10) 40
  apST : Apart (regs .x10) 40 (regs .x11) Layouts.Transcript.byteSize
  apSP : Apart (regs .x10) 40 (m.getMem (regs .x11 + 328#64)) Layouts.Proof.byteSize
  eq : regs .x16 = 0#64 ∨ InWin env (regs .x15) (24 * (regs .x16).toNat) ∧ (regs .x15).toNat % 8 = 0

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

/-- What the parts keep: `Mem`, the transcript `TranscriptAtT` and owned, its proof's address, the result's address
    in the frame's first word (`sp = top - 160`). -/
def BaseM (env : Env) (ret top : Word) (regs : Reg → Word) (m M : MachineState) : Prop :=
  Mem env ret top regs m M ∧ TranscriptAtT env M (regs .x11) ∧ OwnedT env M top (regs .x11) ∧
    M.getMem (regs .x11 + 328#64) = m.getMem (regs .x11 + 328#64) ∧
    M.getMem (top + 18446744073709551456#64) = regs .x10

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`BaseM` across a call** from `sp` (`top - 160`) writing at most the frame's words in `[top - 128, top - 104)`,
    the transcript's sponge and its stream offset, and leaving the sponge `SpongeT`; the frame's words below
    `top - 128` read as before. -/
theorem base_call {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {out' : Word → Prop}
    (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 160 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709551456#64) out' M X) (hc : X.code = M.code) (hs : env.Static X)
    (hout : ∀ a, out' a → (top.toNat - 128 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) ∨
      InRange (regs .x11) Layouts.Sponge.byteSize a ∨
        a = regs .x11 + BitVec.ofNat 64 Layouts.Transcript.stream_offset)
    (hk : ∀ a : Word, top + 18446744073709551456#64 ≤ a → ¬ out' a → X.getMem a = M.getMem a)
    (hsT : SpongeT env X (regs .x11)) :
    BaseM env ret top regs m X ∧
      ∀ a : Word, top.toNat - 160 ≤ a.toNat → a.toNat < top.toNat - 128 → X.getMem a = M.getMem a := by
  obtain ⟨hM, hT, hO, hP, h0⟩ := hB
  have hlay := env.layout
  have hnM := hM.1.2.1
  have hsp : (top + 18446744073709551456#64).toNat = top.toNat - 160 := by tn
  obtain ⟨_, hwT, hA, _, hQ, _⟩ := id hT
  obtain ⟨⟨hO1, hO2⟩, ⟨hP1, hP2⟩⟩ := id hO
  have ha := hwT.lt
  have hq := hQ.lt
  unfold Apart at hA
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at hA hq ha hO1 hO2 hP1 hP2
  have h336 : (regs .x11 + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat = (regs .x11).toNat + 336 :=
    toNat_add_ofNat (by simp only [Layouts.Transcript.stream_offset]; omega)
  have hno : ∀ a : Word, ((regs .x11).toNat + 360 ≤ a.toNat ∨ a.toNat < (regs .x11).toNat) →
      (a.toNat < env.heapEnd.toNat ∨ top.toNat ≤ a.toNat + 104 ∨ a.toNat < top.toNat - 128) → ¬ out' a :=
    fun a h1 h2 h => by
      rcases hout a h with h | h | h
      · omega
      · unfold InRange at h; simp only [Layouts.Sponge.byteSize] at h; omega
      · have := congrArg BitVec.toNat h; rw [h336] at this; omega
  have hms : ¬ out' (regs .x11 + BitVec.ofNat 64 328) ∧
      ∀ k, (k = 8 ∨ k = 16) → ¬ out' (M.getMem (regs .x11 + 328#64) + BitVec.ofNat 64 k) := by
    refine ⟨fun h => ?_, fun k hk => hno _ ?_ ?_⟩
    · rcases hout _ h with h | h | h
      · rw [toNat_add_ofNat (by omega)] at h; omega
      · unfold InRange at h; rw [toNat_add_ofNat (by omega)] at h; simp only [Layouts.Sponge.byteSize] at h; omega
      · have := congrArg BitVec.toNat h; rw [h336, toNat_add_ofNat (by omega)] at this; omega
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by omega)]; omega
  have hTT := hT.frameS hsT (hO.mono (by rw [hsp]; omega)) hf hnM (by rw [hsp]; omega) hms.1 hms.2
  have rd : ∀ a : Word, top.toNat - 160 ≤ a.toNat → ¬ out' a → X.getMem a = M.getMem a := fun a h1 h2 =>
    hk a (Tactic.le_of_toNat (by omega)) h2
  have rdl : ∀ a : Word, top.toNat - 160 ≤ a.toNat → a.toNat < top.toNat - 128 → X.getMem a = M.getMem a :=
    fun a h1 h2 => rd a h1 (hno a (by omega) (by omega))
  refine ⟨⟨hM.call slots (by omega) (by omega) hf hc hs (fun a ha => ?_) (fun a h1 h2 => rd a (by omega)
    (hno a (by omega) (by omega))), hTT.1, OwnedT.of_next hO hf.1 hTT.2.2, hTT.2.2.trans hP,
    (rdl _ (by rw [hsp]) (by rw [hsp]; omega)).trans h0⟩, rdl⟩
  rcases hout a ha with h | h | h
  · exact Tactic.mw_stack ⟨by omega, by omega⟩
  · exact Tactic.mw_out (Or.inr (Or.inl h))
  · exact Tactic.mw_out (Or.inr (Or.inr h))

/-- **The sponge kept by a call writing no word of it**, the transcript owned by the caller. -/
theorem sponge_keep {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {out' : Word → Prop}
    (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 160 ≤ top.toNat)
    (hk : ∀ a : Word, a.toNat < (env.next M).toNat ∨ (top + 18446744073709551456#64).toNat ≤ a.toNat →
      ¬ out' a → X.getMem a = M.getMem a)
    (hout : ∀ a, out' a → top.toNat - 160 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) :
    SpongeT env X (regs .x11) := by
  obtain ⟨hM, hT, hO, -⟩ := hB
  have hlay := env.layout
  have hnM := hM.1.2.1
  have hsp : (top + 18446744073709551456#64).toNat = top.toNat - 160 := by tn
  have hlT := hT.2.1.lt
  have hO1 := hO.1.1
  simp only [Layouts.Transcript.byteSize] at hO1 hlT
  have e320 : (regs .x11 + 320#64).toNat = (regs .x11).toNat + 320 := toNat_add_ofNat (k := 320) (by omega)
  refine spongeT_of_get hT.1 (hk _ (by omega) fun h => ?_) (hk _ (by omega) fun h => ?_)
  · have := hout _ h; omega
  · have := hout _ h; omega

/-- **`BaseM` and the frame's words below `top - 128` across a call writing nothing outside its stack.** -/
theorem base_none {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState}
    (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 160 ≤ top.toNat)
    (hf : env.Frame (top + 18446744073709551456#64) (fun _ => False) M X) (hc : X.code = M.code) (hs : env.Static X)
    (k1 : ∀ a : Word, top + 18446744073709551456#64 ≤ a → X.getMem a = M.getMem a)
    (k2 : ∀ a : Word, a.toNat < (env.next M).toNat ∨ (top + 18446744073709551456#64).toNat ≤ a.toNat →
      X.getMem a = M.getMem a) :
    BaseM env ret top regs m X ∧
      ∀ a : Word, top.toNat - 160 ≤ a.toNat → a.toNat < top.toNat - 128 → X.getMem a = M.getMem a :=
  base_call hB hlim hf hc hs (fun _ h => h.elim) (fun a h _ => k1 a h)
    (sponge_keep (out' := fun _ => False) hB hlim (fun a h _ => k2 a h) fun _ h => h.elim)

/-- The transcript's words `TranscriptAtT` reads, and its proof's, owned at the entry, lie below `NEXT` at the
    entry or at or above `top`. -/
theorem tr_words {env : Env} {m M : MachineState} {top T : Word} (hO : OwnedT env m top T)
    (hT : TranscriptAtT env M T) (hP : M.getMem (T + 328#64) = m.getMem (T + 328#64)) :
    ∀ x : Word, (x = T ∨ x = T + 320#64 ∨ x = T + 328#64 ∨ x = M.getMem (T + 328#64) + 8#64 ∨
      x = M.getMem (T + 328#64) + 16#64) → x.toNat + 8 ≤ (env.next m).toNat ∨ top.toNat ≤ x.toNat :=
  SumcheckRoundPolyT.tr_words hO hT hP

/-- **`BaseM` across a store** at a word at or above `NEXT` at the entry and below `top`, other than the frame's
    first word. -/
theorem base_store {env : Env} {ret top a v : Word} {regs : Reg → Word} {m M : MachineState}
    (hB : BaseM env ret top regs m M) (hO : OwnedT env m top (regs .x11))
    (hM' : Mem env ret top regs m (M.setMem a v)) (hn : env.next (M.setMem a v) = env.next M)
    (ha : (env.next m).toNat ≤ a.toNat ∧ a.toNat + 8 ≤ top.toNat) (h0 : a ≠ top + 18446744073709551456#64) :
    BaseM env ret top regs m (M.setMem a v) := by
  obtain ⟨-, hT, hO', hP, hS⟩ := hB
  have hw := tr_words hO hT hP
  have hlT := hT.2.1.lt
  have hq := hT.2.2.2.2.1.lt
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at hlT hq
  have rd : ∀ x : Word, (x = regs .x11 ∨ x = regs .x11 + 320#64 ∨ x = regs .x11 + 328#64 ∨
      x = M.getMem (regs .x11 + 328#64) + 8#64 ∨ x = M.getMem (regs .x11 + 328#64) + 16#64) →
      (M.setMem a v).getMem x = M.getMem x := fun x hx =>
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by have := hw x hx; omega))
  have r328 := rd _ (.inr (.inr (.inl rfl)))
  refine ⟨hM', hT.of_get (rd _ (.inl rfl)) (rd _ (.inr (.inl rfl))) r328 (rd _ (.inr (.inr (.inr (.inl rfl)))))
    (rd _ (.inr (.inr (.inr (.inr rfl))))), OwnedT.of_next hO' (by rw [hn]) r328, r328.trans hP, ?_⟩
  rw [MachineState.getMem_setMem_ne (Ne.symm h0)]
  exact hS

/-- **`BaseM` across a store into the frame** between its first word and the slots. -/
theorem base_slot {env : Env} {ret top a v : Word} {regs : Reg → Word} {m M : MachineState}
    (hB : BaseM env ret top regs m M) (hO : OwnedT env m top (regs .x11))
    (hlim : env.stackLimit.toNat + 160 ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hlo : top.toNat - 152 ≤ a.toNat) (hhi : a.toNat + 112 ≤ top.toNat) :
    BaseM env ret top regs m (M.setMem a v) ∧ env.next (M.setMem a v) = env.next M := by
  have hlay := env.layout
  have hsp : (top + 18446744073709551456#64).toNat = top.toNat - 160 := by tn
  obtain ⟨h1, n1⟩ := hB.1.slot (a := a) (v := v) slots (F := 160) hlim (by omega) (by omega)
  have h0 : a ≠ top + 18446744073709551456#64 := Tactic.ne_of_toNat (by rw [hsp]; omega)
  exact ⟨base_store hB hO h1 n1 ⟨by omega, by omega⟩ h0, n1⟩

/-- **`BaseM` across a store into what the function allocated.** -/
theorem base_fresh {env : Env} {ret top a v : Word} {regs : Reg → Word} {m M : MachineState}
    (hB : BaseM env ret top regs m M) (hO : OwnedT env m top (regs .x11))
    (hlim : env.stackLimit.toNat + 160 ≤ top.toNat) (hlo : (env.next m).toNat ≤ a.toNat)
    (hhi : a.toNat + 8 ≤ (env.next M).toNat) :
    BaseM env ret top regs m (M.setMem a v) ∧ env.next (M.setMem a v) = env.next M := by
  have hlay := env.layout
  have hnM := hB.1.1.2.1
  have hsp : (top + 18446744073709551456#64).toNat = top.toNat - 160 := by tn
  obtain ⟨h1, n1⟩ := hB.1.fresh (a := a) (v := v) slots (by omega) hlo hhi
  have h0 : a ≠ top + 18446744073709551456#64 := Tactic.ne_of_toNat (by rw [hsp]; omega)
  exact ⟨base_store hB hO h1 n1 ⟨hlo, by omega⟩ h0, n1⟩

/-- The challenges' vector in the frame (`sp + 8`): its header `HdrV`, its length `l`. -/
def Hdr (env : Env) (top : Word) (M : MachineState) (l : Word) : Prop :=
  HdrV env M (M.getMem (top + 18446744073709551464#64)) (M.getMem (top + 18446744073709551472#64))
    (M.getMem (top + 18446744073709551480#64)) ∧ M.getMem (top + 18446744073709551480#64) = l

/-- The state at the final stores (instruction 82): the stack pointer, `BaseM`, the challenges' vector of `a6`
    elements. -/
def FInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709551456#64 ∧ BaseM env ret top regs m M ∧ Hdr env top M (regs .x16)

/-- The registers after the prologue (instruction 17): the stack pointer, the arguments the loop reads. -/
def ERegs (top : Word) (regs : Reg → Word) (R : Reg → Word) : Prop :=
  R .x2 = top + 18446744073709551456#64 ∧ R .x11 = regs .x11 ∧ R .x15 = regs .x15 ∧ R .x16 = regs .x16

/-- The registers at the loop's head (instruction 54), `j` rounds done: the stack pointer, the transcript, the next
    `eq_factor`, the challenges' byte offset and count, the `eq_factors`' bytes left, the niche `-1`. -/
def LRegs (top : Word) (regs : Reg → Word) (j : Nat) (R : Reg → Word) : Prop :=
  R .x2 = top + 18446744073709551456#64 ∧ R .x19 = regs .x11 ∧ R .x9 = regs .x15 + BitVec.ofNat 64 (24 * j) ∧
    R .x25 = BitVec.ofNat 64 (16 * j) ∧ R .x26 = BitVec.ofNat 64 j ∧
    R .x27 = BitVec.ofNat 64 (24 * ((regs .x16).toNat - j)) ∧ R .x8 = 18446744073709551615#64

/-- The loop's head, `j` rounds done: `LRegs`, `BaseM`, `j < a6`, the challenges' header `(a6, x20, j)` in the
    frame, its buffer `x20` of `a6` elements allocated since the entry. -/
def LInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (j : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  LRegs top regs j R ∧ BaseM env ret top regs m M ∧ j < (regs .x16).toNat ∧
    M.getMem (top + 18446744073709551464#64) = regs .x16 ∧ M.getMem (top + 18446744073709551472#64) = R .x20 ∧
    M.getMem (top + 18446744073709551480#64) = BitVec.ofNat 64 j ∧ Blk env m M (R .x20) (16 * (regs .x16).toNat)

/-- After the round polynomial (instruction 66): `LInv`, and its coefficients `(x22, x21)` a buffer's prefix. -/
def PInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (j : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  LInv env ret top regs m j R M ∧ ∃ c : Word, BufT env M c (R .x22) 16 ∧ (R .x21).toNat ≤ c.toNat

/-- `a6` elements of `eq_factors`, when there are any, are in a window: `24 a6` is small. -/
theorem n_small {env : Env} {top : Word} {regs : Reg → Word} {m : MachineState} (hC : Ctx env top regs m)
    (hW : Windows env top m) (hlim : env.stackLimit.toNat ≤ top.toNat) (hn : regs .x16 ≠ 0#64) :
    24 * (regs .x16).toNat ≤ 0xc0000000 ∧ InWin env (regs .x15) (24 * (regs .x16).toNat) ∧
      (regs .x15).toNat % 8 = 0 := by
  rcases hC.eq with h | ⟨hw, ha⟩
  · exact absurd h hn
  · have hlay := env.layout
    have ht := hW.top_le
    refine ⟨?_, hw, ha⟩
    unfold InWin at hw
    omega

/-- `n <<< 4` as a number, for a small `n`. -/
theorem shl4 {n : Word} (h : 24 * n.toNat ≤ 0xc0000000) : (n <<< 4).toNat = 16 * n.toNat := by
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

/-- The `eq_factors`' bytes, as the code computes them. -/
theorem bytes24 {n : Word} (h : 24 * n.toNat ≤ 0xc0000000) :
    n <<< 4 + n <<< 3 = BitVec.ofNat 64 (24 * (n.toNat - 0)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

set_option rv_sym.heap true in
/-- From the prologue (instruction 17): no rounds (to the final stores, 82), or `alloc(16 a6)` (its null refuted)
    and the challenges' header into the frame, to the loop's head (54). -/
theorem ent_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA : Nat} (hnA : 160 + needA ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 164, ret, top⟩ :: rest, R, M⟩)
    (hloop : ∀ R M, LInv env ret top regs m 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 108, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, ERegs top regs R ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 34, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB⟩
  have hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hge : 268435456 ≤ (env.next M).toNat := by have := hW.next_ge; omega
  rv_introT hR
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  have hX := PLift.up hB
  clear hB
  rv_symT hp stop [164, 108] with [hL, hlim] using [hac]
  · have hB := hX.down
    obtain ⟨b1, n1⟩ := base_slot (a := top + 18446744073709551464#64) (v := 0#64) hB hC.tO hlim (by omega)
      (by tn) (by tn)
    obtain ⟨b2, n2⟩ := base_slot (a := top + 18446744073709551472#64) (v := 8#64) b1 hC.tO hlim (by omega)
      (by tn) (by tn)
    obtain ⟨b3, -⟩ := base_slot (a := top + 18446744073709551480#64) (v := 0#64) b2 hC.tO hlim (by omega)
      (by tn) (by tn)
    refine hfin _ _ ⟨rfl, b3, ?_⟩
    simp (disch := decide) only [Hdr, getMem_setMem_off, MachineState.getMem_setMem_eq]
    exact ⟨⟨Or.inl rfl, by decide, Nat.le_refl _⟩, hc.symm⟩
  · rw [shl4 (n_small hC hW (by omega) hc).1]
    have := (n_small hC hW (by omega) hc).1
    omega
  · exact absurd (congrArg BitVec.toNat hc) (by simp only [BitVec.toNat_ofNat]; omega)
  · have hB := hX.down
    obtain ⟨hns, -, -⟩ := n_small hC hW (by omega) hc_1
    have h16 := shl4 hns
    obtain ⟨b0, -⟩ := base_none hB hlim hret1_14 hret1_19 hret1_15 keep1_1 keep1_2
    have hn1 := hret1_14.1
    obtain ⟨b1, n1⟩ := base_slot (a := top + 18446744073709551464#64) (v := regs .x16) b0 hC.tO hlim (by omega)
      (by tn) (by tn)
    obtain ⟨b2, n2⟩ := base_slot (a := top + 18446744073709551472#64) (v := r1 .x10) b1 hC.tO hlim (by omega)
      (by tn) (by tn)
    obtain ⟨b3, n3⟩ := base_slot (a := top + 18446744073709551480#64) (v := 0#64) b2 hC.tO hlim (by omega)
      (by tn) (by tn)
    have hpos : 0 < (regs .x16).toNat := by
      rcases Nat.eq_zero_or_pos (regs .x16).toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hc_1
      · exact h
    refine hloop _ _ ⟨⟨rfl, rfl, ?_, rfl, rfl, bytes24 hns, rfl⟩, b3, hpos, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Tactic.rf]
    all_goals try (simp (disch := decide) only [Tactic.rf, getMem_setMem_off, MachineState.getMem_setMem_eq]; done)
    all_goals simp only [Tactic.rf]
    · omega
    · rw [n3, n2, n1]; omega
    · exact hret1_17

/-- **A vector's header in the frame at `top + c`** (`VecT`) read into `HdrV`. -/
theorem hdrV_at {env : Env} {M : MachineState} {top : Word} (c : Word) (h : VecT env M (top + c) 16) :
    HdrV env M (M.getMem (top + c)) (M.getMem (top + (c + 8#64))) (M.getMem (top + (c + 16#64))) := by
  obtain ⟨bc, bp, cc, -, cl⟩ := Runtime.SavedT.hdr_at top c M
  obtain ⟨-, ⟨-, -, h3, h4⟩, h5⟩ := h
  rw [bc, bp] at h3
  rw [bc] at h4
  rw [cc, cl] at h5
  exact ⟨h3, h4, h5⟩

/-- The `j`-th `eq_factor`, `j < a6`, is in a window and aligned. -/
theorem eq_elem {env : Env} {a : Word} {n j : Nat} (hw : InWin env a (24 * n)) (ha : a.toNat % 8 = 0)
    (hj : j < n) : InWin env (a + BitVec.ofNat 64 (24 * j)) 24 ∧ (a + BitVec.ofNat 64 (24 * j)).toNat % 8 = 0 := by
  have hl := hw.lt
  have e : (a + BitVec.ofNat 64 (24 * j)).toNat = a.toNat + 24 * j := toNat_add_ofNat (by omega)
  exact ⟨hw.sub (by omega) (by omega), by omega⟩

set_option rv_sym.heap true in
/-- The round polynomial (instructions 54 to 61) into the frame (`sp + 0x20`), then the branch on its tag: `Err`
    (instruction 92) or the sample (66). -/
theorem rp_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needR : Nat} (hnR : 160 + needR ≤ need)
    (hrp : SumcheckRoundPolyT.specT env p L.sumcheckRoundPoly.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hw : InWin env (regs .x15) (24 * (regs .x16).toNat)) (ha : (regs .x15).toNat % 8 = 0) {j : Nat}
    (herr : ∀ R M, R .x2 = top + 18446744073709551456#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 184, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, PInv env ret top regs m j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, LInv env ret top regs m j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 108, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, hj, h8, h10, h18, hK⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  obtain ⟨he1, he2⟩ := eq_elem hw ha hj
  rv_introT hR
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hX := PLift.up (And.intro hB (And.intro h8 (And.intro h10 (And.intro h18 hK))))
  clear h8 h10 h18 hK
  rv_symT hp stop [184, 132] with [hL, hlim] using [hrp]
  all_goals try (obtain ⟨-, ⟨⟨_, _, _, _⟩, _, _, _, _, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩, -, -⟩ := hB
                 assumption)
  all_goals
    obtain ⟨hB, h8, h10, h18, hK⟩ := hX.down
    have hT1 : TranscriptAtT env m1 (regs .x11) :=
      ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
    obtain ⟨hB1, rd1⟩ := base_call hB hlim hret1_14 hret1_31 hret1_15 (fun a ha => by
      simp only [NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.ResultVecE.byteSize] at ha
      have e : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
      rcases ha with h | h | h
      · rw [e] at h; exact .inl ⟨by omega, by omega⟩
      · exact .inr (.inl h)
      · exact .inr (.inr h)) keep1_1 hT1.1
  · exact herr _ _ ⟨rfl, hB1⟩
  · have hv := hdrV_at 18446744073709551488#64 (hret1_30 hc)
    simp only [BitVec.reduceAdd] at hv
    have hn1 := hret1_14.1
    refine hok _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hB1, hj, (rd1 _ (by tn) (by tn)).trans h8,
      (rd1 _ (by tn) (by tn)).trans h10, (rd1 _ (by tn) (by tn)).trans h18, ?_⟩, _, hv.1.mono (Nat.le_refl _),
      hv.2.2⟩
    exact ⟨hK.1, le_trans hK.2.1 hret1_14.1, hK.2.2⟩

set_option rv_sym.heap true in
/-- The challenge's sample (instructions 66 to 68), then the branch on the challenges' vector being full: never
    (`j < a6`, the capacity `a6`; instruction 73, `grow_one`, refuted), so to the push (37). -/
theorem smp_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 160 + needS ≤ need)
    (hsa : SampleT.specT env p L.sample.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hns : 24 * (regs .x16).toNat ≤ 0xc0000000) {j : Nat}
    (hok : ∀ R M, PInv env ret top regs m j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 74, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PInv env ret top regs m j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 132, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hj, h8, h10, h18, hK⟩, c, hb, hl⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hsT := hB.2.1.1
  have hoS := hB.2.2.1.sponge
  rv_introT hR
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hB (And.intro h10 (And.intro h18 (And.intro hK (And.intro hb hl)))))
  clear h10 h18 hK hb hl hB
  rv_symT hp stop [74, 146] with [hL, hlim] using [hsa]
  · exact hsT.2.2.2
  · obtain ⟨hB, h10, h18, hK, hb, hl⟩ := hX.down
    obtain ⟨hB1, rd1⟩ := base_call hB hlim hret1_14 hret1_20 hret1_15 (fun a ha => by
      simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha
      exact .inr (.inl ha)) keep1_1 ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩
    have hn1 := hret1_14.1
    refine hok _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hB1, hj, (rd1 _ (by tn) (by tn)).trans h8,
      (rd1 _ (by tn) (by tn)).trans h10, (rd1 _ (by tn) (by tn)).trans h18,
      ⟨hK.1, le_trans hK.2.1 hn1, hK.2.2⟩⟩, c, hb.mono hn1, hl⟩
  · have e := congrArg BitVec.toNat (hc.trans h8)
    rw [BitVec.toNat_ofNat] at e
    omega

end Rv64mc.Proof.Transcript.SumcheckT
