/-
  Rv64mc.Proof.WalkT.KeepPre

  What keeps `walk`'s entry objects across its calls and stores: a memory `X` agreeing with `M` below `NEXT` and at or
  above `top`, `NEXT` no lower (`Agree`), keeps the bytecode (`BcT.keep`), the proof (`ProofT.keep`) and its openings
  (`OpeningsT.keep`) owned at `top`: their headers lie below `NEXT` or at or above `top`, and every buffer they point to
  (but the proof's stream, which `ProofT` only asks in a window) below `NEXT`.

  ## Main definitions

  * `Agree`

  ## Main results

  * `Agree.of_frame`, `Agree.owned`, `Agree.below_word`, `Agree.trans`, `BcT.keep`, `ProofT.keep`, `OpeningsT.keep`,
    `Agree.setMem`, `mem_out`, `BaseM.keep`, `mem_call`,
    `BaseM.call`, `BaseM.callKeep`
-/

import Rv64mc.Proof.WalkT.Keep

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.FormReprT (vecT_lt vecT_buf vecT_keep)
open Rv64mc.Proof.Transcript.TranscriptReprT (ProofT TranscriptAtT OwnedT)
open Rv64mc.Proof.Transcript.MerkleT (OpeningsT PathsT PathT SliceKT)
open Rv64mc.Proof.Bytecode.BlocksReprT (BlocksT)

variable {env : Env} {M X Y : MachineState}

/-- **`X` agrees with `M` below `NEXT` and at or above `top`**, `NEXT` no lower. -/
structure Agree (env : Env) (top : Word) (M X : MachineState) : Prop where
  next : (env.next M).toNat ≤ (env.next X).toNat
  below : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b
  above : ∀ b : Word, top.toNat ≤ b.toNat → X.getMem b = M.getMem b

/-- Agreement composes. -/
theorem Agree.trans {top : Word} (h1 : Agree env top M X) (h2 : Agree env top X Y) : Agree env top M Y :=
  ⟨h1.next.trans h2.next, fun b hb => (h2.below b (by have := h1.next; omega)).trans (h1.below b hb),
    fun b hb => (h2.above b hb).trans (h1.above b hb)⟩

/-- Every memory agrees with itself. -/
theorem Agree.rfl' {top : Word} : Agree env top M M := ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl⟩

/-- **A callee's frame agrees**: from a stack pointer `sp` at most `top`, writing of the caller's only words at or
    above `NEXT` and below `top`. -/
theorem Agree.of_frame {top sp : Word} {out : Word → Prop} (hf : env.Frame sp out M X)
    (hlim : env.stackLimit.toNat ≤ sp.toNat) (hsp : sp.toNat ≤ top.toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hout : ∀ a : Word, out a → (env.next M).toNat ≤ a.toNat ∧ a.toNat < top.toNat) : Agree env top M X :=
  ⟨hf.1, fun b hb => hf.getMem_below_next hnx hb fun ho => by have := hout b ho; omega,
    fun b hb => hf.getMem_above hlim (by omega) fun ho => by have := hout b ho; omega⟩

/-- An owned range is kept. -/
theorem Agree.owned {top a : Word} {n : Nat} (h : Agree env top M X) (ho : env.Owned M top a n) :
    ∀ b : Word, a.toNat ≤ b.toNat → b.toNat < a.toNat + n → X.getMem b = M.getMem b := fun b h1 h2 => by
  rcases ho.1 with h3 | h3
  · exact h.below b (by omega)
  · exact h.above b (by omega)

/-- Ownership is kept. -/
theorem Agree.owned_keep {top a : Word} {n : Nat} (h : Agree env top M X) (ho : env.Owned M top a n) :
    env.Owned X top a n := ⟨by have := h.next; rcases ho.1 with h3 | h3 <;> omega, ho.2⟩

/-- The word `a + o` of a range owned at `top`, `o + 8 ≤ n`, is kept. -/
theorem Agree.word {top a : Word} {n o : Nat} (h : Agree env top M X) (ho : env.Owned M top a n) (hon : o + 8 ≤ n) :
    X.getMem (a + BitVec.ofNat 64 o) = M.getMem (a + BitVec.ofNat 64 o) := by
  have e : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := toNat_add_ofNat (by have := ho.2; omega)
  exact h.owned ho _ (by omega) (by omega)

/-- A range below `NEXT` is owned at any `top`. -/
theorem owned_of_live {top a : Word} {n : Nat} (h : a.toNat + n ≤ (env.next M).toNat) : env.Owned M top a n :=
  ⟨.inl h, by have := (env.next M).isLt; omega⟩

/-- The word `a + o` of a range below `NEXT`, `o + 8 ≤ n`, is kept. -/
theorem Agree.below_word {top a : Word} {n o : Nat} (h : Agree env top M X) (hl : a.toNat + n ≤ (env.next M).toNat)
    (hon : o + 8 ≤ n) : X.getMem (a + BitVec.ofNat 64 o) = M.getMem (a + BitVec.ofNat 64 o) :=
  h.word (owned_of_live hl) hon

/-- `Live` is kept. -/
theorem Agree.live {top a : Word} {n : Nat} (h : Agree env top M X) (hl : env.Live M a n) : env.Live X a n := by
  unfold Env.Live at *; have := h.next; omega

/-- **The bytecode kept.** -/
theorem BcT.keep {top a : Word} (h : BcT env M top a) (hA : Agree env top M X) : BcT env X top a := by
  obtain ⟨hw, hal, ho, hv, hb⟩ := h
  have hh := hA.owned ho
  have ep : vecPtr X a = vecPtr M a := hA.word (o := 8) ho (by decide)
  have el : vecLen X a = vecLen M a := hA.word (o := 16) ho (by decide)
  refine ⟨hw, hal, hA.owned_keep ho, vecT_keep hv hA.next fun b h1 h2 => hh b h1 (by
    simp only [Layouts.Bytecode.byteSize]; omega), ?_⟩
  rw [ep, el]
  refine hb.keep (fun j hj => ⟨fun b hb' => ?_, fun b hb' => ?_⟩) hA.next
  · obtain ⟨e1, e2⟩ := elem_lt (s := 24) hv hj
    unfold InRange at hb'; rw [e1] at hb'
    exact hA.below b (by omega)
  · obtain ⟨hbuf, -, -⟩ := vecT_buf (hb j hj).1
    unfold InRange at hb'
    rcases hbuf with h0 | ⟨-, hL, -⟩
    · omega
    · unfold Env.Live at hL; rw [Nat.mul_comm _ 32] at hL; exact hA.below b (by omega)

/-- **The proof kept**, owned at `top`. -/
theorem ProofT.keep {top q : Word} (h : ProofT env M q) (ho : env.Owned M top q Layouts.Proof.byteSize)
    (hA : Agree env top M X) : ProofT env X q := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  unfold Transcript.NextT.StreamWin at *
  rw [hA.word (o := 8) ho (by decide), hA.word (o := 16) ho (by decide)]
  exact h3

/-- The `j`-th of `n` elements of `s` bytes from `P`, `P + s n` below `NEXT`. -/
private theorem elem_at {P : Word} {s n j : Nat} (hl : P.toNat + s * n ≤ (env.next M).toNat) (hj : j < n) :
    (P + BitVec.ofNat 64 (s * j)).toNat = P.toNat + s * j ∧ P.toNat + s * j + s ≤ (env.next M).toNat := by
  have hjs : s * j + s ≤ s * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
  have := (env.next M).isLt
  exact ⟨toNat_add_ofNat (by omega), by omega⟩

/-- A vector of paths kept. -/
private theorem pathsT_keep {top o : Word} (h : PathsT env M o) (hl : o.toNat + 24 ≤ (env.next M).toNat)
    (hA : Agree env top M X) : PathsT env X o := by
  unfold PathsT at *
  rw [show o + 8#64 = o + BitVec.ofNat 64 8 from rfl, show o + 16#64 = o + BitVec.ofNat 64 16 from rfl] at h ⊢
  rw [hA.below_word (o := 8) hl (by decide), hA.below_word (o := 16) hl (by decide)]
  rcases h with h0 | ⟨hal, hL, hw, hj⟩
  · exact .inl h0
  · refine .inr ⟨hal, hA.live hL, hw, fun j hj' => ?_⟩
    unfold Env.Live at hL
    obtain ⟨e1, e2⟩ := elem_at (s := 56) hL hj'
    exact (hj j hj').keep (fun c hc => hA.below_word (o := c) (n := 56) (by rw [e1]; omega)
      (by rcases hc with h | h | h | h <;> subst h <;> decide)) hA.next

/-- **The proof's openings kept**, the proof owned at `top`. -/
theorem OpeningsT.keep {top q : Word} (h : OpeningsT env M q) (ho : env.Owned M top q Layouts.Proof.byteSize)
    (hA : Agree env top M X) : OpeningsT env X q := by
  unfold OpeningsT at *
  rw [show q + 32#64 = q + BitVec.ofNat 64 32 from rfl, show q + 40#64 = q + BitVec.ofNat 64 40 from rfl] at h ⊢
  rw [hA.word (o := 32) ho (by decide), hA.word (o := 40) ho (by decide)]
  rcases h with h0 | ⟨hal, hL, hw, hk⟩
  · exact .inl h0
  · refine .inr ⟨hal, hA.live hL, hw, fun k hk' => ?_⟩
    unfold Env.Live at hL
    obtain ⟨e1, e2⟩ := elem_at (s := 24) hL hk'
    exact pathsT_keep (hk k hk') (by rw [e1]; omega) hA

/-! ## `BaseM` across calls and stores -/

/-- Ownership from any stack top is kept: it reads only `NEXT`. -/
theorem Agree.owned_mono {top t a : Word} {n : Nat} (h : Agree env top M X) (ho : env.Owned M t a n) :
    env.Owned X t a n := ⟨by have := h.next; rcases ho.1 with h3 | h3 <;> omega, ho.2⟩

/-- A store at or above `NEXT`, below `top`, not `NEXT`, keeps the agreement. -/
theorem Agree.setMem {top a v : Word} (h : Agree env top M X) (hlo : (env.next M).toNat ≤ a.toNat)
    (hhi : a.toNat < top.toNat) (hne : a ≠ env.nextAddr) : Agree env top M (X.setMem a v) := by
  have en : env.next (X.setMem a v) = env.next X := Tactic.next_setMem hne
  refine ⟨by rw [en]; exact h.next, fun b hb => ?_, fun b hb => ?_⟩
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]; exact h.below b hb
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]; exact h.above b hb

/-- **A store into the result** (`Out`, at or above `top`) keeps `Mem`. -/
theorem mem_out {ret top a v : Word} {regs : Reg → Word} {m : MachineState} (h : Mem env ret top regs m M)
    (ho : Out regs m a) (ha : top.toNat ≤ a.toNat) (hlim : env.stackLimit.toNat + 104 ≤ top.toNat) :
    Mem env ret top regs m (M.setMem a v) := by
  have hlay := env.layout
  have hne : a ≠ env.nextAddr := Tactic.ne_of_toNat (by omega)
  refine ⟨Tactic.frame_out h.1 ho hne, by rw [MachineState.code_setMem]; exact h.2.1,
    Tactic.static_store h.2.2.1 (by omega), h.2.2.2.keep (K := 104) (by omega) (fun x h1 h2 => ?_) slots⟩
  exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))

/-- **`BaseM` kept** by a memory with `Mem`, agreeing, and keeping the transcript's 360 bytes. -/
theorem BaseM.keep {ret top : Word} {regs : Reg → Word} {m : MachineState} (hB : BaseM env ret top regs m M)
    (hM' : Mem env ret top regs m X) (hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize)
    (hA : Agree env top M X) (hlim : 1264 ≤ top.toNat)
    (htr : ∀ a : Word, top.toNat ≤ a.toNat + 1112 → a.toNat + 752 < top.toNat → X.getMem a = M.getMem a) :
    BaseM env ret top regs m X := by
  obtain ⟨-, hT, hO, h328⟩ := hB
  have e : (tr top).toNat = top.toNat - 1112 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have w : ∀ o, o + 8 ≤ 360 → X.getMem (tr top + BitVec.ofNat 64 o) = M.getMem (tr top + BitVec.ofNat 64 o) :=
    fun o ho => htr _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  have k328 : X.getMem (tr top + 328#64) = M.getMem (tr top + 328#64) := w 328 (by omega)
  refine ⟨hM', hT.of_get (by simpa using w 0 (by omega)) (w 320 (by omega)) k328 ?_ ?_,
    ⟨hA.owned_mono hO.1, by rw [k328]; exact hA.owned_mono hO.2⟩, k328.trans h328⟩
  · rw [h328]; exact hA.word (o := 8) hpO (by decide)
  · rw [h328]; exact hA.word (o := 16) hpO (by decide)

/-- **A callee from `sp top` writing only frame words below the slots**: `Mem` and the agreement. -/
theorem mem_call {ret top : Word} {regs : Reg → Word} {m : MachineState} {out' : Word → Prop}
    (hM : Mem env ret top regs m M) (hf : env.Frame (sp top) out' M X)
    (hout : ∀ a, out' a → top.toNat ≤ a.toNat + 1264 ∧ a.toNat + 104 < top.toNat) (hc : X.code = M.code)
    (hst : env.Static X) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) :
    Mem env ret top regs m X ∧ Agree env top M X ∧
      ∀ a : Word, top.toNat ≤ a.toNat + 1264 → ¬ out' a → X.getMem a = M.getMem a := by
  have hlay := env.layout
  have esp : (sp top).toNat = top.toNat - 1264 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨h1, h2⟩ := hM.call_at slots (by omega) hlim esp hf (fun a ha => by have := hout a ha; omega)
    (Tactic.frame_above_out hf (by omega)) hc hst
  exact ⟨h1, Agree.of_frame hf (by omega) (by omega) hM.1.2.1 fun a ha => by
    have := hout a ha; have := hM.1.2.1; omega,
    fun a ha => h2 a (by omega)⟩

/-- **A callee writing the transcript** (and frame words below the slots), with its post: `BaseM` and the
    agreement. -/
theorem BaseM.call {ret top : Word} {regs : Reg → Word} {m : MachineState} {out' : Word → Prop}
    (hB : BaseM env ret top regs m M) (hf : env.Frame (sp top) out' M X)
    (hout : ∀ a, out' a → top.toNat ≤ a.toNat + 1264 ∧ a.toNat + 104 < top.toNat) (hc : X.code = M.code)
    (hst : env.Static X) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hT : TranscriptAtT env X (tr top)) (hO : OwnedT env X (sp top) (tr top))
    (h328 : X.getMem (tr top + 328#64) = M.getMem (tr top + 328#64)) :
    BaseM env ret top regs m X ∧ Agree env top M X := by
  obtain ⟨h1, h2, -⟩ := mem_call hB.1 hf hout hc hst hlim
  exact ⟨⟨h1, hT, hO, h328.trans hB.2.2.2⟩, h2⟩

/-- **A callee not writing the transcript**: `BaseM` and the agreement. -/
theorem BaseM.callKeep {ret top : Word} {regs : Reg → Word} {m : MachineState} {out' : Word → Prop}
    (hB : BaseM env ret top regs m M) (hpO : env.Owned M top (regs .x13) Layouts.Proof.byteSize)
    (hf : env.Frame (sp top) out' M X)
    (hout : ∀ a, out' a → top.toNat ≤ a.toNat + 1264 ∧ a.toNat + 104 < top.toNat ∧
      (top.toNat ≤ a.toNat + 752 ∨ a.toNat + 1112 < top.toNat))
    (hc : X.code = M.code) (hst : env.Static X) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) :
    BaseM env ret top regs m X ∧ Agree env top M X := by
  obtain ⟨h1, h2, h3⟩ := mem_call hB.1 hf (fun a ha => ⟨(hout a ha).1, (hout a ha).2.1⟩) hc hst hlim
  exact ⟨hB.keep h1 hpO h2 (by omega) fun a ha1 ha2 => h3 a (by omega) fun ho => by
    have := hout a ho; omega, h2⟩

end Rv64mc.Proof.WalkT
