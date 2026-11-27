/-
  Rv64mc.Proof.WalkT.KeepPre

  What keeps `walk`'s entry objects across its calls and stores: a memory `X` agreeing with `M` below `NEXT` and at or
  above `top`, `NEXT` no lower (`Agree`), keeps the bytecode (`BcT.keep`), the proof (`ProofT.keep`) and its openings
  (`OpeningsT.keep`) owned at `top`: their headers lie below `NEXT` or at or above `top`, and every buffer they point to
  (but the proof's stream, which `ProofT` only asks in a window) below `NEXT`.

  ## Main definitions

  * `Agree`

  ## Main results

  * `Agree.of_frame`, `Agree.owned`, `Agree.below`, `Agree.trans`, `BcT.keep`, `ProofT.keep`, `OpeningsT.keep`
-/

import Rv64mc.Proof.WalkT.Keep

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.FormReprT (vecT_lt vecT_buf vecT_keep)
open Rv64mc.Proof.Transcript.TranscriptReprT (ProofT)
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

end Rv64mc.Proof.WalkT
