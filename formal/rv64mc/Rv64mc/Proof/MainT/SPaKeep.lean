/-
  Rv64mc.Proof.MainT.SPaKeep

  What the parts inside `main`'s path loop (`SPa`, `SLf`, `SLe`) share: `Fr` and `PA` kept by a step that keeps the
  saved slots, the frame words `Fr` and `PA` read (`sp + 0x10` to `sp + 0x48` and the bytecode's, the reader's
  given apart), every word below `Mp`'s `NEXT` (and so `M0`'s and `Mh`'s), and the registers `PA` reads.

  ## Main results

  * `PA.next_le`, `keep`, `keepR`, `grow_call`
-/

import Rv64mc.Proof.MainT.Cuts

namespace Rv64mc.Proof.MainT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- The frame word `sp + o` at `top + c`, `c = 2^64 - 416 + o`, as a number. -/
theorem fw {top : Word} {c : Nat} (hc : 2 ^ 64 - 416 ≤ c) (hc' : c < 2 ^ 64) (ht : 416 ≤ top.toNat) :
    (top + BitVec.ofNat 64 c).toNat = top.toNat - (2 ^ 64 - c) := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- Inside the path loop, `M0`'s and `Mh`'s `NEXT` at most `Mp`'s, and `Mp`'s at most the memory's. -/
theorem PA.next_le {M0 Mh Mp M : MachineState} {R : Reg → Word} {k i : Nat} (h : PA env top M0 Mh Mp k i R M) :
    (env.next M0).toNat ≤ (env.next Mp).toNat ∧ (env.next Mh).toNat ≤ (env.next Mp).toNat ∧
      (env.next Mp).toNat ≤ (env.next M).toNat := by
  obtain ⟨-, -, -, -, hx20, -, -, h0h, -, -, hGp, hn⟩ := h
  rcases hn with hn | ⟨a, b, -⟩
  · omega
  · exact ⟨by omega, by omega, hGp.1⟩

/-- **`Fr` and `PA` kept** by a step from `M` to `X`: the saved slots and the reader given in `X`, the frame words
    `sp + 0x10` to `sp + 0x48` and the bytecode's kept, every memory that `M` grew from with `NEXT` at most `Mp`'s
    one `X` grew from, `NEXT` not lowered, `sp`, `s0`, `s1`, `s4` kept. -/
theorem keep {M0 Mh Mp M X : MachineState} {R R' : Reg → Word} {k i : Nat}
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (hF : Fr env ret top regs m M0 R M) (hP : PA env top M0 Mh Mp k i R M)
    (hM : Mem env ret top regs m X) (hRB : Runtime.InputDigestT.ReaderB env (top + 18446744073709551272#64) X)
    (hg : ∀ B, Grow env B M → (env.next B).toNat ≤ (env.next Mp).toNat → Grow env B X)
    (hnx : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ a : Word, (top.toNat - 400 ≤ a.toNat ∧ a.toNat < top.toNat - 344) ∨
      (top.toNat - 328 ≤ a.toNat ∧ a.toNat < top.toNat - 264) → X.getMem a = M.getMem a)
    (h2 : R' .x2 = R .x2) (h8 : R' .x8 = R .x8) (h9 : R' .x9 = R .x9) (h20 : R' .x20 = R .x20) :
    Fr env ret top regs m M0 R' X ∧ PA env top M0 Mh Mp k i R' X := by
  have ht : 416 ≤ top.toNat := by omega
  obtain ⟨hR2, -, -, hBc, hG0, hbc, h0⟩ := hF
  obtain ⟨⟨hpl1, hpl2⟩, hkk, hkph, hx9, hx20, hD, hGh, h0h, hPh, hDP, hGp, hn⟩ := hP
  have hmp : (env.next Mh).toNat ≤ (env.next Mp).toNat := by
    rcases hn with hn | ⟨a, b, -⟩
    · omega
    · omega
  have r216 := hk (top + 18446744073709551216#64) (.inl (by rw [fw (by omega) (by omega) ht]; omega))
  have r232 := hk (top + 18446744073709551232#64) (.inl (by rw [fw (by omega) (by omega) ht]; omega))
  have r240 := hk (top + 18446744073709551240#64) (.inl (by rw [fw (by omega) (by omega) ht]; omega))
  have r248 := hk (top + 18446744073709551248#64) (.inl (by rw [fw (by omega) (by omega) ht]; omega))
  have r264 := hk (top + 18446744073709551264#64) (.inl (by rw [fw (by omega) (by omega) ht]; omega))
  have e288 := fw (c := 18446744073709551288) (by omega) (by omega) ht
  refine ⟨⟨by rw [h2]; exact hR2, hM, hRB, hBc, hg _ hG0 (by omega),
    fun b h1 h3 => (hk b (.inr (by omega))).trans (hbc b h1 h3), h0⟩, ?_⟩
  unfold PA PL Ph
  rw [r216, r232, r240, r248, r264, h8, h9, h20]
  exact ⟨⟨hpl1.grow hnx, hpl2.grow hnx⟩, hkk, hkph, hx9, hx20, hD, hg _ hGh hmp, h0h, hPh, hDP,
    hg _ hGp (Nat.le_refl _), hn⟩

/-- **`keep` with the reader's two words kept.** -/
theorem keepR {M0 Mh Mp M X : MachineState} {R R' : Reg → Word} {k i : Nat}
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (hF : Fr env ret top regs m M0 R M) (hP : PA env top M0 Mh Mp k i R M) (hM : Mem env ret top regs m X)
    (hg : ∀ B, Grow env B M → (env.next B).toNat ≤ (env.next Mp).toNat → Grow env B X)
    (hnx : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ a : Word, (top.toNat - 400 ≤ a.toNat ∧ a.toNat < top.toNat - 328) ∨
      (top.toNat - 328 ≤ a.toNat ∧ a.toNat < top.toNat - 264) → X.getMem a = M.getMem a)
    (h2 : R' .x2 = R .x2) (h8 : R' .x8 = R .x8) (h9 : R' .x9 = R .x9) (h20 : R' .x20 = R .x20) :
    Fr env ret top regs m M0 R' X ∧ PA env top M0 Mh Mp k i R' X := by
  have ht : 416 ≤ top.toNat := by omega
  have e1 : inputPtrAt (top + 18446744073709551272#64) = top + 18446744073709551272#64 := by simp [inputPtrAt]
  have e2 : inputLenAt (top + 18446744073709551272#64) = top + 18446744073709551280#64 := by
    simp only [inputLenAt, Layouts.Input.f0, Layouts.SliceE.len]; rw [BitVec.add_assoc]; rfl
  have hRB := hF.2.2.1.of_eq (M := X)
    (by rw [e1]; exact hk _ (.inl (by rw [fw (by omega) (by omega) ht]; omega)))
    (by rw [e2]; exact hk _ (.inl (by rw [fw (by omega) (by omega) ht]; omega)))
  exact keep hlim hF hP hM hRB hg hnx (fun a ha => hk a (ha.imp_left fun h => ⟨h.1, by omega⟩)) h2 h8 h9 h20

/-- A callee's frame from a stack pointer above the heap, writing only stack words, grows its caller's memory. -/
theorem grow_call {M X : MachineState} {sp : Word} {out : Word → Prop} (hf : env.Frame sp out M X)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (hout : ∀ a, out a → env.stackLimit.toNat ≤ a.toNat) :
    Grow env M X :=
  (Grow.refl M).frame hf hnx fun a ha => by have := env.layout; have := hout a ha; omega

end Rv64mc.Proof.MainT
