/-
  Rv64mc.Proof.Bus.BusBalW.Head.Keep

  What the head of `verify_bus_balance`'s functional proof keeps between its transcript calls: `TrK X Y`, every word
  below `NEXT` in `X` and every word at or above the entry's stack top `top` kept, `NEXT` no lower. It holds across a
  store into the frame (`TrK.set`) and a call whose writes lie in the frame or above `NEXT` (`trK_frame`), and it
  keeps the transcript (`tr_keep`), whose words lie at or above `top` and whose proof is allocated or in a caller's
  frame.

  ## Main definitions

  * `TrK`

  ## Main results

  * `TrK.refl`, `TrK.trans`, `TrK.set`, `trK_frame`, `tr_keep`, `EListAt.keepT`
-/

import Rv64mc.Proof.Bus.BusBalW.Head.Run

namespace Rv64mc.Proof.Bus.BusBalW.Head

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript

variable {env : Env} {top : Word} {X Y Z : MachineState}

/-- **The heap below `NEXT` in `X` and the words at or above `top` kept** in `Y`, `NEXT` no lower. -/
def TrK (env : Env) (top : Word) (X Y : MachineState) : Prop :=
  (env.next X).toNat ≤ (env.next Y).toNat ∧
    ∀ b : Word, (b.toNat < (env.next X).toNat ∨ top.toNat ≤ b.toNat) → Y.getMem b = X.getMem b

theorem TrK.refl : TrK env top X X := ⟨le_refl _, fun _ _ => rfl⟩

theorem TrK.trans (h1 : TrK env top X Y) (h2 : TrK env top Y Z) : TrK env top X Z := by
  refine ⟨h1.1.trans h2.1, fun b hb => (h2.2 b ?_).trans (h1.2 b hb)⟩
  have := h1.1
  rcases hb with hb | hb
  · exact .inl (by omega)
  · exact .inr hb

/-- **`TrK` across a store** between the heap's end and `top`, which keeps `NEXT`. -/
theorem TrK.set (h : TrK env top X Y) {a v : Word} (ha1 : env.stackLimit.toNat ≤ a.toNat)
    (ha2 : a.toNat < top.toNat) (hnY : (env.next Y).toNat ≤ env.heapEnd.toNat)
    (hn : env.next (Y.setMem a v) = env.next Y) : TrK env top X (Y.setMem a v) := by
  have hl := env.layout
  refine ⟨by rw [hn]; exact h.1, fun b hb => ?_⟩
  have := h.1
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rcases hb with hb | hb <;> omega))]
  exact h.2 b hb

/-- **`TrK` across a call** from `sp`, below `top`, whose writes lie in `[sp, top)` or above `NEXT`. -/
theorem trK_frame {sp : Word} {out : Word → Prop} (hf : env.Frame sp out X Y)
    (hlim : env.stackLimit.toNat ≤ sp.toNat) (hsp : sp.toNat ≤ top.toNat)
    (hnX : (env.next X).toNat ≤ env.heapEnd.toNat)
    (hout : ∀ b, out b → (sp.toNat ≤ b.toNat ∧ b.toNat < top.toNat) ∨
      ((env.next X).toNat ≤ b.toNat ∧ b.toNat < env.heapEnd.toNat)) :
    TrK env top X Y := by
  have hl := env.layout
  refine ⟨hf.1, fun b hb => ?_⟩
  rcases hb with hb | hb
  · exact hf.getMem_below_next hnX hb fun ho => by rcases hout b ho with h | h <;> omega
  · exact hf.getMem_above hlim (by omega) fun ho => by rcases hout b ho with h | h <;> omega

/-- **The transcript kept by `TrK`**: its words at or above `top`, its proof allocated or at or above `top`. -/
theorem tr_keep {a : Word} {tj : Model.TState} (hT : TranscriptAt env X a tj) (ha : top.toNat ≤ a.toNat)
    (ha2 : a.toNat + Layouts.Transcript.byteSize < 2 ^ 64)
    (hq : (proofAddr X a).toNat + Layouts.Proof.byteSize ≤ (env.next X).toNat ∨ top.toNat ≤ (proofAddr X a).toNat)
    (hk : TrK env top X Y) : TranscriptAt env Y a tj := by
  refine hT.keep ha2 (fun b hb => hk.2 b (.inr (by unfold InRange at hb; omega))) (fun b hb => hk.2 b ?_)
    ⟨hk.1, fun b hb => hk.2 b (.inl hb)⟩
  unfold InRange at hb
  unfold proofAddr at hq
  rcases hq with h | h
  · exact .inl (by omega)
  · exact .inr (by omega)

/-- **A slice kept by `TrK`**: empty, or allocated. -/
theorem EListAt.keepT {a : Word} {es : List (Word × Word)} (h : EListAt X a es)
    (hl : es = [] ∨ env.Live X a (Layouts.E.byteSize * es.length)) (hk : TrK env top X Y) : EListAt Y a es := by
  rcases hl with rfl | hl
  · exact ⟨h.1, fun k hk => absurd hk (by simp)⟩
  · exact h.keep fun b hb => hk.2 b (.inl (by unfold InRange at hb; unfold Env.Live at hl; omega))

end Rv64mc.Proof.Bus.BusBalW.Head

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Head.tr_keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Head.tr_keep
