/-
  Rv64mc.Proof.Bus.BusBalW.Mid.BcGhost

  The bytecode at `Bytecode::evaluate`'s call (instruction 344) of `verify_bus_balance`: the entry's `BytecodeAt`
  kept but for its digest (`fiat_shamir_iv`, bytes `32` to `64` of the header), which the entry does not own (it
  owns the header's first `32` bytes, `BusBalT.LayoutT`) and `evaluate` does not read. `ghostBc X a bc` is `bc` with
  the digest `X` holds; `Model.evaluateRust` and the length are `bc`'s.

  ## Main definitions

  * `ghostBc`

  ## Main results

  * `ghostBc_eval`, `ghostBc_len`, `ghostBc_at`
-/

import Rv64mc.Proof.Layout.BuildLayoutF.TailOkLay

namespace Rv64mc.Proof.Bus.BusBalW.Mid

open RiscvZkvm.Rv64 Rv64mc.Spec.Runtime Rv64mc.Model
open Rv64mc.Spec.Transcript (LiveVecAt ArrayAt HeapKept)
open LeanVM.Protocol.Verifier (BusBlock)

variable {env : Env}

/-- `bc` with the digest `X` holds at `a`'s `fiat_shamir_iv`. -/
def ghostBc (X : MachineState) (a : Word) (bc : BytecodeRust) : BytecodeRust :=
  { bc with fiatShamirIv := (List.range 32).map fun k =>
      X.getByte (a + BitVec.ofNat 64 Layouts.Bytecode.fiat_shamir_iv + BitVec.ofNat 64 k) }

theorem ghostBc_eval (X : MachineState) (a : Word) (bc : BytecodeRust) (pt : List LeanVM.Parameters.E) :
    evaluateRust (ghostBc X a bc) pt = evaluateRust bc pt := rfl

theorem ghostBc_len (X : MachineState) (a : Word) (bc : BytecodeRust) : (ghostBc X a bc).len = bc.len := rfl

/-- **The bytecode with `X`'s digest at `X`**: its header's first `32` bytes and the heap below `NEXT` kept. -/
theorem ghostBc_at {m X : MachineState} {a : Word} {bc : BytecodeRust} (hb : Spec.Walk.BytecodeAt env m a bc)
    (hal : a.toNat % 8 = 0) (ha : a.toNat + 64 < 2 ^ 64) (hn : (env.next m).toNat ≤ (env.next X).toNat)
    (hk : ∀ x : Word, x.toNat < (env.next m).toNat ∨ (a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 32) →
      X.getMem x = m.getMem x) : Spec.Walk.BytecodeAt env X a (ghostBc X a bc) := by
  have hK : HeapKept env m X := ⟨hn, fun b hb => hk b (.inl hb)⟩
  have kb : ∀ b : Word, b.toNat < (env.next m).toNat → X.getByte b = m.getByte b := fun b hb =>
    getByte_congr (hk _ (.inl (by have := toNat_alignToDword b; omega)))
  have hnx := (env.next m).isLt
  obtain ⟨hlen, hiv, hblk⟩ := hb
  refine ⟨?_, ?_, ?_⟩
  · have e : (a + BitVec.ofNat 64 Layouts.Bytecode.len).toNat = a.toNat + 24 := toNat_add_ofNat (by
      simp only [Layouts.Bytecode.len]; omega)
    rw [hk _ (.inr ⟨by omega, by omega⟩)]
    exact hlen
  · have e1 : (a + BitVec.ofNat 64 Layouts.Bytecode.fiat_shamir_iv).toNat = a.toNat + 32 :=
      toNat_add_ofNat (by simp only [Layouts.Bytecode.fiat_shamir_iv]; omega)
    refine ⟨by simp [ghostBc], by rw [e1]; simp [ghostBc]; omega, fun k hk' => ?_⟩
    simp only [ghostBc, List.getElem_map, List.getElem_range]
  · have e0 : a + BitVec.ofNat 64 Layouts.Bytecode.blocks = a := BitVec.add_zero a
    rw [e0] at hblk ⊢
    refine hblk.keep' hK (by simp only [Layouts.Vec.byteSize]; omega)
      (fun b hb => hk b (.inr (by unfold InRange at hb; simp only [Layouts.Vec.byteSize] at hb; omega)))
      fun ptr hl hbl k hk' => ?_
    refine (hbl k hk').keep hK (Spec.Transcript.ArrayAt.live_elem hl hk') fun ptr' hl' hm j hj => ?_
    have hlj := Spec.Transcript.ArrayAt.live_elem hl' hj
    obtain ⟨hw, hpos⟩ := hm j hj
    set b := ptr' + BitVec.ofNat 64 (Layouts.KVecU16.byteSize * j) with hbdef
    unfold Env.Live at hlj
    simp only [Layouts.KVecU16.byteSize] at hlj
    have e0 : b + BitVec.ofNat 64 Layouts.KVecU16.f0 = b := BitVec.add_zero b
    have e8 : (b + BitVec.ofNat 64 Layouts.KVecU16.f1).toNat = b.toNat + 8 := toNat_add_ofNat (by
      simp only [Layouts.KVecU16.f1]; omega)
    refine ⟨by rw [e0] at hw ⊢; rw [hK.2 _ (by omega)]; exact hw, ?_⟩
    refine hpos.keep hK (by unfold Env.Live; rw [e8]; simp only [Layouts.Vec.byteSize]; omega)
      fun pq hlq hh => ⟨hh.1, fun i hi => ?_⟩
    unfold Env.Live at hlq
    have h1 := hh.1
    rw [kb _ (by rw [toNat_add_ofNat (by omega)]; omega), kb _ (by rw [toNat_add_ofNat (by omega)]; omega)]
    exact hh.2 i hi

end Rv64mc.Proof.Bus.BusBalW.Mid
