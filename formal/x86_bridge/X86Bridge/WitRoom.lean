module

public import X86Bridge.WitDeployed
public import X86Bridge.WitDecLens
public import X86Bridge.Basic
public import X86.Pilot.EndGate

/-!
# The image leaves room for each signer's element

`nodeRoom`: for every guest, each decoded signer's element (2468 or 7804 bytes) is the bytes at some address of some
memory with the image loaded: `X86.Pilot.EndGate`'s gate state, with the element as its input (`room_of`). So
`NodeDeployedB` holds (`nodeDeployedB`).
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 X86.End
open X86.Pilot.FvPModel (CompiledV InputW varsOf decodeW xElem sElem)

theorem xElem_length {s : List UInt8 × List UInt8 × List UInt8} (h : Decode.SigLens 2404 s) :
    (xElem s).length = 2468 := by
  obtain ⟨h1, h2, h3⟩ := h
  simp [xElem, List.range_succ, h1, h2, h3]

theorem sElem_length {s : List UInt8 × List UInt8 × List UInt8} (h : Decode.SigLens 7740 s) :
    (sElem s).length = 7804 := by
  obtain ⟨h1, h2, h3⟩ := h
  simp [sElem, X86.Pilot.FvPModel.sOff, X86.Pilot.FvPModel.sHt, List.range_succ, h1, h2, h3]

section

attribute [local instance] X86.NonVacuity.codeXHost X86.NonVacuity.pool

/-- **Some memory with the image loaded holds any bytes** of at most `2^32`: the gate's state with them as input. -/
theorem room_of (bs : List UInt8) (hn : bs.length ≤ 2 ^ 32) :
    ∃ p : MachineData × BitVec 64, X86.Code.ImageLoaded p.1 ∧ Mapped p.1.dmem p.2 bs.length ∧
      X86.Pilot.ADCallees.bytesAt p.1.dmem p.2 bs.length = bs := by
  obtain ⟨ha, hin, -⟩ := X86.Pilot.EndGate.args_gate (fvTarget []) rfl rfl
    (by show ([] : List UInt8).length ≤ _; simp) bs hn 0 (by simp)
  have hl : (reg (X86.Pilot.EndGate.gateState (fvTarget []).guestBytes bs 0) .rcx).toNat = bs.length := by
    have := congrArg List.length hin
    simpa [inputOf, bytesOf] using this
  refine ⟨(X86.Pilot.EndGate.gateState (fvTarget []).guestBytes bs 0,
    reg (X86.Pilot.EndGate.gateState (fvTarget []).guestBytes bs 0) .rdx), ha.image, ?_, ?_⟩
  · rw [← hl]
    exact ha.input
  · rw [← hl]
    exact hin

/-- **`NodeRoom` holds** for every guest. -/
theorem nodeRoom (c : CompiledV) : NodeRoom (hHost := X86.NonVacuity.codeXHost) c where
  xmss input i hdec s hs := by
    have hD : Decode.decodeW (varsOf c) input = some (EndDecode.inputOf i) := by
      rw [EndDecode.decodeW_eq, hdec]
      rfl
    have hl := xElem_length ((Decode.decodeW_lens hD).xmss s hs)
    obtain ⟨p, h1, h2, h3⟩ := room_of (xElem s) (by rw [hl]; norm_num)
    refine ⟨p, h1, ?_, ?_⟩
    · rw [← hl]
      exact h2
    · rw [← hl]
      exact h3
  sphincs input i hdec s hs := by
    have hD : Decode.decodeW (varsOf c) input = some (EndDecode.inputOf i) := by
      rw [EndDecode.decodeW_eq, hdec]
      rfl
    have hl := sElem_length ((Decode.decodeW_lens hD).sphincs s hs)
    obtain ⟨p, h1, h2, h3⟩ := room_of (sElem s) (by rw [hl]; norm_num)
    refine ⟨p, h1, ?_, ?_⟩
    · rw [← hl]
      exact h2
    · rw [← hl]
      exact h3

/-- **`NodeDeployedB` holds** for every guest. -/
theorem nodeDeployedB (c : CompiledV) : NodeDeployedB (hHost := X86.NonVacuity.codeXHost) c := ⟨nodeRoom c⟩

end

end X86Bridge.Wit

end
