module

public import X86Bridge.WitDeployedList
public import X86Bridge.WitDeployedRd
public import X86Bridge.WitRelTop

/-!
# The deployed limits from one bound on the input's length

The input's length is at most `X86.End.maxInputBytes` (`2^32`), the end statement's deployed limit
(`X86.End.Args.inputMax`): the decoder itself bounds no total length. `NodeDeployedB`: a memory with the image holds
each signer's element (`NodeRoom`, proved: `WitRoom.nodeRoom`). `nodeDeployed_of` derives from them what
`NodeDeployed` asks on the inputs within the limit: the plan's claim lists fit `u64` (`InputLimits.nX`, `nS`) and the
node's counts are `u32` (`Small`). The decoder reads at least `64` bytes per signer and per claim (`decodeW_total`), so
at most `2^26` claims enter.
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.FvEntry LeanVM.Node
open LeanVM.Guest.Prover
open X86.Pilot.FvPModel (CompiledV InputW varsOf decodeW)

/-- **A memory with the image loaded holds each decoded signer's element** (the bytes the signer task reads). -/
structure NodeRoom {hHost : XHost} (c : CompiledV) : Prop where
  xmss : ∀ (input : List UInt8) (i : InputW), decodeW (varsOf c) input = some i → ∀ s ∈ i.xmss,
    ∃ p : MachineData × BitVec 64, X86.Code.ImageLoaded p.1 ∧ Mapped p.1.dmem p.2 2468 ∧
      X86.Pilot.ADCallees.bytesAt p.1.dmem p.2 2468 = X86.Pilot.FvPModel.xElem s
  sphincs : ∀ (input : List UInt8) (i : InputW), decodeW (varsOf c) input = some i → ∀ s ∈ i.sphincs,
    ∃ p : MachineData × BitVec 64, X86.Code.ImageLoaded p.1 ∧ Mapped p.1.dmem p.2 7804 ∧
      X86.Pilot.ADCallees.bytesAt p.1.dmem p.2 7804 = X86.Pilot.FvPModel.sElem s

/-- **The deployed limits beyond the input's length**: the image leaves room for the signers. The length bound is the
end statement's precondition (`X86.End.Args.inputMax`), not a property of the decoder. -/
structure NodeDeployedB {hHost : XHost} (c : CompiledV) : Prop where
  room : NodeRoom (hHost := hHost) c

theorem sum_ge_mem {l : List ℕ} {n : ℕ} (h : n ∈ l) : n ≤ l.sum := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons a t ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h
      omega

/-- **At most `2^26` claims enter.** -/
theorem counts_of {c : CompiledV} {input : List UInt8} {i : InputW} (hdec : decodeW (varsOf c) input = some i)
    (hb : input.length ≤ X86.End.maxInputBytes) :
    (EndDecode.inputOf i).toInput.xmss.length + ((EndDecode.inputOf i).toInput.children.map
        fun x => x.1.leanXmss.length).sum +
      ((EndDecode.inputOf i).toInput.sphincs.length + ((EndDecode.inputOf i).toInput.children.map
        fun x => x.1.leanSphincs.length).sum) ≤ 2 ^ 26 := by
  have h := decodeW_total hdec
  have hb' : input.length ≤ 2 ^ 32 := hb
  have e1 : (EndDecode.inputOf i).toInput.xmss.length = i.xmss.length := by
    simp [Decode.InputW.toInput, EndDecode.inputOf]
  have e2 : (EndDecode.inputOf i).toInput.sphincs.length = i.sphincs.length := by
    simp [Decode.InputW.toInput, EndDecode.inputOf]
  have e3 : ((EndDecode.inputOf i).toInput.children.map fun x => x.1.leanXmss.length) =
      i.children.map fun c => c.1.xmss.length := by
    simp [Decode.InputW.toInput, EndDecode.inputOf, List.map_map, Function.comp_def, Decode.toChild,
      Decode.ClaimsW.toClaims, EndDecode.childOf, EndDecode.claimsOf]
  have e4 : ((EndDecode.inputOf i).toInput.children.map fun x => x.1.leanSphincs.length) =
      i.children.map fun c => c.1.sphincs.length := by
    simp [Decode.InputW.toInput, EndDecode.inputOf, List.map_map, Function.comp_def, Decode.toChild,
      Decode.ClaimsW.toClaims, EndDecode.childOf, EndDecode.claimsOf]
  rw [e1, e2, e3, e4]
  have e5 : (i.children.map fun c => c.1.xmss.length + c.1.sphincs.length).sum =
      (i.children.map fun c => c.1.xmss.length).sum + (i.children.map fun c => c.1.sphincs.length).sum := by
    induction i.children with
    | nil => rfl
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      omega
  omega

end X86Bridge.Wit

end
