module

public import X86Bridge.WitDeployedList
public import X86Bridge.WitDeployedRd
public import X86Bridge.WitRelTop

/-!
# The deployed limits from one bound on the input's length

`NodeDeployedB`: a decoded input is under `2^32` bytes (a `u32` length), and a memory with the image holds each
signer's element (satisfiable: a loaded image leaves room). `nodeDeployed_of` derives from them what `NodeDeployed`
asked: the plan's claim lists fit `u64` (`InputLimits.nX`, `nS`) and the node's counts are `u32` (`Small`). The decoder
reads at least `64` bytes per signer and per claim (`decodeW_total`), so the claims that enter are fewer than `2^26`.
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

/-- **The deployed limits**: a decoded input is under `2^32` bytes, and the image leaves room for the signers. -/
structure NodeDeployedB {hHost : XHost} (c : CompiledV) : Prop where
  bound : ∀ (input : List UInt8) (i : InputW), decodeW (varsOf c) input = some i → input.length < 2 ^ 32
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

/-- **The claims that enter are fewer than `2^26`.** -/
theorem counts_of {c : CompiledV} {input : List UInt8} {i : InputW} (hdec : decodeW (varsOf c) input = some i)
    (hb : input.length < 2 ^ 32) :
    (EndDecode.inputOf i).toInput.xmss.length + ((EndDecode.inputOf i).toInput.children.map
        fun x => x.1.leanXmss.length).sum +
      ((EndDecode.inputOf i).toInput.sphincs.length + ((EndDecode.inputOf i).toInput.children.map
        fun x => x.1.leanSphincs.length).sum) < 2 ^ 26 := by
  have h := decodeW_total hdec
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
