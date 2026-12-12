module

public import LeanSphincs.Proof.SmallBudget.Linear.Rate
public import LeanSphincs.Proof.ScanSigner.FairShare

@[expose] public section

/-! Input classes against the linear potential: a message-digest input is no chain, encoding or FORS
leaf input, and a FORS leaf query is determined by its coordinate and value. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.PotentialA

variable [Params]

open Concrete HiddenGraph HiddenDebt HiddenBridge HiddenCost EncodingCode

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable

theorem msg_ne_chain {x : HashInput} (hx : ForsSigner.IsMsgInput x) {p : PublicParameter} {l : OtsKey}
    {i : ChainIndex} {st : ChainStep} {v : Digest} : x ≠ chainInput p l i st v := by
  obtain ⟨p', root, message, randomness, rfl⟩ := hx
  exact messageDigestInput_ne_tweakable _ _ _ _ _ _ _ (by rw [bytesLE_length]; omega)

/-- A message-digest input is `3 n + 78` bytes; an encoding input at an `n`-byte message is `2 n + 26`. -/
theorem msg_ne_enc {x : HashInput} (hx : ForsSigner.IsMsgInput x) {p : PublicParameter} {l : OtsKey}
    {m : HashInput} {c : Counter} (hm : m.length = hashBytes) : x ≠ Wots.encodingInput p l.1 l.2.1 l.2.2 m c := by
  obtain ⟨p', root, message, randomness, rfl⟩ := hx
  exact messageDigestInput_ne_tweakable _ _ _ _ _ _ _
    (by rw [List.length_append, hm, bytesBE_length]; have := hashBytes_eq; omega)

theorem msg_ne_fleaf {x : HashInput} (hx : ForsSigner.IsMsgInput x) {p : PublicParameter} {f : FIn} :
    x ≠ f.input p := by
  obtain ⟨p', root, message, randomness, rfl⟩ := hx
  exact messageDigestInput_ne_tweakable _ _ _ _ _ _ _ (by rw [bytesLE_length]; omega)

theorem fin_eq_of_inC {f : FIn} {index : Index} {κ : FTree} {leaf : FLeaf} {v : Digest}
    (h : ((Address.fleaf index κ leaf).inputCoordinate, v) = (f.inC, f.v)) :
    f = FIn.mk index κ leaf v := by
  obtain ⟨index', κ', leaf', v'⟩ := f
  have hc : Coordinate.fors index κ leaf 0 = Coordinate.fors index' κ' leaf' 0 := congrArg Prod.fst h
  have hv : v = v' := congrArg Prod.snd h
  rw [Coordinate.fors.injEq] at hc
  obtain ⟨rfl, rfl, rfl, -⟩ := hc
  rw [hv]

end leanSphincs.Security.PotentialA
