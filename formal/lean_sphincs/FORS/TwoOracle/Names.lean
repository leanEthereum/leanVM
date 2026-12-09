module

public import FORS.TwoOracle.Sample
public import FORS.Scheme.Crate2

@[expose] public section

/-!
# The XOF inputs that name a seed

leanSPHINCS's XOF inputs have 72 bytes and end with `SK.seed` (`Crate2.keyDerivationInput`,
`Crate2.otsInput`, `Crate2.forsInput`). The XOF table of the absorbed game holds the 72-byte inputs
(`X72`); an XOF query on `x` starts with a Keccak-256 query on `seedDummy x`, which names the seed of
the last 32 bytes of `x` (`seedDummy_seedHit`).
-/

open OracleComp OracleSpec

namespace FORS.Security.TwoOracle

variable [Params]

open Short

/-- The XOF inputs of the table: 72 bytes. -/
def X72 (x : HashInput) : Prop := x.length = 72

instance : DecidablePred X72 := fun x => inferInstanceAs (Decidable (x.length = 72))

instance : Finite {x : HashInput // X72 x} := (List.finite_length_eq UInt8 72).to_subtype

/-- The seed of the last 32 bytes of an input. -/
def tailSeed (x : HashInput) : MasterSeed := Vector.ofFn fun i : Fin 32 => x.getD (x.length - 32 + i.val) 0

theorem tailSeed_append (pre : HashInput) (seed : MasterSeed) : tailSeed (pre ++ seed.toList) = seed := by
  apply Vector.ext
  intro i hi
  simp only [tailSeed, Vector.getElem_ofFn, List.length_append, Vector.length_toList]
  rw [show pre.length + 32 - 32 + i = pre.length + i by omega, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), show pre.length + i - pre.length = i by omega]
  simp [hi]

/-- A 72-byte XOF input names the seed of its last 32 bytes. -/
def NamesSeed (seed : MasterSeed) (x : HashInput) : Prop := X72 x ∧ tailSeed x = seed

/-- The Keccak-256 query of an XOF query on `x`: the `PK.seed` derivation of the seed `x` names. -/
def seedDummy (x : HashInput) : HashInput := if X72 x then keySeedInput (tailSeed x) 0 else []

theorem keySeedInput_length (seed : MasterSeed) (domain : ℕ) : (keySeedInput seed domain).length = 65 := by
  simp [keySeedInput, seedTag, adrsBytes, bytesBE]

theorem seedDummy_short (x : HashInput) : IsShort (seedDummy x) := by
  unfold seedDummy IsShort bound
  split
  · rw [keySeedInput_length]
    omega
  · simp

theorem seedDummy_seedHit {seed : MasterSeed} {x : HashInput} (h : NamesSeed seed x) :
    SeedGuess.SeedHit (seedDummy x) seed := by
  rw [seedDummy, ite_eq_left h.1, h.2]
  exact .inr ⟨0, rfl⟩

theorem namesSeed_keygenHashInput (parameter : PublicParameter) (domain : KeygenDomain) (seed : MasterSeed) :
    NamesSeed seed (keygenHashInput parameter domain seed) := by
  refine ⟨?_, tailSeed_append _ seed⟩
  simp [X72, keygenHashInput, bytesLE, adrsBytes, bytesBE]

theorem namesSeed_keyDerivationInput (seed : MasterSeed) : NamesSeed seed (Crate2.keyDerivationInput seed) := by
  refine ⟨?_, ?_⟩
  · simp [X72, Crate2.keyDerivationInput, seedTag, adrsBytes, bytesBE]
  · unfold Crate2.keyDerivationInput
    exact tailSeed_append _ seed

end FORS.Security.TwoOracle
