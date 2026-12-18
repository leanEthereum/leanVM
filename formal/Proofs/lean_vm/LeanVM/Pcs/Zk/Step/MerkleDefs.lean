module

public import LeanVM.Pcs.Zk.Hybrids

/-!
# The Merkle-lazy step: its bad events and its parts

`rom_close_lazy_of`: the Merkle-lazy step `RomCloseLazy` from three parts, each a statement here.

* `MerkleUntilBad`: hybrid `H1` (`romWorld`) and the Merkle-lazy world on the honest table are one
  run until `H` is asked at the bytes of a planted leaf that is not opened (`M1`) or two planted
  leaves have the same bytes (`M2`), events of the log of `lazyWorldLogged`.
* `M1Le`, `M2Le`: the two events are rare.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-- **What the logged random oracles record**: a query of `H`, with its input, the leaves of a
planted tree, and a point where `H` is programmed, the bytes of an opened leaf. -/
inductive LazyEvent where
  | hashed (input : Bytes)
  | planted (leaves : List Bytes)
  | opened (data : Bytes)

/-- The leaves an event plants. -/
def LazyEvent.leaves : LazyEvent → List Bytes
  | .planted leaves => leaves
  | _ => []

/-- The query of `H` in a query of the two random oracles, if it is one. -/
def hashedEvent : HFSpec.Domain → List LazyEvent
  | .inr (.inl input) => [.hashed input]
  | _ => []

/-- **The two random oracles, logged**: `plainBase` with each query of `H`, each planted tree and
each programmed point appended to a log, oldest first. -/
noncomputable def loggedBase : RomBase (StateT (RomCache × List LazyEvent) ProbComp) where
  oracle t := StateT.mk fun s ↦
    (fun r ↦ (r.1, (r.2, s.2 ++ hashedEvent t))) <$> (HFS.romImpl t).run s.1
  program data digest := modify fun s ↦
    (s.1.cacheQuery (.inl (hKey data)) digest, s.2 ++ [.opened data])
  note leaves := modify fun s ↦ (s.1, s.2 ++ [.planted leaves])

/-- **The Merkle-lazy world on the honest table with its log**: the bit, and the events in
order. -/
noncomputable def lazyWorldLogged (distinguisher : ZeroKnowledgeDistinguisher) :
    ProbComp (Bool × List LazyEvent) :=
  (fun r ↦ (r.1, r.2.2)) <$>
    ((simulateQ (lazyImpl loggedBase) (lazyGame false realPick distinguisher)).run'
      (Common.SimState.init Common.KState320.zero)).run (∅, [])

/-- **Bad event `M1`**: `H` is queried at the input of the hash for the bytes of a leaf of a
planted tree (`hKey`), planted before or after the query, and not after that leaf was opened. -/
def M1 (log : List LazyEvent) : Prop :=
  ∃ data before after, log = before ++ LazyEvent.hashed (hKey data) :: after ∧
    LazyEvent.opened data ∉ before ∧ ∃ event ∈ log, data ∈ event.leaves

/-- **Bad event `M2`**: two leaves among those of all the planted trees have the same bytes. -/
def M2 (log : List LazyEvent) : Prop := ¬ (log.flatMap LazyEvent.leaves).Nodup

/-- The error of `M1`: each call of `H` meets a planted leaf that is not opened with probability
at most `2^-1088` for each leaf, for good challenges, and the challenges are good but rarely. -/
def m1Error (Q : Nat) : Rat := ((Q : Rat) + 2 ^ 82) / 2 ^ 190

/-- The error of `M2`: two rows of a table with uniform masks, or of two such tables, agree on
their first `17` words with probability `2^-1088`. -/
def m2Error : Rat := 1 / 2 ^ 200

/-- **`H1` and the Merkle-lazy world on the honest table are one run until `M1` or `M2`.** -/
def MerkleUntilBad : Prop :=
  ∀ distinguisher : ZeroKnowledgeDistinguisher,
    Pr{let b ← romWorld distinguisher}[b = true] ≤
        Pr{let b ← lazyWorld false realPick distinguisher}[b = true] +
          Pr{let z ← lazyWorldLogged distinguisher}[M1 z.2 ∨ M2 z.2] ∧
      Pr{let b ← lazyWorld false realPick distinguisher}[b = true] ≤
        Pr{let b ← romWorld distinguisher}[b = true] +
          Pr{let z ← lazyWorldLogged distinguisher}[M1 z.2 ∨ M2 z.2]

/-- **`M1` is rare.** -/
def M1Le : Prop :=
  ∀ (distinguisher : ZeroKnowledgeDistinguisher) (Q : Nat), distinguisher.CallsAtMost Q →
    Pr{let z ← lazyWorldLogged distinguisher}[M1 z.2] ≤ ENNReal.ofReal (m1Error Q)

/-- **`M2` is rare.** -/
def M2Le : Prop :=
  ∀ distinguisher : ZeroKnowledgeDistinguisher,
    Pr{let z ← lazyWorldLogged distinguisher}[M2 z.2] ≤ ENNReal.ofReal m2Error

/-- The errors of `M1` and `M2` are within the error of the Merkle-lazy step. -/
theorem m1Error_add_m2Error_le (Q : Nat) : m1Error Q + m2Error ≤ lazyError Q := by
  have hQ : (0 : Rat) ≤ Q := Nat.cast_nonneg Q
  have h1 : m2Error ≤ m1Error Q := by
    unfold m1Error m2Error
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have e200 : (2 : Rat) ^ 200 = 2 ^ 190 * 2 ^ 10 := by rw [← pow_add]
    have h82 : (1 : Rat) ≤ 2 ^ 82 := one_le_pow₀ (by norm_num)
    have h8 : (1 : Rat) ≤ 2 ^ 10 := one_le_pow₀ (by norm_num)
    rw [e200]
    calc (2 : Rat) ^ 190 ≤ 2 ^ 190 * 2 ^ 10 := le_mul_of_one_le_right (by positivity) h8
      _ ≤ ((Q : Rat) + 2 ^ 82) * (2 ^ 190 * 2 ^ 10) :=
          le_mul_of_one_le_left (by positivity) (by linarith)
  calc m1Error Q + m2Error ≤ m1Error Q + m1Error Q := by linarith
    _ = lazyError Q := by
        unfold m1Error lazyError
        rw [show (2 : Rat) ^ 190 = 2 ^ 189 * 2 from pow_succ 2 189]
        field_simp
        ring

/-- **The Merkle-lazy step from its parts.** -/
theorem rom_close_lazy_of (huntil : MerkleUntilBad) (hm1 : M1Le) (hm2 : M2Le) :
    RomCloseLazy := by
  intro distinguisher Q hD
  have hbad : Pr{let z ← lazyWorldLogged distinguisher}[M1 z.2 ∨ M2 z.2] ≤
      ENNReal.ofReal (lazyError Q) := by
    refine (prEvent_or_le _ _ _).trans ?_
    refine (add_le_add (hm1 distinguisher Q hD) (hm2 distinguisher)).trans ?_
    rw [← ENNReal.ofReal_add (by unfold m1Error; positivity) (by unfold m2Error; positivity)]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast m1Error_add_m2Error_le Q)
  obtain ⟨h1, h2⟩ := huntil distinguisher
  exact ⟨h1.trans (by gcongr), h2.trans (by gcongr)⟩

end LeanPcs.Zk

end
