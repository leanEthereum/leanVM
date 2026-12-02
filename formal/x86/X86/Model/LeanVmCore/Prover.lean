module

public import X86.Pilot.Prove2Model
public import X86.Pilot.NodeAggModel

/-!
# `<StableProver as isa::Prover>::prove`: the model

`prove D G hints pi rate` is `NodeAggModel.Fns.prove`: `Prove2Model.proveM` (the Rust as a program of transcript
moves over its phase callees `D.C`) on the guest's values, run from `ProverState::new` (`seed`) by `runM`, the proof
the transcript's (`into_proof`) where the run ends in `Ok`, `none` otherwise (an error, a panic, a grind that finds no
nonce below `u64::MAX`).

`runM` is `StackOpenModel.Runs` as a function: a grind takes the least passing nonce if it is below `u64::MAX`
(`nonce`), as `Deferred.nonce` does, a `grindS` the least with a usable challenge (`GrindSample.nonceS`);
`runM_runs`: a value of `runM` is a run. The phase callees and how `execute_scalars` and `build` read the guest and the
hints (`Deps.inV`) are parameters, each fixed by its callee's contract.
-/

namespace X86.Model.LeanVmCore.Prover

open X86.Model X86.Pilot.ProverTr X86.Pilot.StackOpenModel
open X86.Pilot.NodeAggModel (Guest ProofV)
open X86.Pilot.ADCallees (Strm)

@[expose] public section

/-! ## A run as a function -/

open Classical in
/-- **A grind's nonce**: the least passing one from zero, if it is below `u64::MAX`. -/
noncomputable def nonce (t : T) (bits : Nat) : Option Nat :=
  if h : ∃ n, X86.Pilot.GrindN.IsNonce t bits 0 n ∧ n + 1 < 2 ^ 64 then some (Classical.choose h) else none

theorem nonce_isNonce {t : T} {bits n : Nat} (h : nonce t bits = some n) :
    X86.Pilot.GrindN.IsNonce t bits 0 n ∧ n + 1 < 2 ^ 64 := by
  unfold nonce at h
  split at h
  · rename_i hx
    cases h
    exact Classical.choose_spec hx
  · cases h

theorem nonce_none {t : T} {bits : Nat} (h : nonce t bits = none) :
    ¬∃ n, X86.Pilot.GrindN.IsNonce t bits 0 n ∧ n + 1 < 2 ^ 64 := by
  unfold nonce at h
  split at h
  · cases h
  · assumption

/-- **The run of a program of moves** from `s`: its result and last state, `none` where `Runs` has no step (a send
or grind with a challenge held, a grind of 64 bits or more) or a grind finds no nonce below `u64::MAX`. -/
noncomputable def runM {α : Type} : Mv α → PS → Option (α × PS)
  | .ret a, s => some (a, s)
  | .send x k, s => if s.ground = none then runM k (s.send x) else none
  | .sample k, s => match s.ground with
    | some (c0, c1) => runM (k (pair c1 c0)) { s with ground := none }
    | none => runM (k (sampleT s.t).2) { s with t := (sampleT s.t).1 }
  | .grind bits k, s =>
    if bits = 0 then runM k s
    else if bits < 64 ∧ s.ground = none then
      match nonce s.t bits with
      | some n => runM k (s.grind n)
      | none => none
    else none
  | .grindS bits k, s =>
    if 0 < bits ∧ bits < 64 ∧ s.ground = none then
      match X86.Model.KeccakGkr.GrindSample.nonceS s.t bits with
      | some n => runM k (s.grind n)
      | none => none
    else none
  | .hint ps k, s => runM k { s with merkle := s.merkle ++ [ps] }

/-- **A value of `runM` is a run.** -/
theorem runM_runs {α : Type} : ∀ (P : Mv α) {s s' : PS} {a : α}, runM P s = some (a, s') → Runs P s a s'
  | .ret _, _, _, _, h => by
    simp only [runM, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .ret
  | .send x k, s, _, _, h => by
    simp only [runM] at h
    split at h
    · exact .send (by assumption) (runM_runs k h)
    · cases h
  | .sample k, s, _, _, h => by
    simp only [runM] at h
    split at h
    · rename_i c0 c1 hg
      exact .sampleHeld hg (runM_runs _ h)
    · rename_i hg
      exact .sampleNew hg (runM_runs _ h)
  | .grind bits k, s, _, _, h => by
    simp only [runM] at h
    split at h
    · subst bits
      exact .grind0 (runM_runs k h)
    · rename_i h0
      split at h
      · rename_i hb
        split at h
        · rename_i n hn
          exact .grindN (by omega) hb.1 hb.2 (nonce_isNonce hn).1 (runM_runs k h)
        · cases h
      · cases h
  | .grindS bits k, s, _, _, h => by
    simp only [runM] at h
    split at h
    · rename_i hb
      split at h
      · rename_i n hn
        exact .grindS hb.1 hb.2.1 hb.2.2 (X86.Model.KeccakGkr.GrindSample.nonceS_spec hn).1 (runM_runs k h)
      · cases h
    · cases h
  | .hint ps k, s, _, _, h => by
    simp only [runM] at h
    exact .hint (runM_runs k h)

/-- **A bind's run** is the first program's, then the continuation's. -/
theorem runM_bind {α β : Type} : ∀ (P : Mv α) (f : α → Mv β) (s : PS),
    runM (P.bind f) s = (runM P s).bind fun r => runM (f r.1) r.2
  | .ret _, _, _ => rfl
  | .send x k, f, s => by
    simp only [Mv.bind, runM]
    split
    · exact runM_bind k f _
    · rfl
  | .sample k, f, s => by
    simp only [Mv.bind, runM]
    split
    · exact runM_bind _ f _
    · exact runM_bind _ f _
  | .grind bits k, f, s => by
    simp only [Mv.bind, runM]
    split
    · exact runM_bind k f _
    · split
      · split
        · exact runM_bind k f _
        · rfl
      · rfl
  | .grindS bits k, f, s => by
    simp only [Mv.bind, runM]
    split
    · split
      · exact runM_bind k f _
      · rfl
    · rfl
  | .hint ps k, f, s => by
    simp only [Mv.bind, runM]
    exact runM_bind k f _

/-! ## The model -/

/-- **`prove`'s callees**: the phase callees, and the program and witness as `execute_scalars` and `build` read them
from the guest and the hints. -/
structure Deps where
  C : X86.Pilot.Prove2Model.Callees
  inV : Guest → List Strm → C.In

/-- A little-endian word of eight bytes from `b`'s byte `8 j`. -/
def leWord (b : List UInt8) (j : Nat) : BitVec 64 :=
  BitVec.ofNat 64 ((List.range 8).foldr (fun i acc => acc * 256 + (b.getD (8 * j + i) 0).toNat) 0)

/-- The Fiat-Shamir IV's four words. -/
def ivWords (iv : List UInt8) : List (BitVec 64) := (List.range 4).map (leWord iv)

/-- The statement's two elements, each high limb then low limb. -/
def piPair (pi : List V) : V × V := (pi.getD 0 0, pi.getD 1 0)

/-- The statement's four words (`public_input_bytes`): each element's low limb, then its high limb. -/
def piWords (pi : List V) : List (BitVec 64) :=
  [X86.Pilot.FieldPowers.lo (piPair pi).1, X86.Pilot.FieldPowers.hi (piPair pi).1,
    X86.Pilot.FieldPowers.lo (piPair pi).2, X86.Pilot.FieldPowers.hi (piPair pi).2]

/-- A digest's 32 bytes from its four little-endian words. -/
def hashBytes (h : Hash) : List UInt8 := (List.range 4).flatMap fun j => leBytesOf 8 (h.getD j 0)

/-- A Merkle path as the proof holds it: the siblings as bytes. -/
def pathB (p : Path) : X86.Pilot.ToBytes.Path := ⟨p.index, p.leaf, p.siblings.map hashBytes⟩

/-- **`into_proof`**: the stream's elements (low limb, high limb), the Merkle hints phase by phase. -/
def proofOf (s : PS) : ProofV := ⟨s.stream.map fun x => (x.getD 0 0, x.getD 1 0), s.merkle.map (·.map pathB)⟩

/-- **`P::prove(guest, hints, public_input, log_inv_rate)`**: `proveM` on the guest (its bytecode's length the
instructions'), run from `ProverState::new` on its IV and the statement; the proof where it returns `Ok`. -/
noncomputable def prove (D : Deps) (G : Guest) (hints : List Strm) (pi : List V) (rate : Nat) : Option ProofV :=
  match runM (X86.Pilot.Prove2Model.proveM D.C (D.inV G hints) (piPair pi) G.ops.length rate)
      (X86.Pilot.Prove2Model.seed (ivWords G.iv) (piWords pi)) with
  | some (.ok _, s) => some (proofOf s)
  | _ => none

end

end X86.Model.LeanVmCore.Prover
