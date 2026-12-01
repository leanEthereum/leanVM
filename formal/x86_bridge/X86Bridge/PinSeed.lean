module

public import X86Bridge.PinProve
public import X86Bridge.GuestTable

/-!
# P5: the seed's words

`ProverState::new`'s IV words (`ivWords`) are the Fiat-Shamir IV's of the guest's bytecode words
(`seedIv_guest`, for the deployed guest as `prove` reads it), and its statement words (`piWords`) the statement
digest's (`seedPi_of`).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Guest.Prover (digestCells)
open LeanVM.Guest (guestProgram)
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node
open X86.Model.LeanVmCore.Prover (ivWords piWords piPair leWord)
open X86Bridge.Hash (kf)
open X86Bridge.BatchAD (vE)
open X86Bridge.Wit (Honest eV)
open X86.Pilot.NodeAggModel (Guest)

/-- A little-endian word of the bytes after `8 j` of a digest's bytes is the digest's `j`-th word. -/
theorem leWord_digestBytes (d : Digest) (j : Nat) (hj : j < 4) : leWord (digestBytes d) j = (d[j]!).toBitVec := by
  have hb : ∀ i, (digestBytes d).getD (8 * j + i) 0 = ((digestBytes d).drop (8 * j)).getD i 0 := fun i => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  have e : (fun i acc => acc * 256 + ((digestBytes d).getD (8 * j + i) 0).toNat) =
      fun i acc => (((digestBytes d).drop (8 * j)).getD i 0).toNat + 256 * acc := by
    funext i acc
    rw [hb]
    omega
  have hw : ((digestBytes d).drop (8 * j)).take 8 = wordBytes d[j]! := by
    have hd : d = #v[d[0]!, d[1]!, d[2]!, d[3]!] := by
      apply Vector.ext
      intro i hi
      interval_cases i <;> simp
    have t8 : ∀ w, (wordBytes w).take 8 = wordBytes w := fun w =>
      List.take_of_length_le (by rw [KeccakHash.wordBytes_length])
    have d8 : ∀ w n, 8 ≤ n → (wordBytes w).drop n = [] := fun w n h =>
      List.drop_of_length_le (by rw [KeccakHash.wordBytes_length]; exact h)
    rw [hd]
    interval_cases j <;>
      simp [digestBytes, List.drop_append, List.take_append, KeccakHash.wordBytes_length, t8, d8 _ 8, d8 _ 16, d8 _ 24]
  unfold leWord
  rw [e, X86Bridge.Decode.foldr_range_getD, hw, X86Bridge.Digest.ofBytes_wordBytes]
  simp

/-- A register that is `digestCells`'s half has the digest's two words as its limbs. -/
theorem limbs_of_vE {x : X86.Model.V} {w0 w1 : UInt64} (h : vE x = E.ofLimbs (K.ofLane w0) (K.ofLane w1)) :
    UInt64.ofBitVec (X86.Pilot.FieldPowers.lo x) = w0 ∧ UInt64.ofBitVec (X86.Pilot.FieldPowers.hi x) = w1 := by
  have h0 := congrArg (fun e : E => K.lane (e.limb 0)) h
  have h1 := congrArg (fun e : E => K.lane (e.limb 1)) h
  exact ⟨h0, h1⟩

/-- **A statement's words are its digest's.** -/
theorem piWords_digest {pi : List X86.Model.V} {d : Digest} (h : eV pi = digestCells d) (j : Nat) (hj : j < 4) :
    d[j]! = UInt64.ofBitVec ((piWords pi).getD j 0) := by
  match pi, h with
  | [], h => simp [eV, digestCells] at h
  | [_], h => simp [eV, digestCells] at h
  | _ :: _ :: _ :: _, h => simp [eV, digestCells] at h
  | [a, b], h =>
    simp only [eV, digestCells, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    obtain ⟨ha, hb⟩ := h
    have ha' : vE a = E.ofLimbs (K.ofLane d[0]) (K.ofLane d[1]) := ha
    have hb' : vE b = E.ofLimbs (K.ofLane d[2]) (K.ofLane d[3]) := hb
    obtain ⟨a0, a1⟩ := limbs_of_vE ha'
    obtain ⟨b0, b1⟩ := limbs_of_vE hb'
    interval_cases j <;> simp [piWords, piPair, ← a0, ← a1, ← b0, ← b1]

/-- **P5: the statement words** of `ProverState::new` are the statement digest's (`ProvePhases.seedPi`). -/
theorem seedPi_of {D : X86.Model.LeanVmCore.Prover.Deps} {G : Guest} (E : Env D G) (j : Nat) (hj : j < 4) :
    E.pd[j]! = UInt64.ofBitVec ((piWords E.pi).getD j 0) := by
  rw [← piWords_digest E.honest.2 j hj]
  unfold Env.pd publicInputDigest PublicInput.ofDigest
  interval_cases j <;> rfl

/-- **P5: the IV words** of `ProverState::new` are the Fiat-Shamir IV's of the bytecode words, where the guest's IV
bytes are the deployed seed's. -/
theorem seedIv_of {G : Guest} (hiv : G.iv = digestBytes (deployedSeed guestProgram)) (j : Nat) (hj : j < 4) :
    (Id.run (LeanVM.Protocol.Verifier.fiatShamirIvWith kf (bytecodeWords guestProgram)))[j]! =
      UInt64.ofBitVec ((ivWords G.iv).getD j 0) := by
  have e : (ivWords G.iv).getD j 0 = (deployedSeed guestProgram)[j]!.toBitVec := by
    rw [hiv]
    unfold ivWords
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
    exact leWord_digestBytes _ j hj
  rw [e]
  rfl

/-- **P5: `ProvePhases.seedIv`** at the deployed guest as `prove` reads it (`GuestTable.progOf_guest`). -/
theorem seedIv_guest {D : X86.Model.LeanVmCore.Prover.Deps}
    (_ : Env D (X86.Pilot.FvPModel.guestOfC (X86Bridge.GuestProgram.cvOf X86Bridge.Decode.guestW))) (j : Nat)
    (hj : j < 4) :
    (Id.run (LeanVM.Protocol.Verifier.fiatShamirIvWith kf (bytecodeWords guestProgram)))[j]! =
      UInt64.ofBitVec ((ivWords (X86.Pilot.FvPModel.guestOfC (X86Bridge.GuestProgram.cvOf
        X86Bridge.Decode.guestW)).iv).getD j 0) :=
  seedIv_of (by
    show (X86.Pilot.FvPModel.progOf (X86Bridge.GuestProgram.cvOf X86Bridge.Decode.guestW)).iv = _
    rw [X86Bridge.GuestTable.progOf_guest]) j hj

end X86Bridge.Pin

end
