module

public import X86Bridge.DigestSdH
public import X86Bridge.HashDa

/-!
# The node's DA digest model pinned: `daDigestM`, `formal/`'s `daDigest` of the commitment's bytes

`NodeAggModel.Fns.daDigest` is `da::digest` (`crates/verifier/src/da.rs`) as a function of the commitment option's
bytes. `daDigestM` is `formal/`'s `FvEntry.daDigest` (zeros without a root, else `daClaimDigest` of the root and its
membership challenge) of the root those bytes decode to (`digestOfBytes`, as `AggregateClaims::from_bytes` decodes
it), as bytes. `daDigestM_ok`: whatever words `da::digest`'s contract leaves (`DaOk`), they are `daDigestM`'s bytes,
through `HashDa` (`membership_eq`, `digestOf_eq`). So a node model with `F.daDigest = daDigestM` meets `sdR_of`'s
`hDa` (`hDa_of`).
-/

@[expose] public section

namespace X86Bridge.Digest

open X86 LeanVM.FvEntry LeanVM.Protocol.KeccakHash
open X86.Pilot.ByteVecKit (le8)

/-- **`da::digest` of a commitment option's bytes**: `formal/`'s `daDigest` of the decoded root, as bytes. -/
def daDigestM (r : Option X86.Pilot.NodeAggModel.Root) : Option (List UInt8) :=
  some (digestBytes (LeanVM.FvEntry.daDigest (r.map LeanVM.Protocol.Verifier.digestOfBytes)))

theorem lanesB_state (S : X86.Model.Keccak.KeccakState) : lanesB S = digestBytes (X86Bridge.Hash.digestOfState S) := by
  have e : digestBytes (X86Bridge.Hash.digestOfState S) = [X86.Model.Keccak.lane S 0, X86.Model.Keccak.lane S 1,
      X86.Model.Keccak.lane S 2, X86.Model.Keccak.lane S 3].flatMap wordBytes := rfl
  rw [e]
  simp only [lanesB, le8_word, List.range_succ, List.range_zero, List.nil_append, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

section
variable {d : DataMem} {r : BitVec 64}

/-- The root's words are its bytes' (`digestOfBytes`). -/
theorem root_word (hM : Mapped d (r + 1#64) 32) {j : ℕ} (hj : j < 4) :
    (LeanVM.Protocol.Verifier.digestOfBytes (X86.Pilot.ADCallees.bytesAt d (r + 1#64) 32))[j]! =
      UInt64.ofBitVec (X86.Pilot.Sd.rootW d r j) := by
  have ha : r + BitVec.ofNat 64 (1 + 8 * j) = r + 1#64 + BitVec.ofNat 64 (8 * j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hm : Mapped d (r + BitVec.ofNat 64 (1 + 8 * j)) 8 := by
    rw [ha]
    exact X86Bridge.Wit.mapped_off hM (by omega)
  rw [getElem!_pos _ j hj, LeanVM.Protocol.Verifier.digestOfBytes, Vector.getElem_ofFn,
    X86Bridge.Decode.laneOfBytes_eq]
  unfold X86.Pilot.Sd.rootW
  rw [X86.word_eq hm]
  have hl : ((X86.Pilot.ADCallees.bytesAt d (r + 1#64) 32).drop (8 * j)).take 8 =
      (List.range 8).map fun t => (d.get? (r + BitVec.ofNat 64 (1 + 8 * j) + BitVec.ofNat 64 t)).getD 0 := by
    apply List.ext_getElem (by simp [X86.Pilot.ADCallees.bytesAt]; omega)
    intro t h1 h2
    simp only [List.length_map, List.length_range] at h2
    simp only [X86.Pilot.ADCallees.bytesAt, List.getElem_take, List.getElem_drop, List.getElem_map,
      List.getElem_range]
    rw [ha, BitVec.add_assoc (r + 1#64), ← BitVec.ofNat_add]
  rw [hl]
  rfl

/-- **`da::digest`'s words are `daDigestM`'s bytes.** -/
theorem daDigestM_ok (hM : (d.get? r).getD 0 = 1 → Mapped d (r + 1#64) 32) {dw : ℕ → BitVec 64}
    (hda : X86.Pilot.Sd.DaOk d r dw) :
    daDigestM (X86.Pilot.NodeAggCallees.daAt d r) = some ((List.range 4).flatMap fun j => le8 (dw j)) := by
  unfold X86.Pilot.NodeAggCallees.daAt daDigestM
  by_cases hr : (d.get? r).getD 0 = 1
  · rw [ite_eq_left hr]
    obtain ⟨n, hn, hok, hfail, hw⟩ := hda.2 hr
    have hM' := hM hr
    have hmem := X86Bridge.Hash.membership_eq (X86.Pilot.Sd.rootW d r)
      (LeanVM.Protocol.Verifier.digestOfBytes (X86.Pilot.ADCallees.bytesAt d (r + 1#64) 32))
      (fun j hj => root_word hM' hj) n hn hok hfail
    have hb := X86Bridge.Wire.digestBytes_digestOfBytes (X86.Pilot.ADCallees.bytesAt d (r + 1#64) 32)
      (by simp [X86.Pilot.ADCallees.bytesAt])
    refine congrArg some ?_
    have e1 : LeanVM.FvEntry.daDigest (some (LeanVM.Protocol.Verifier.digestOfBytes
        (X86.Pilot.ADCallees.bytesAt d (r + 1#64) 32))) =
        X86Bridge.Hash.daDigestOf (LeanVM.Protocol.Verifier.digestOfBytes
          (X86.Pilot.ADCallees.bytesAt d (r + 1#64) 32))
          (LeanVM.Protocol.Compile.challengeOf (X86.Pilot.DaDigestModel.dN (X86.Pilot.Sd.spg d r) n).state) := by
      show LeanVM.Node.daClaimDigest ⟨_, (Id.run (LeanDa.membershipChallengeWith (m := Id) LeanVM.Semantics.keccakF1600
        _)).getD 0⟩ = _
      rw [hmem]
      rfl
    rw [Option.map_some, e1, X86Bridge.Hash.digestOf_eq, hb, ← lanesB_state]
    unfold lanesB
    refine X86Bridge.Wire.flatMap_congr fun j hj => ?_
    rw [hw j (List.mem_range.mp hj)]
    rfl
  · rw [ite_eq_right hr]
    have h0 : ∀ j ∈ List.range 4, le8 (dw j) = le8 0 := fun j hj => by rw [hda.1 hr j (List.mem_range.mp hj)]
    rw [X86Bridge.Wire.flatMap_congr h0]
    rfl

end

/-- **A node model whose DA digest is `daDigestM` meets `sdR_of`'s `hDa`.** -/
theorem hDa_of {F : X86.Pilot.NodeAggModel.Fns} (hF : F.daDigest = daDigestM) {d : DataMem} {r : BitVec 64}
    (hM : (d.get? r).getD 0 = 1 → Mapped d (r + 1#64) 32) :
    ∀ dw, X86.Pilot.Sd.DaOk d r dw → F.daDigest (X86.Pilot.NodeAggCallees.daAt d r) =
      some ((List.range 4).flatMap fun j => le8 (dw j)) :=
  fun _ hda => hF ▸ daDigestM_ok hM hda

/-- **The node model's DA digest pinned**: `da::digest` of the commitment's bytes is `formal/`'s `daDigest` of the
root they decode to. A choice of the model, as `CountOk` is. -/
def DaPin (F : X86.Pilot.NodeAggModel.Fns) : Prop := F.daDigest = daDigestM

/-- **`statement_digest`'s relation under `DaPin`**: `sdR_of` with its `hDa` discharged by `Sd.Pre`'s commitment. -/
theorem sdR_pin {hX : XHost} {hA : X86.AllocModel} {F : X86.Pilot.NodeAggModel.Fns} {m m' : MachineData}
    (hp : DaPin F) (hpre : X86.Pilot.Sd.Pre m) (hq : X86.Pilot.Sd.Post m m') (hF : F.digest = sdV F.daDigest) :
    X86.Pilot.NodeAggCallees.SdH.R F m m' :=
  sdR_of hpre hq hF (hDa_of hp fun _ =>
    X86Bridge.Wit.mapped_off (N := 33) (o := 1) (n := 32) hpre.rMap (by omega))

end X86Bridge.Digest

end
