module

public import X86Bridge.WireProof
public import X86Bridge.WireClaims
public import X86Bridge.BatchADField
public import X86.Pilot.FvPModel

/-!
# `leanvm_fv_prove`'s output: the x86 model's bytes are `formal/`'s

`FvPModel.fvModel` (`formal/x86`) ends with `encodeOutput` of `claimsBytes o` (`AggregateClaims::to_bytes`) and
`proofBytesO o` (`AggregateProof::to_bytes`) of the node's result `o`. Where `o` holds `formal/`'s claims and proof
(`OutRel`: the claims' bytes, the DA root's, the point's and the stream's elements, the phases' openings, each
phase's paths with 32-byte siblings reaching the first path's height), these are `AggregateClaims.toBytes` and
`AggregateProof.toBytes` (`claimsBytes_eq`, `proofBytesO_eq`), and the output is `formal/`'s `encodeOutput`, its
errors mapped by `errOf` (`encodeOutput_eq`), which keeps the codes (`code_errOf`).
-/

@[expose] public section

namespace X86Bridge.EndOut

open LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.FvEntry LeanVM.Node
open X86 X86.Pilot.FvPModel X86.Pilot.NodeAggModel
open X86Bridge.Hash (eOf)
open X86Bridge.Wire (openingOf flatMap_congr le8_u64 toBytes_eOf)
open X86Bridge.BatchAD (vE)

/-! ## The errors -/

/-- The x86 model's error as `formal/`'s. -/
def errOf : Err → FvError
  | .guest => .guest
  | .decode => .decode
  | .prove => .prove
  | .outputTooSmall => .outputTooSmall

/-- **`errOf` keeps the codes.** -/
theorem code_errOf : ∀ e : Err, (errOf e).code = e.code
  | .guest | .decode | .prove | .outputTooSmall => rfl

theorem errOf_eq_prove : ∀ {e : Err}, errOf e = .prove → e = .prove
  | .prove, _ => rfl

/-! ## Bytes -/

theorem u64Bytes_mod (n : Nat) : u64Bytes (n % 2 ^ 64) = u64Bytes n := by
  unfold u64Bytes
  refine List.map_congr_left fun k hk => ?_
  have hk8 : k < 8 := List.mem_range.mp hk
  apply UInt8.toNat.inj
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat']
  have h64 : 2 ^ 64 = 256 ^ k * 256 ^ (8 - k) := by
    rw [show (2 : Nat) ^ 64 = 256 ^ 8 from rfl, ← Nat.pow_add]
    congr 1
    omega
  rw [h64, Nat.mod_mul_right_div_self]
  have hd : 2 ^ 8 ∣ 256 ^ (8 - k) := by
    obtain ⟨j, hj⟩ : ∃ j, 8 - k = j + 1 := ⟨8 - k - 1, by omega⟩
    rw [hj, pow_succ]
    exact Dvd.intro_left _ rfl
  exact Nat.mod_mod_of_dvd _ hd

/-- A count's `u64` bytes. -/
theorem le8n_eq (n : Nat) : le8n n = u64Bytes n := by
  rw [le8n, le8_u64, BitVec.toNat_ofNat, u64Bytes_mod]

/-- An element's sixteen bytes. -/
theorem le16_eq (v : X86.Model.V) : le16 v = E.toBytes (vE v) := by
  rw [le16, vE, toBytes_eOf]

theorem flatten_map {α β : Type} (f : α → List β) : ∀ l : List α, (l.map f).flatten = l.flatMap f
  | [] => rfl
  | a :: l => by rw [List.map_cons, List.flatten_cons, List.flatMap_cons, flatten_map f l]

/-! ## The result -/

/-- **The node's result holds `formal/`'s claims `c` and proof `p`**: the claims' 64 bytes, the DA root's 32, the
point's and the stream's elements, the phases' openings; each phase's paths with 32-byte siblings reaching the first
path's height (`write_phase` reads them so). -/
structure OutRel (o : Out) (c : AggregateClaims) (p : AggregateProof) : Prop where
  xmss : o.xmss = c.leanXmss.map xmssKey
  sphincs : o.sphincs = c.leanSphincs.map sphincsKey
  da : o.da = c.daCommitment.map digestBytes
  point : o.point.map vE = p.bytecodePoint
  stream : o.proof.stream.map (fun e => eOf e.1 e.2) = p.proof.stream
  openings : o.proof.phases.map (·.map openingOf) = p.proof.openings
  height : ∀ ph ∈ o.proof.phases, ∀ q ∈ ph, (ph.head?.map fun r => r.sibs.length).getD 0 ≤ q.sibs.length
  sibs : ∀ ph ∈ o.proof.phases, ∀ q ∈ ph, ∀ s ∈ q.sibs, s.length = 32

variable {o : Out} {c : AggregateClaims} {p : AggregateProof}

/-- **`AggregateClaims::to_bytes` of the result is `formal/`'s `AggregateClaims.toBytes`.** -/
theorem claimsBytes_eq (h : OutRel o c p) : claimsBytes o = c.toBytes := by
  unfold claimsBytes AggregateClaims.toBytes
  rw [h.xmss, h.sphincs, h.da, le8n_eq, le8n_eq, List.length_map, List.length_map, flatten_map, flatten_map]
  cases c.daCommitment <;> rfl

/-- **`AggregateProof::to_bytes` of the result is `formal/`'s `AggregateProof.toBytes`.** -/
theorem proofBytesO_eq (h : OutRel o c p) : proofBytesO o = p.toBytes := by
  have hp : p.proof = ⟨o.proof.stream.map fun e => eOf e.1 e.2, o.proof.phases.map fun ph => ph.map openingOf⟩ := by
    rw [h.stream, h.openings]
  unfold proofBytesO AggregateProof.toBytes
  rw [Wire.proofBytes_eq _ _ h.height h.sibs, ← hp, ← h.point, le8n_eq, List.length_map, List.flatMap_map]
  congr 2
  exact flatMap_congr fun v _ => le16_eq v

/-- **The output is `formal/`'s `encodeOutput`**, its errors mapped. -/
theorem encodeOutput_eq (h : OutRel o c p) (cap : Nat) :
    (X86.Pilot.FvPModel.encodeOutput (claimsBytes o) (proofBytesO o) cap).mapError errOf =
      LeanVM.FvEntry.encodeOutput c p cap := by
  rw [claimsBytes_eq h, proofBytesO_eq h]
  unfold X86.Pilot.FvPModel.encodeOutput LeanVM.FvEntry.encodeOutput
  by_cases h1 : cap < 4 + c.toBytes.length + p.toBytes.length
  · simp only [h1, ite_true]
    rfl
  · by_cases h2 : 2 ^ 32 ≤ c.toBytes.length
    · simp only [h1, h2, ite_true, ite_false]
      rfl
    · simp only [h1, h2, ite_false]
      rfl

end X86Bridge.EndOut

end
