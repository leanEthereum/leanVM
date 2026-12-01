module

public import X86.Pilot.FvPSteps
public import X86.Pilot.FvPPop

/-!
# `leanvm_fv_prove`: the node's input

At the node's call, what `__aggregate_with`'s precondition asks of the model: its input (`NodeAggDefs.inOf`) is the
model's (`nodeIn`) when the rate, the program and the three vectors are in memory and the inputs past the claims
are (`inOf_eq`); the stacked bytecode's length is `2 ^ vars` (`pow2`), `vars` the number `decode` checks each child's
point against (`varsOf_eq`, `pow_varsOf`); the node succeeds (`ok_of`, from `Pre.ok`).
`NodeXAt`: what the node's call needs past 1480's facts. `decode_some` and `decode_none`: `decodeW`
from the reads' rest.
-/

namespace X86.Pilot.FvPNode

open X86 X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.NodeAggModel
open X86.Pilot.NodeAggCallees X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPMem X86.Pilot.FvPCuts

@[expose] public section

/-! ## `decode` -/

theorem decode_some {v : Nat} {inp : List UInt8} {r : InputW} {rest : List UInt8}
    (h : (inputW v).run inp = some (r, rest)) (h0 : rest = []) : decodeW v inp = some r := by
  subst h0; unfold decodeW; rw [h]

theorem decode_none {v : Nat} {inp : List UInt8} {r : InputW} {rest : List UInt8}
    (h : (inputW v).run inp = some (r, rest)) (h0 : rest ≠ []) : decodeW v inp = none := by
  unfold decodeW; rw [h]
  cases rest with
  | nil => exact absurd rfl h0
  | cons _ _ => rfl

/-! ## The stacked bytecode's length -/

/-- A compiled program's instruction count is a power of two. -/
theorem ops_pow {g : List UInt8} {c : CompiledV} (h : compiledOf g = some c) :
    c.ops.length = 2 ^ c.ops.length.log2 := by
  unfold compiledOf at h
  split at h
  · split at h
    · rename_i hc
      cases h
      exact FvPPop.pow_of_and hc.1 hc.2.1
    · cases h
  · cases h

/-- **The table's length is `2 ^ vars`.** -/
theorem pow2 {g : List UInt8} {c : CompiledV} (h : compiledOf g = some c) (i : InputW) :
    (progOf c).nTable = 2 ^ vars (nodeIn (progOf c) i) := by
  show 16 * c.ops.length = 2 ^ Nat.log2 (16 * c.ops.length)
  rw [ops_pow h, show 16 * 2 ^ c.ops.length.log2 = 2 ^ (c.ops.length.log2 + 4) by rw [Nat.pow_add]; omega,
    Nat.log2_two_pow]

/-- **The number of variables `decode` checks the points against is the node's** (`vars`). -/
theorem varsOf_eq (c : CompiledV) (i : InputW) : varsOf c = vars (nodeIn (progOf c) i) := rfl

/-- The table's length is `2 ^ varsOf c`. -/
theorem pow_varsOf {g : List UInt8} {c : CompiledV} (h : compiledOf g = some c) : (progOf c).nTable = 2 ^ varsOf c :=
  pow2 h ⟨0, [], [], []⟩

/-! ## The node succeeds -/

/-- **The node succeeds** where the model's answer is not `Error::Prove`. -/
theorem ok_of {M : Ms} {g inp : List UInt8} {cap : Nat} {c : CompiledV} {i : InputW} (hc : compiledOf g = some c)
    (hi : decodeW (varsOf c) inp = some i) (h : fvModel M g inp cap ≠ .error .prove) :
    (run M.F (guestOfC c) (nodeIn (progOf c) i)).isSome := by
  unfold fvModel at h
  rw [hc] at h
  dsimp only at h
  rw [hi] at h
  dsimp only at h
  cases hr : run M.F (guestOfC c) (nodeIn (progOf c) i) with
  | none => rw [hr] at h; exact absurd rfl h
  | some _ => rfl

/-! ## The input -/

theorem add120 (p : BitVec 64) : p + 104#64 + BitVec.ofNat 64 16 = p + 120#64 := by
  rw [BitVec.add_assoc]; rfl

section
variable [AllocModel]

/-- **What the node reads of a decoded child**: `ChildAt` but the proof. -/
def ChildN (d : DataMem) (a : BitVec 64) (c : ClaimsW × ProofW) : Prop :=
  VecAt d a 64 ∧ claimsV d a = c.1.xmss.map claimOf ∧ VecAt d (a + 24#64) 64 ∧
    claimsV d (a + 24#64) = c.1.sphincs.map claimOf ∧ daAt d (a + 48#64) = c.1.da ∧
    (d.get? (a + 48#64)).getD 0 ≤ 1 ∧ VecAt d (a + 88#64) 16 ∧ vecV d (a + 88#64) = c.2.point.map toV

theorem childN_of {d : DataMem} {a : BitVec 64} {c : ClaimsW × ProofW} (h : ChildAt d a c) : ChildN d a c :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

/-- The children as the node reads them. -/
theorem children_eq {mn : MachineData} {v : BitVec 64} {cs : List (ClaimsW × ProofW)}
    (h : VecOf ChildN 160 mn.dmem v cs) (hp : NodeAggDefs.chP mn = ptrAt mn.dmem v)
    (hn : NodeAggDefs.nCh mn = cs.length) :
    (List.range (NodeAggDefs.nCh mn)).map (NodeAggDefs.childOf mn) = cs.map childV := by
  refine List.ext_getElem (by simp [hn]) fun j h1 h2 => ?_
  have hj : j < cs.length := by simpa [hn] using h1
  obtain ⟨-, hx, -, hs, hd, -, -, hpt⟩ := h.2.2 j hj
  simp only [List.getElem_map, List.getElem_range]
  have ha : NodeAggDefs.chA mn j = ptrAt mn.dmem v + BitVec.ofNat 64 (160 * j) := by
    unfold NodeAggDefs.chA; rw [hp]
  unfold NodeAggDefs.childOf childV
  rw [ha, hx, hs, hd, hpt]

/-- The raw signers' claims as the node reads them. -/
theorem raw_eq {d : DataMem} {v v' : BitVec 64} {e : Nat} {ss : List (List UInt8 × List UInt8 × List UInt8)}
    (h : VecOf SignerAt e d v ss) (hp : ptrAt d v' = ptrAt d v) (hl : lenAt d v' = lenAt d v) :
    NodeAggDefs.rawClaims d v' e = ss.map signerClaim := by
  unfold NodeAggDefs.rawClaims
  rw [hp, hl, h.2.1]
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  have hj : j < ss.length := by simpa using h1
  simp only [List.getElem_map, List.getElem_range]
  exact h.2.2 j hj

/-- **The node's input is the model's**, given the rate, the program, the children and the raw vectors (headers
copied from `xv`, `sv`) in memory. -/
theorem inOf_eq {mn : MachineData} {c : CompiledV} {r : InputW} {cv xv sv : BitVec 64}
    (hrate : word mn.dmem (rspOf mn + 8#64) = BitVec.ofNat 64 r.logInvRate) (hr : r.logInvRate < 2 ^ 64)
    (hg : ProgAt mn.dmem (NodeAggDefs.gP mn) (progOf c))
    (hch : VecOf ChildN 160 mn.dmem cv r.children) (hp : NodeAggDefs.chP mn = ptrAt mn.dmem cv)
    (hn : NodeAggDefs.nCh mn = r.children.length)
    (hx : VecOf SignerAt 2468 mn.dmem xv r.xmss) (hxp : ptrAt mn.dmem (NodeAggDefs.rxH mn) = ptrAt mn.dmem xv)
    (hxl : lenAt mn.dmem (NodeAggDefs.rxH mn) = lenAt mn.dmem xv)
    (hs : VecOf SignerAt 7804 mn.dmem sv r.sphincs) (hsp : ptrAt mn.dmem (NodeAggDefs.rsH mn) = ptrAt mn.dmem sv)
    (hsl : lenAt mn.dmem (NodeAggDefs.rsH mn) = lenAt mn.dmem sv)
    (htab : NodeAggDefs.tblWords mn = (progOf c).table) (hops : lenAt mn.dmem (NodeAggDefs.gP mn) = (progOf c).nOps)
    (hpr : (List.range (NodeAggDefs.nCh mn)).map (fun i => proofOf mn.dmem (NodeAggDefs.chA mn i + 112#64)) =
      r.children.map fun ch => proofV ch.2)
    (hxe : NodeAggDefs.rawEls mn.dmem (NodeAggDefs.rxH mn) 2468 = r.xmss.map xElem)
    (hse : NodeAggDefs.rawEls mn.dmem (NodeAggDefs.rsH mn) 7804 = r.sphincs.map sElem) :
    NodeAggDefs.inOf mn = nodeIn (progOf c) r := by
  obtain ⟨-, hlen, hiv⟩ := hg
  unfold NodeAggDefs.inOf nodeIn
  have e1 : NodeAggDefs.rate mn = r.logInvRate := by
    unfold NodeAggDefs.rate; rw [hrate, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hr
  have e2 : NodeAggDefs.nTbl mn = (progOf c).nTable := by
    unfold NodeAggDefs.nTbl; rw [← hlen]; unfold lenAt; rw [add120]
  rw [e1, e2, hiv, children_eq hch hp hn, raw_eq hx hxp hxl, raw_eq hs hsp hsl, htab, hops, hpr, hxe, hse]

variable [XHostV]

/-- **What the node's call needs past 1480's facts**: the node's `PreX`; the guest decoding to `guestOfC c`; the
stacked words, the instruction count, the children's proofs and the raw signers' elements the node reads. -/
structure NodeXAt (M : Ms) (Kn : Nat) (mn : MachineData) (c : CompiledV) (r : InputW) : Prop where
  x : NodeAggDefs.PreX Kn mn
  guest : progV M.F mn.dmem (NodeAggDefs.gP mn) = guestOfC c
  table : NodeAggDefs.tblWords mn = (progOf c).table
  nOps : lenAt mn.dmem (NodeAggDefs.gP mn) = (progOf c).nOps
  proofs : (List.range (NodeAggDefs.nCh mn)).map (fun i => proofOf mn.dmem (NodeAggDefs.chA mn i + 112#64)) =
    r.children.map fun ch => proofV ch.2
  xEl : NodeAggDefs.rawEls mn.dmem (NodeAggDefs.rxH mn) 2468 = r.xmss.map xElem
  sEl : NodeAggDefs.rawEls mn.dmem (NodeAggDefs.rsH mn) 7804 = r.sphincs.map sElem

end

end

end X86.Pilot.FvPNode
