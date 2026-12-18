module

public import LeanVM.Pcs.RpmCalls

/-!
# The state of leanPCS's hash on lanes and on bytes

The transfer of leanPCS's hash reads a state of `25` lanes as bytes split into a digest part of 40
bytes, 96 more bytes of the rate and 64 bytes of capacity (`LeanPcs.state320Equiv`), and a digest of
five lanes as its 40 bytes (`LeanPcs.digest320Equiv`). Byte `8 i + k` is byte `k` of lane `i`,
little-endian.

* `state320_fst_fst`, `state320_fst_snd`, `state320_snd`: each byte of the split state, from the
  lanes.
* `state320_zero`, `state320_absorbInput`: the zero state, and XORing a block into the rate.
* `state320_keep`: a state keeping lanes `16..24` of another keeps its capacity and its byte `135`.
* `toList_digest320`: the bytes of a digest.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.RpmVcv

/-! ## The state -/

/-- Byte `j` of the digest part, from the lanes. -/
theorem state320_fst_fst (s : KeccakState) (j : ℕ) (hj : j < 40) :
    (state320Equiv s).1.1[j] = (wordBytes (s[j / 8]'(by omega))).getD (j % 8) 0 := by
  have e : (state320Equiv s).1.1[j] =
      if h : j < 32 then (KState.toRpm s).1.1[j] else (KState.toRpm s).1.2[j - 32] := by
    simp only [state320Equiv, Equiv.trans_apply, stateEquiv_apply, Common.stateRegroup,
      Common.SpState.mapRate, Equiv.prodCongr_apply, Prod.map, Common.regroup, Equiv.coe_fn_mk,
      Vector.getElem_ofFn]
  rw [e]
  split_ifs with h
  · exact toRpm_fst_fst s j h
  · rw [toRpm_fst_snd s (j - 32) (by omega)]
    have e2 : 32 + (j - 32) = j := by omega
    simp only [e2]

/-- Byte `40 + j` of the state, in the rest of the rate, from the lanes. -/
theorem state320_fst_snd (s : KeccakState) (j : ℕ) (hj : j < 96) :
    (state320Equiv s).1.2[j] =
      (wordBytes (s[(40 + j) / 8]'(by omega))).getD ((40 + j) % 8) 0 := by
  have e : (state320Equiv s).1.2[j] = (KState.toRpm s).1.2[j + 8] := by
    simp only [state320Equiv, Equiv.trans_apply, stateEquiv_apply, Common.stateRegroup,
      Common.SpState.mapRate, Equiv.prodCongr_apply, Prod.map, Common.regroup, Equiv.coe_fn_mk,
      Vector.getElem_ofFn]
  rw [e, toRpm_fst_snd s (j + 8) (by omega)]
  have e2 : 32 + (j + 8) = 40 + j := by omega
  simp only [e2]

/-- Byte `136 + j` of the state, in the capacity, from the lanes. -/
theorem state320_snd (s : KeccakState) (j : ℕ) (hj : j < 64) :
    (state320Equiv s).2[j] =
      (wordBytes (s[(136 + j) / 8]'(by omega))).getD ((136 + j) % 8) 0 :=
  toRpm_snd s j hj

/-- The zero state. -/
theorem state320_zero : state320Equiv (Vector.replicate 25 0) = Common.KState320.zero :=
  pcsKit_laws.state_zero

/-- The block of the 136 bytes `bs` (missing bytes read as zero), a digest part of 40 bytes and 96
more. -/
def block320 (bs : List UInt8) : Common.KBlock320 := Common.regroup (Common.KBlock.ofBytes bs)

/-- Two lists of 136 bytes with the same block are equal. -/
theorem block320_inj {a b : List UInt8} (ha : a.length = 136) (hb : b.length = 136)
    (h : block320 a = block320 b) : a = b := by
  have h1 := congrArg Common.KBlock.toBytes (Common.regroup.injective h)
  rwa [Common.KBlock.toBytes_ofBytes ha, Common.KBlock.toBytes_ofBytes hb] at h1

/-- **XORing a block's lanes into the rate is XORing its bytes.** -/
theorem state320_absorbInput (s : KeccakState) (block : List UInt8) :
    state320Equiv (Vector.ofFn fun i : Fin 25 ↦
        if i.val < 17 then Keccak.lane s i ^^^ littleEndianLane block i else Keccak.lane s i) =
      Common.absorb (state320Equiv s) (block320 block) := by
  change Common.stateRegroup (KState.toRpm _) = _
  rw [toRpm_absorbInput]
  exact (Common.absorb_mapRate Common.regroup Common.regroup_rxor _ _).symm

/-- A state keeping lanes `16..24` of another keeps its capacity (lanes `17..24`, bytes
`136..199`) and its byte `135` (the top byte of lane `16`). -/
theorem state320_keep (x y : KeccakState) (h : ∀ i : Fin 25, 16 ≤ i.val → x[i] = y[i]) :
    (state320Equiv x).2 = (state320Equiv y).2 ∧
      (state320Equiv x).1.2[95] = (state320Equiv y).1.2[95] := by
  have h' : ∀ i (hi : 16 ≤ i) (hi' : i < 25), x[i] = y[i] := fun i hi hi' ↦ by
    simpa only [Fin.getElem_fin] using h ⟨i, hi'⟩ hi
  refine ⟨Vector.ext fun j hj ↦ ?_, ?_⟩
  · rw [state320_snd _ _ hj, state320_snd _ _ hj, h' _ (by omega) (by omega)]
  · rw [state320_fst_snd _ _ (by norm_num), state320_fst_snd _ _ (by norm_num),
      h' _ (by norm_num) (by norm_num)]

/-! ## The digest -/

/-- The 40 bytes of a digest are the bytes of its five lanes. -/
theorem toList_digest320 (d : Digest320) : (digest320Equiv d).toList = lanesBytes d.toList :=
  toList_bytesOfLanes rfl d

end LeanPcs.Zk

end
