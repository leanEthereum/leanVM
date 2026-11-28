/-
  Rv64mc.Proof.Transcript.MerkleP.Entry

  What the entry of `Transcript::merkle` establishes before the shape's check: the block length a power of two
  `2^h` (`pow2_of`), the height the de Bruijn table gives for it `h` (`debruijn`), the opening the transcript's
  offset names with its paths (`pctx_of`), the prologue's stores apart from every object the parts read
  (`pro_get`), and the Model's run when every check passed (`run_some`).

  ## Main results

  * `pow2_of`, `log2_none`, `debruijn_table`, `debruijn`, `pctx_of`, `pro_get`, `run_some`
-/

import Rv64mc.Proof.Transcript.MerkleP.Leaves

namespace Rv64mc.Proof.Transcript.MerkleP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Protocol.Compile Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Gen.Verifier.Transcript.Transcript.Merkle (Link tmpl d_c64_b1d69b10_words)

variable {env : Env}

/-- A nonzero word with `x & (x - 1) = 0`, as the code tests it, is `2^h`. -/
theorem pow2_of {x : Word} (h0 : x ≠ 0#64) (h1 : x &&& x + 18446744073709551615#64 = 0#64) :
    ∃ h, h < 64 ∧ x = BitVec.ofNat 64 (2 ^ h) := by
  have hx : x.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
  have hs : (x + 18446744073709551615#64).toNat = x.toNat - 1 := by
    rw [BitVec.toNat_add]; simp; omega
  have hand : x.toNat &&& (x.toNat - 1) = 0 := by
    have := congrArg BitVec.toNat h1
    rwa [BitVec.toNat_and, hs] at this
  obtain ⟨h, hh⟩ := Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo.1 ⟨hx, hand⟩
  have hlt : h < 64 := by
    have := x.isLt
    rw [hh] at this
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
  exact ⟨h, hlt, BitVec.eq_of_toNat_eq (by rw [hh, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
    exact Nat.pow_lt_pow_right (by norm_num) hlt)])⟩

/-- A word that fails the code's power-of-two test has no `log2_strict`. -/
theorem log2_none {x : Word} (h : ¬x &&& x + 18446744073709551615#64 = 0#64) : Model.log2StrictRust x = none := by
  unfold Model.log2StrictRust
  rw [ite_eq_right_iff]
  intro hc
  exact absurd (by rw [show x + 18446744073709551615#64 = x - 1#64 by bv_omega]; exact hc.2) h

/-- The de Bruijn table's entry for `2^h` is `h`. -/
theorem debruijn_table : ∀ h : Fin 64,
    BitVec.zeroExtend 64 (extractByte (d_c64_b1d69b10_words.getD
      ((((BitVec.ofNat 64 (2 ^ h.val) &&& 0#64 - BitVec.ofNat 64 (2 ^ h.val)) * 151050438420815295#64) >>> 58).toNat
        / 8) 0)
      ((((BitVec.ofNat 64 (2 ^ h.val) &&& 0#64 - BitVec.ofNat 64 (2 ^ h.val)) * 151050438420815295#64) >>> 58).toNat
        % 8)) = BitVec.ofNat 64 h.val := by
  decide

/-- **The height the code reads for `2^h`** from the de Bruijn table at `B`, 8-byte aligned in the static data. -/
theorem debruijn {d : DataRef} {M : MachineState} (hw : DataRef.Words env d d_c64_b1d69b10_words)
    (hs : env.Static M) (hB : (d.hi + d.lo).toNat % 8 = 0) (hBn : (d.hi + d.lo).toNat + 64 < 2 ^ 64) {h : Nat}
    (hh : h < 64) :
    BitVec.zeroExtend 64 (M.getByte (d.hi + d.lo +
      ((BitVec.ofNat 64 (2 ^ h) &&& 0#64 - BitVec.ofNat 64 (2 ^ h)) * 151050438420815295#64) >>> 58)) =
      BitVec.ofNat 64 h := by
  generalize hI : ((BitVec.ofNat 64 (2 ^ h) &&& 0#64 - BitVec.ofNat 64 (2 ^ h)) * 151050438420815295#64) >>> 58 = I
  have hT := debruijn_table ⟨h, hh⟩
  simp only [hI] at hT
  have hI64 : I.toNat < 64 := by
    rw [← hI, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := (((BitVec.ofNat 64 (2 ^ h) &&& 0#64 - BitVec.ofNat 64 (2 ^ h)) * 151050438420815295#64)).isLt
    omega
  have e : d.hi + d.lo + I = (d.hi + d.lo + BitVec.ofNat 64 (8 * (I.toNat / 8))) + BitVec.ofNat 64 (I.toNat % 8) :=
    BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
      omega)
  have hk : I.toNat / 8 < d_c64_b1d69b10_words.length := by simp [d_c64_b1d69b10_words]; omega
  rw [e, getByte_aligned (by rw [toNat_add_ofNat (by omega)]; omega) (by omega), hw.get hs _ hk, ← hT,
    List.getD_eq_getElem _ _ hk]

/-- The opening `t.openingOffset` names, at `PO + 24 off` (`PO` the openings' buffer): `PCtx`. -/
theorem pctx_of {m : MachineState} {q : Word} {pf : Proof} (hp : ProofAt env m q pf) (hal : ProofAl m q pf)
    {off : Nat} (hoff : off < pf.openings.length) :
    m.getMem (q + 40#64) = BitVec.ofNat 64 pf.openings.length ∧
      PCtx env m (m.getMem (q + 32#64) + BitVec.ofNat 64 (24 * off)) pf.openings[off] := by
  obtain ⟨hn, -, PO, capO, hv, hlive⟩ := hp
  have hPO : m.getMem (q + 32#64) = PO := by
    simpa [vecPtr, Layouts.Vec.ptr, Layouts.Proof.merkle_openings, BitVec.add_assoc] using hv.ptr_eq
  have hlen : m.getMem (q + 40#64) = BitVec.ofNat 64 pf.openings.length := by
    simpa [vecLen, Layouts.Vec.len, Layouts.Proof.merkle_openings, BitVec.add_assoc] using hv.len_eq
  refine ⟨hlen, ?_⟩
  rw [hPO]
  have hph := hv.elems off hoff
  obtain ⟨pp, cap, hv2, hl2⟩ := hph
  have hpp : m.getMem (PO + BitVec.ofNat 64 (24 * off) + 8#64) = pp := by
    simpa [vecPtr, Layouts.Vec.ptr] using hv2.ptr_eq
  have hal2 := hal off hoff
  unfold PhaseAl at hal2
  simp only [Layouts.Proof.merkle_openings, Layouts.Vec.byteSize] at hal2
  have hPO' : vecPtr m (q + BitVec.ofNat 64 24) = PO := hv.ptr_eq
  rw [hPO'] at hal2
  have hpp' : vecPtr m (PO + BitVec.ofNat 64 (24 * off)) = pp := hv2.ptr_eq
  rw [hpp'] at hal2
  refine ⟨ArrayAt.live_elem hlive hoff, ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩
  · simpa [vecLen, Layouts.Vec.len] using hv2.len_eq
  · rw [hpp]; exact hl2
  · rw [hpp]; exact hv2.elems j hj
  · rw [hpp]; exact hal2 j hj

/-- The prologue's six stores, below `top - 48` or at or above `top`, are passed. -/
theorem pro_get {m : MachineState} {top ret r8 r9 r18 r19 r20 b : Word} (ht : 48 ≤ top.toNat)
    (hb : b.toNat < top.toNat - 48 ∨ top.toNat ≤ b.toNat) :
    ((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64) r8).setMem
      (top + 18446744073709551592#64) r9).setMem (top + 18446744073709551584#64) r18).setMem
      (top + 18446744073709551576#64) r19).setMem (top + 18446744073709551568#64) r20).getMem b = m.getMem b := by
  iterate 6 rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add]; simp; omega))]

/-- **The Model's run when every check passed**: the paths' leaves, the opening offset one more. -/
theorem run_some {root : List (BitVec 8)} {bl : Word} {qs : List Word} {lw h : Nat} {t : Model.TState}
    {ph : List Opening} (hl : Model.log2StrictRust bl = some h)
    (hph : t.proof.openings[t.openingOffset]? = some ph) (hsh : ShapeTo ph lw h ph.length)
    (hpo : (paths ph).map (·.leafIndex) = qs) (hr : t.checked = false ∨ RootsTo ph root ph.length) :
    (Model.TM.merkle root bl qs lw).run t =
      some ((paths ph).map (·.leaf), { t with openingOffset := t.openingOffset + 1 }) := by
  rw [run_eq hl hph, ite_eq_left (shape_all (by simpa using hsh)), ite_eq_left hpo, ite_eq_left]
  rcases hr with hr | hr
  · simp [hr]
  · rw [all_true fun j hj => by simp only [List.length_map] at hj; simp [hr j hj hj]]
    simp

end Rv64mc.Proof.Transcript.MerkleP
