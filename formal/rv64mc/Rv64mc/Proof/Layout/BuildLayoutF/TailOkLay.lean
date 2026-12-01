/-
  Rv64mc.Proof.Layout.BuildLayoutF.TailOkLay

  The vectors of `build_layout`'s result (function 45) as the specification reads them, at a memory `X` agreeing
  with an earlier one below its `NEXT` (`Kb`): the tables (`tablesAtF`, from `TabsT` and the values `TVF`), a side's
  bus blocks (`blocksAtF`, from `VI` and `VF`: each block's coordinates `CoordsIn lo hi` widened to the live forms
  `FormIn 0 NEXT`), the heights (`heightsAtF`), the placements (`placementsAtF`), and the borrowed bytecode
  (`bytecodeAt_keep`). A buffer is live where it holds an element (`Good`, `blocks_pos`, `ksOf_pos`).

  ## Main results

  * `tablesAtF`, `blocksAtF`, `heightsAtF`, `placementsAtF`, `bytecodeAt_keep`
-/

import Rv64mc.Proof.Layout.BuildLayoutF.TailOkModel
import Rv64mc.Proof.Layout.BuildLayoutF.Inv
import Rv64mc.Proof.Layout.CountedF

namespace Rv64mc.Proof.Layout.BuildLayoutF

open RiscvZkvm.Rv64 Rv64mc.Spec.Runtime Rv64mc.Model
open Rv64mc.Proof.Layout.BuildLayoutT (Kb TabsT VI InB Off3)
open Rv64mc.Proof.Layout.ExtendTrustedT (bufHi)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FormInKeep (CoordsIn coordsIn_move)
open Rv64mc.Spec.Transcript (LiveVecAt ArrayAt HeapKept)
open Rv64mc.Spec.Layout (UsizesAt OptPlacementAt FormIn)
open Rv64mc.Spec.Bus (TableAt BusBlockAt BlocksAt FormsAt LiveFormAt)
open LeanVM.Protocol.Verifier (BusBlock)

variable {env : Env}

theorem ofNat_toNat' (x : Word) : x = BitVec.ofNat 64 x.toNat := by simp

/-- **The six tables** at `s`, their header `(6, B, 6)`, frozen at `MT`. -/
theorem tablesAtF {MT X : MachineState} {s B : Word} (hT : TabsT env MT B) (hTV : TVF env MT B)
    (hB : B.toNat + 480 ≤ (env.next MT).toNat) (hn : (env.next MT).toNat ≤ (env.next X).toNat)
    (hk : Kb (env.next MT).toNat MT X) (h0 : X.getMem s = 6#64) (h8 : X.getMem (s + 8#64) = B)
    (h16 : X.getMem (s + 16#64) = 6#64) :
    LiveVecAt env 80 (ArrayAt 80 (TableAt env)) X (s + BitVec.ofNat 64 Layouts.Layout.tables) tablesRust := by
  have hlt : B.toNat + 480 < 2 ^ 64 := by have := (env.next MT).isLt; omega
  have es : s + BitVec.ofNat 64 Layouts.Layout.tables = s := BitVec.add_zero s
  rw [es]
  refine ⟨B, 6, ⟨by rw [vecPtr_eq]; exact h8, by rw [vecCap_eq, h0], by rw [vecLen_eq, h16]; rfl,
    by decide, by decide, fun k hkl => ?_⟩, by unfold Env.Live; rw [tablesRust_length]; omega⟩
  have hk6 : k < 6 := hkl
  obtain ⟨hv, -, ht⟩ := hT k hk6
  obtain ⟨hl, he, -⟩ := hTV k hk6
  have ea : (B + BitVec.ofNat 64 (80 * k)).toNat = B.toNat + 80 * k := toNat_add_ofNat (by omega)
  rw [show tablesRust[k] = tablesRust.getD k default from (List.getD_eq_getElem _ _ hkl).symm]
  obtain ⟨-, hpad, -⟩ := tables_facts _ (getD_mem hk6)
  refine ⟨?_, by rw [opcode_getD hk6]; omega, ?_⟩
  · have e72 : (B + BitVec.ofNat 64 (80 * k + Layouts.Table.opcode)).toNat = B.toNat + 80 * k + 72 :=
      toNat_add_ofNat (by simp only [Layouts.Table.opcode]; omega)
    rw [opcode_getD hk6, BitVec.add_assoc, BitVec.ofNat_add_ofNat, hk _ (by rw [e72]; omega)]
    exact ht
  · set a := B + BitVec.ofNat 64 (80 * k) with ha
    have e0 : a + BitVec.ofNat 64 Layouts.Table.padding = a := BitVec.add_zero a
    rw [e0]
    obtain ⟨-, hlc, hc63⟩ := FormReprT.vecT_buf hv
    rcases PairFormT.vecT_bufCap hv with hc0 | ⟨-, hlive, -⟩
    · omega
    unfold Env.Live at hlive
    have k8 : X.getMem (a + 8#64) = MT.getMem (a + 8#64) := hk _ (by rw [toNat_add_ofNat (by omega)]; omega)
    have k0 : X.getMem a = MT.getMem a := hk _ (by omega)
    have k16 : X.getMem (a + 16#64) = MT.getMem (a + 16#64) := hk _ (by rw [toNat_add_ofNat (by omega)]; omega)
    have hcap := (vecCap MT a).isLt
    refine ⟨vecPtr MT a, (vecCap MT a).toNat, ⟨by rw [vecPtr_eq, vecPtr_eq, k8],
      by rw [vecCap_eq, k0, ← vecCap_eq]; exact ofNat_toNat' _,
      by rw [vecLen_eq, k16, ← vecLen_eq, List.length_map, ← hl]; exact ofNat_toNat' _,
      by rw [List.length_map]; omega, by omega, he.keep fun b hb => hk b ?_⟩, ?_⟩
    · unfold InRange at hb; simp only [List.length_map, Layouts.E.byteSize] at hb; omega
    · unfold Env.Live; simp only [List.length_map, Layouts.E.byteSize]; omega

/-- **A side's blocks** at `s'`, its header copied from `h` at `M0`, where `VI` and `VF` hold. -/
theorem blocksAtF {N n : Nat} {M0 X : MachineState} {P Q C h s' : Word} {bs : List BusBlock}
    (hvi : VI env N M0 P Q C h n) (hnl : n = (vecLen M0 h).toNat) (hvf : VF env N M0 P Q C h bs)
    (hgood : ∀ b ∈ bs, Good b) (hpos : 0 < bs.length)
    (hn : (env.next M0).toNat ≤ (env.next X).toNat) (hk : Kb (env.next M0).toNat M0 X)
    (h0 : X.getMem s' = M0.getMem h) (h8 : X.getMem (s' + 8#64) = M0.getMem (h + 8#64))
    (h16 : X.getMem (s' + 16#64) = M0.getMem (h + 16#64)) : BlocksAt env X s' bs := by
  obtain ⟨hlen, hB⟩ := hvf
  have hcap := hvi.2.1
  have hv := hvi.1
  obtain ⟨-, -, hc63⟩ := FormReprT.vecT_buf hv
  have hbuf : bufHi M0 h ≤ (env.next M0).toNat ∧ (vecPtr M0 h).toNat + 48 * (vecCap M0 h).toNat = bufHi M0 h := by
    rcases hvi.buf with h0' | ⟨-, h2, -⟩
    · omega
    · exact ⟨h2, by unfold bufHi; ring⟩
  refine ⟨vecPtr M0 h, (vecCap M0 h).toNat, ⟨by rw [vecPtr_eq, vecPtr_eq, h8],
    by rw [vecCap_eq, h0, ← vecCap_eq]; exact ofNat_toNat' _,
    (by rw [vecLen_eq, h16, ← vecLen_eq, ← hlen]; exact ofNat_toNat' _), by omega, by omega, fun j hj => ?_⟩,
    by unfold Env.Live; simp only [Layouts.BusBlock.byteSize]; omega⟩
  obtain ⟨e, hlt, -⟩ := VI.blk_lt hvi (j := j) (by omega)
  obtain ⟨⟨lo, hi, h1, h2, hc, -⟩, w24, w32, w40⟩ := hB j hj
  obtain ⟨g1, g2, g3, g4⟩ := hgood _ (List.getElem_mem hj)
  set a := vecPtr M0 h + BitVec.ofNat 64 (48 * j) with ha
  have hnx := (env.next M0).isLt
  have kw : ∀ o, o < 48 → X.getMem (a + BitVec.ofNat 64 o) = M0.getMem (a + BitVec.ofNat 64 o) := fun o ho =>
    hk _ (by rw [toNat_add_ofNat (by omega)]; omega)
  have hc' : CoordsIn 0#64 (env.next X) X a bs[j].coordinates := by
    have hX : CoordsIn lo hi X a bs[j].coordinates :=
      coordsIn_move hc (fun o ho => kw (8 * o) (by omega)) fun b hb1 hb2 => hk b (by omega)
    exact CountedF.coordsIn_mono (CountedF.coordsIn_lo hX (by simp)) (by omega)
  obtain ⟨q, cap, hva, hbi⟩ := hc'
  have hcl := hva.len_le
  refine ⟨?_, by rw [← kw 24 (by omega)] at w24; exact w24, by omega, by rw [← kw 32 (by omega)] at w32; exact w32,
    g2, by rw [← kw 40 (by omega)] at w40; exact w40, by omega⟩
  rw [show a + BitVec.ofNat 64 Layouts.BusBlock.coordinates = a from BitVec.add_zero a]
  refine ⟨q, cap, ⟨hva.ptr_eq, hva.cap_eq, hva.len_eq, hva.len_le, hva.cap_lt, fun k hk => hva.elems.2 k hk⟩, ?_⟩
  rcases hbi with h0' | ⟨-, hr⟩
  · omega
  · unfold Env.Live; simp only [Layouts.Form.byteSize]; simp only [Layouts.Vec.byteSize] at hr
    have := Nat.mul_le_mul_left 24 hcl; omega

/-- **The heights** at `s'`, header `(hc, hp, hl)`, their buffer holding `hsOf rows` at `MT`. -/
theorem heightsAtF {MT X : MachineState} {s' hc hp hl : Word} {rows : List Word} (hb : HV MT hp rows)
    (hll : hl.toNat = (hsOf rows).length) (hpos : 0 < (hsOf rows).length) (hle : hl.toNat ≤ hc.toNat)
    (hc63 : hc.toNat * 8 < 2 ^ 63) (hbuf : hl.toNat = 0 ∨ hp.toNat + 8 * hl.toNat ≤ (env.next MT).toNat)
    (hn : (env.next MT).toNat ≤ (env.next X).toNat) (hk : Kb (env.next MT).toNat MT X)
    (h0 : X.getMem s' = hc) (h8 : X.getMem (s' + 8#64) = hp) (h16 : X.getMem (s' + 16#64) = hl) :
    LiveVecAt env 8 UsizesAt X s' (hsOf rows) := by
  rcases hbuf with h | hbuf
  · omega
  refine ⟨hp, hc.toNat, ⟨by rw [vecPtr_eq, h8], by rw [vecCap_eq, h0]; exact ofNat_toNat' _,
    by rw [vecLen_eq, h16, ← hll]; exact ofNat_toNat' _, by omega, by omega, ?_⟩, by unfold Env.Live; omega⟩
  refine hb.keep fun b hbr => hk b ?_
  unfold InRange at hbr; simp only [List.length_map] at hbr; omega

/-- **The placements** at `s'`, header `(cap, q, n)`, holding `ps` at `Mx`, their buffer `BufT`. -/
theorem placementsAtF {Mx X : MachineState} {s' cap q n : Word} {ps : List (Option PlacementRust)}
    (ha : ArrayAt 24 OptPlacementAt Mx q ps) (hpl : n.toNat = ps.length) (hpos : 0 < ps.length)
    (hle : n.toNat ≤ cap.toNat) (hc63 : cap.toNat * 24 < 2 ^ 63) (hb : BufT env Mx cap q 24)
    (hn : (env.next Mx).toNat ≤ (env.next X).toNat) (hk : Kb (env.next Mx).toNat Mx X)
    (h0 : X.getMem s' = cap) (h8 : X.getMem (s' + 8#64) = q) (h16 : X.getMem (s' + 16#64) = n) :
    LiveVecAt env 24 (ArrayAt 24 OptPlacementAt) X s' ps := by
  rcases hb with h | ⟨-, hlive, -⟩
  · omega
  unfold Env.Live at hlive
  have hnx := (env.next Mx).isLt
  refine ⟨q, cap.toNat, ⟨by rw [vecPtr_eq, h8], by rw [vecCap_eq, h0]; exact ofNat_toNat' _,
    by rw [vecLen_eq, h16, ← hpl]; exact ofNat_toNat' _, by omega, by omega, fun k hk' => ?_⟩,
    by unfold Env.Live; omega⟩
  have e : (q + BitVec.ofNat 64 (24 * k)).toNat = q.toNat + 24 * k := toNat_add_ofNat (by omega)
  have kw : ∀ o, o < 24 → X.getMem (q + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 o) =
      Mx.getMem (q + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 o) := fun o ho =>
    hk _ (by rw [toNat_add_ofNat (by omega), e]; omega)
  have hx := ha k hk'
  cases hp : ps[k] with
  | none =>
    rw [hp] at hx
    exact (kw 0 (by omega)).trans hx
  | some p =>
    rw [hp] at hx
    exact ⟨(kw 0 (by omega)).trans hx.1, (kw 8 (by omega)).trans hx.2.1, (kw 16 (by omega)).trans hx.2.2⟩

/-- **The bytecode kept**: its header owned by the caller (below `NEXT` or at or above the stack top) and every
    buffer it reads live, by a memory agreeing below `NEXT` and on the header's 64 bytes. -/
theorem bytecodeAt_keep {m X : MachineState} {a : Word} {bc : BytecodeRust} (hb : Spec.Walk.BytecodeAt env m a bc)
    (hal : a.toNat % 8 = 0) (ha : a.toNat + 64 < 2 ^ 64) (hn : (env.next m).toNat ≤ (env.next X).toNat)
    (hk : ∀ x : Word, x.toNat < (env.next m).toNat ∨ (a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 64) →
      X.getMem x = m.getMem x) : Spec.Walk.BytecodeAt env X a bc := by
  have hK : HeapKept env m X := ⟨hn, fun b hb => hk b (.inl hb)⟩
  have kb : ∀ b : Word, b.toNat < (env.next m).toNat → X.getByte b = m.getByte b := fun b hb =>
    getByte_congr (hk _ (.inl (by have := toNat_alignToDword b; omega)))
  have hnx := (env.next m).isLt
  obtain ⟨hlen, hiv, hblk⟩ := hb
  refine ⟨?_, ?_, ?_⟩
  · have e : (a + BitVec.ofNat 64 Layouts.Bytecode.len).toNat = a.toNat + 24 := toNat_add_ofNat (by
      simp only [Layouts.Bytecode.len]; omega)
    rw [hk _ (.inr ⟨by omega, by omega⟩)]
    exact hlen
  · obtain ⟨hl, hbs⟩ := hiv
    refine ⟨hl, hbs.1, fun k hk' => ?_⟩
    have hk32 : k < 32 := by rw [hl] at hk'; exact hk'
    have e1 : (a + BitVec.ofNat 64 Layouts.Bytecode.fiat_shamir_iv).toNat = a.toNat + 32 :=
      toNat_add_ofNat (by simp only [Layouts.Bytecode.fiat_shamir_iv]; omega)
    have e : (a + BitVec.ofNat 64 Layouts.Bytecode.fiat_shamir_iv + BitVec.ofNat 64 k).toNat = a.toNat + 32 + k := by
      rw [toNat_add_ofNat (by rw [e1]; omega), e1]
    have hal' := toNat_alignToDword (a + BitVec.ofNat 64 Layouts.Bytecode.fiat_shamir_iv + BitVec.ofNat 64 k)
    rw [e] at hal'
    rw [getByte_congr (hk _ (.inr (by omega)))]
    exact hbs.2 k hk'
  · have e0 : a + BitVec.ofNat 64 Layouts.Bytecode.blocks = a := BitVec.add_zero a
    rw [e0] at hblk ⊢
    refine hblk.keep' hK (by simp only [Layouts.Vec.byteSize]; omega)
      (fun b hb => hk b (.inr (by unfold InRange at hb; simp only [Layouts.Vec.byteSize] at hb; omega)))
      fun ptr hl hbl k hk' => ?_
    refine (hbl k hk').keep hK (Spec.Transcript.ArrayAt.live_elem hl hk') fun ptr' hl' hm j hj => ?_
    have hlj := Spec.Transcript.ArrayAt.live_elem hl' hj
    obtain ⟨hw, hpos⟩ := hm j hj
    set b := ptr' + BitVec.ofNat 64 (Layouts.KVecU16.byteSize * j) with hbdef
    unfold Env.Live at hlj
    simp only [Layouts.KVecU16.byteSize] at hlj
    have e0 : b + BitVec.ofNat 64 Layouts.KVecU16.f0 = b := BitVec.add_zero b
    have e8 : (b + BitVec.ofNat 64 Layouts.KVecU16.f1).toNat = b.toNat + 8 := toNat_add_ofNat (by
      simp only [Layouts.KVecU16.f1]; omega)
    refine ⟨by rw [e0] at hw ⊢; rw [hK.2 _ (by omega)]; exact hw, ?_⟩
    refine hpos.keep hK (by unfold Env.Live; rw [e8]; simp only [Layouts.Vec.byteSize]; omega)
      fun pq hlq hh => ⟨hh.1, fun i hi => ?_⟩
    unfold Env.Live at hlq
    have h1 := hh.1
    rw [kb _ (by rw [toNat_add_ofNat (by omega)]; omega), kb _ (by rw [toNat_add_ofNat (by omega)]; omega)]
    exact hh.2 i hi

end Rv64mc.Proof.Layout.BuildLayoutF
