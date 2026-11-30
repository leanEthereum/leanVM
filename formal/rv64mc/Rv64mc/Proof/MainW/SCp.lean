/-
  Rv64mc.Proof.MainW.SCp

  `main`'s part `SCpW` (labels 74 to 92): `MainT.sCp`'s copy loop, by `Total.loop` with the scalars left (`a5`) as
  the measure, the `halt`s stopping the run as in `MainT`, with the decoder, the bytecode and public input, and the
  stream read so far. Each scalar is the decoder's read of the two words at the reader (`sCp_stepW`), which `main`
  loads and stores at the end of the stream's buffer: the stream grows by `scalarOf c0 c1`, whose limbs are those
  words (`eListAt_push`, `Walk.Main.EListAt.snoc`, `Bytes.limbs_scalarOf`). The stores lie in the buffer, above the
  frame, so the public input's bytes are kept (`digestAt_keep`). After the last scalar the decoder passes to the
  phases' count without a word (`MainB.s64_zero`) and the stream is all read (`StW`).

  ## Main results

  * `sCp_stepW`, `eListAt_push`, `sCpW`
-/

import Rv64mc.Proof.MainW.S28B
import Rv64mc.Proof.MainB.SCp
import Rv64mc.Proof.Walk.MainStream

namespace Rv64mc.Proof.MainW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Proof.MainT (fr_heap)
open Rv64mc.Proof.MainB (DecodeAt input_kept s64_zero sCp_sub2)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

/-- **A scalar read**: the two words at the reader, 16 bytes on. -/
theorem sCp_stepW {words : List Word} {bc : List LeanVM.Parameters.K} {pi : LeanVM.Protocol.Digest} {n : Nat}
    {acc : List LeanVM.Parameters.E} {pos : Nat} {ptr len : Word}
    (hD : DecodeAt words (.stream bc pi (n + 1) acc) pos ptr len) (h2 : 2 ≤ len.toNat) :
    ∃ (h1 : pos + 1 < words.length), DecodeAt words (.stream bc pi n (acc ++ [scalarOf words[pos] words[pos + 1]]))
      (pos + 2) (ptr + 16#64) (len - 2#64) := by
  have hl := hD.len_toNat
  have h1 : pos + 1 < words.length := by omega
  refine ⟨h1, hD.advance (k := 2) (by omega) ?_⟩
  have e : words.drop pos = words[pos] :: words[pos + 1] :: words.drop (pos + 2) := by
    rw [List.drop_eq_getElem_cons (by omega)]; congr 1
    rw [List.drop_eq_getElem_cons (by omega)]
  rw [e]
  rfl

/-- **The stream grown by a scalar**: its two limbs stored at the buffer's end, `x - 8` and `x`. -/
theorem eListAt_push {M : MachineState} {a x c0 c1 : Word} {acc : List LeanVM.Parameters.E}
    (h : EListAt M a (acc.map Model.limbs)) (hx : x.toNat = a.toNat + 16 * acc.length + 8)
    (hn : a.toNat + 16 * (acc.length + 1) < 2 ^ 64) :
    EListAt ((M.setMem (x + 18446744073709551608#64) c0).setMem x c1) a
      ((acc ++ [scalarOf c0 c1]).map Model.limbs) := by
  have hl : (acc.map Model.limbs).length = acc.length := List.length_map _
  have e0 : x + 18446744073709551608#64 = a + BitVec.ofNat 64 (16 * (acc.map Model.limbs).length) := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (a + BitVec.ofNat 64 (16 * acc.length)).toNat = a.toNat + 16 * acc.length := toNat_add_ofNat (by omega)
    rw [hl, h1, BitVec.toNat_add, hx, BitVec.toNat_ofNat]
    omega
  have e1 : x = a + BitVec.ofNat 64 (16 * (acc.map Model.limbs).length + 8) := by
    apply BitVec.eq_of_toNat_eq
    have h1 : (a + BitVec.ofNat 64 (16 * acc.length + 8)).toNat = a.toNat + (16 * acc.length + 8) :=
      toNat_add_ofNat (by omega)
    rw [hl, h1, hx]
    omega
  rw [e0, e1, List.map_append, List.map_singleton]
  exact Walk.Main.EListAt.snoc h (by rw [hl]; omega) (by rw [limbs_scalarOf]) (by rw [limbs_scalarOf])

/-- **`SCpW`**: from the copy loop's head `ICpW`, the loop, then `I93W`; or the abort. -/
theorem sCpW (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need : Nat} (hn : 416 ≤ need) (hhalt : Aborts env p L.halt.idx 0) (words : List Word) :
    SCpW env words p i need := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts
  have g93 : Goes env p i Q ret top rest regs m 186 (I93W words) := houts (186, I93W words) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨hpre, hend⟩ := hC
  have hnx := hpre.2.2.2
  clear houts
  have hlay := env.layout
  have htop := hW.top_le
  have hE : env.heapEnd.toNat = 0x78000000 := by rw [hend]; rfl
  intro R M hI
  refine Total.loop (I := rvIsa)
    (fun k (R : Reg → Word) (M : MachineState) => ICpW words env ret top regs m R M ∧ (R Reg.x15).toNat = k) ?_ _ R
    M ⟨hI, rfl⟩
  clear R M hI
  intro k R M ⟨hI, hk⟩ ih
  obtain ⟨M0, ⟨hFr, h9, h8, hB, h14, hw, h15, h15l, hsrc, h9l, h11a, hdst⟩, bc, pi, acc, hHd, ⟨pos, hD⟩, hEL, hlen,
    hle, hcap, hLive⟩ := hI
  have hR' : R .x2 = top + 18446744073709551200#64 := hFr.1
  have hM := hFr.2.1
  have hkept := input_kept hpre hM
  have hst : env.Static M := hM.2.2.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have hW' : Windows env (top + 18446744073709551200#64) M :=
    (hW.after hM.2.1 hM.1.1).callee (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have e1 : inputPtrAt (top + 18446744073709551272#64) = top + 18446744073709551272#64 := by simp [inputPtrAt]
  have e2 : inputLenAt (top + 18446744073709551272#64) = top + 18446744073709551280#64 := by
    simp only [inputLenAt, Layouts.Input.f0, Layouts.SliceE.len]; rw [BitVec.add_assoc]; rfl
  have hq := hFr.2.2.1.2
  rw [e1, e2, ← h9, ← h8] at hq
  obtain ⟨hq0, hq8, hql⟩ := hq
  have h15n : (R .x15).toNat ≠ 0 := fun h => h15 (BitVec.eq_of_toNat_eq (by simpa using h))
  have hB0 := hB
  have hB' := hB.resolve_left (by omega)
  obtain ⟨hb0, hb1, hb2⟩ := hB'
  have hG := hFr.2.2.2.2.1
  have hn0 := hFr.2.2.2.2.2.2
  have hx11 : (R .x11).toNat ≤ 0x20000000 := by omega
  have hnB := (env.next M).isLt
  clear hB
  obtain ⟨n, hn1⟩ : ∃ n, (R .x15).toNat = n + 1 := ⟨(R .x15).toNat - 1, by omega⟩
  rw [hn1] at hD
  rv_introT hR'
  rv_symT hp stop [186] with [hL, hlim] using [hhalt]
  all_goals
    have h12 : 2 ≤ (R .x12).toNat := by
      have a1 : (R .x12).toNat ≠ 1 := fun h => hc_1 (by rw [h14]; exact BitVec.eq_of_toNat_eq (by simpa using h))
      have a0 : (R .x12).toNat ≠ 0 := fun h => hc_2 (BitVec.eq_of_toNat_eq (by simpa using h))
      omega
    obtain ⟨hp1, hD'⟩ := sCp_stepW hD h12
    rw [sCp_sub2] at hD'
    have hc0 : M.getMem (R .x11) = words[pos] := by simpa using hD.getMem (k := 0) hkept (by omega)
    have hc1 : M.getMem (R .x11 + 8#64) = words[pos + 1] := by simpa using hD.getMem (k := 1) hkept hp1
    rw [← hc0, ← hc1] at hD'
    have hnm : (env.next m).toNat ≤ (env.next M0).toNat := by rw [hnx]; exact hn0
    have e13m : (R .x13 + 18446744073709551608#64).toNat = (R .x13).toNat - 8 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    obtain ⟨hF1, hn1', k1⟩ := fr_heap (a := R .x13 + 18446744073709551608#64) (v := M.getMem (R .x11)) hFr hFr.1
      hlim hnm (by omega) (by omega)
    obtain ⟨hF2, hn2, k2⟩ := fr_heap (a := R .x13) (v := M.getMem (R .x11 + 8#64)) hF1 hFr.1 hlim hnm (by omega)
      (by rw [hn1']; omega)
    have e272 : (top + 18446744073709551272#64).toNat = top.toNat - 344 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e280 : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e352 : (top + 18446744073709551352#64).toNat = top.toNat - 264 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e11 : (R .x11 + 16#64).toNat = (R .x11).toNat + 16 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hBM := hB0.grow (M := M) (by rw [hn2, hn1'])
    have hEL' := eListAt_push (x := R .x13) (c0 := M.getMem (R .x11)) (c1 := M.getMem (R .x11 + 8#64)) hEL
      (by omega) (by omega)
    have hHd' : HdW env top M0 ((M.setMem (R .x13 + 18446744073709551608#64) (M.getMem (R .x11))).setMem (R .x13)
        (M.getMem (R .x11 + 8#64))) bc pi :=
      ⟨hHd.1, digestAt_keep hHd.2 (by omega) fun b h1 _ => by rw [k2 _ (by omega), k1 _ (by omega)]⟩
    have hLive' : env.Live ((M.setMem (R .x13 + 18446744073709551608#64) (M.getMem (R .x11))).setMem (R .x13)
        (M.getMem (R .x11 + 8#64))) (R .x20) (16 * (R .x18).toNat) := by
      unfold Env.Live at hLive ⊢; rw [hn2, hn1']; exact hLive
    clear hW' hW hst hF1 hFr hHd hEL hc0 hc1
  · have e12 : (R .x12 + 18446744073709551614#64).toNat = (R .x12).toNat - 2 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e13 : (R .x13 + 16#64).toNat = (R .x13).toNat + 16 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e15 : (R .x15 + 18446744073709551615#64).toNat = (R .x15).toNat - 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e15n : (R .x15 + 18446744073709551615#64).toNat = n := by rw [e15]; omega
    have hD3 : DecodeAt words (.stream bc pi (R .x15 + 18446744073709551615#64).toNat
        (acc ++ [scalarOf (M.getMem (R .x11)) (M.getMem (R .x11 + 8#64))])) (pos + 2)
        (R .x11 + 16#64) (R .x12 + 18446744073709551614#64) := by rw [e15n]; exact hD'
    refine ih (R .x15 + 18446744073709551615#64).toNat _ _ (by rw [e15]; omega)
      ⟨⟨M0, ⟨⟨rfl, hF2.2⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, bc, pi, _, hHd', ⟨pos + 2, hD3⟩, hEL',
        ?_, hle, hcap, hLive'⟩, rfl⟩
    all_goals simp only [Tactic.rf_get_x8, Tactic.rf_get_x9, Tactic.rf_get_x10, Tactic.rf_get_x11,
      Tactic.rf_get_x12, Tactic.rf_get_x13, Tactic.rf_get_x14, Tactic.rf_get_x15, Tactic.rf_get_x18,
      Tactic.rf_get_x20, e11, e12, e13, e15, List.length_append, List.length_singleton]
    · rw [k2 _ (by omega), k1 _ (by omega)]; exact h9
    · rw [k2 _ (by omega), k1 _ (by omega)]; exact h8
    · exact hBM
    · exact h14
    · rw [hw]; grind
    · exact hc
    all_goals omega
  · have e15 : (R .x15).toNat = 1 := by
      have := congrArg BitVec.toNat hc_3
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; omega
    have e10 : (R .x10).toNat + 2 = (R .x12).toNat := by
      have := congrArg BitVec.toNat hw
      rw [BitVec.toNat_add, BitVec.toNat_add] at this; omega
    have hn0' : n = 0 := by omega
    subst hn0'
    have e1210 : R .x12 + 18446744073709551614#64 = R .x10 :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    rw [e1210] at hD'
    have hD93 := s64_zero hD'
    refine g93 _ _ ⟨M0, ⟨⟨rfl, hF2.2⟩, hBM, hc, ?_, ?_, ?_⟩, ⟨bc, pi, _⟩, hHd', ⟨pos + 2, hD93⟩,
      ⟨hEL', ?_, hle, hcap, hLive'⟩⟩
    all_goals simp only [Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x18, e11, List.length_append,
      List.length_singleton]
    all_goals omega
  · exact hF2.2.1.2.2.1
  · exact hF2.2.1.1.2.1

end Rv64mc.Proof.MainW

/-- info: 'Rv64mc.Proof.MainW.sCpW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.sCpW
