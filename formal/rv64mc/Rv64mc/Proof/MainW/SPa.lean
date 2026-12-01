/-
  Rv64mc.Proof.MainW.SPa

  `main`'s part `SPaW` (labels 168 to 192), functionally: `MainT.sPa`'s run, its `halt`s and `handle_error` stopping
  the run. At the path loop's head with a path left (`q.paths = mm + 1` from `q.paths + i = n` and `i < n`), past the
  two `halt`s on the words left (at least two), the decoder's step reads the path's index and leaf length, the two
  words at the reader (`DecodeAt.advance` with `k = 2`), to `.leaf {q with paths := mm} idx l`; the index is `s2`.
  After the leaf's `try_allocate_in` (`TryAllocRv64Post`: the capacity, the pointer fresh or the alignment, 8-aligned)
  `leCore_of` gives `LeCore` (`MainT.ile_of` with the snapshots named), from which `ILeW` for an empty leaf or `ILfW`
  with no word copied. The call writes only its result slot and its own stack (`MainT.res_out`), so `FwK` and `PC`.

  ## Main results

  * `leCore_of`, `sPaW`
-/

import Rv64mc.Proof.MainW.SPaBase
import Rv64mc.Proof.MainT.SPa

namespace Rv64mc.Proof.MainW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode Rv64mc.Spec.Transcript
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open Rv64mc.Proof.MainB (DecodeAt spa_word spa_drop)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.TryAllocateInT (TryAllocRv64SpecT)
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Proof.MainT (Mem Fr PA MBuf RdR fw PA.next_le keepR grow_call res_out taPtr_res mbuf_ta)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **`LeCore` after the leaf's `try_allocate_in`** at label 182: `MainT.ile_of` with the snapshots named, the
    decoder's step over the path's two header words, `PC` and the paths built kept. -/
theorem leCore_of {words : List Word} {M0 Mh Mp M X : MachineState} {R R' : Reg → Word} {k j : Nat} {q : Loop}
    {mm pos : Nat} (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hal : top.toNat % 16 = 0) (hC : MCtxW env words regs m)
    (hF : Fr env ret top regs m M0 R M) (hP : PA env top M0 Mh Mp k j R M) (hPC : PC env top R M0 Mh M q k)
    (hD : DecodeAt words (.path q) pos (M.getMem (top + 18446744073709551272#64))
      (M.getMem (top + 18446744073709551280#64)))
    (hmm : q.paths = mm + 1) (hpa : mm + 1 + j = (R .x20).toNat) (hpl : q.pacc.length = j)
    (hPa : PaW env Mp (R .x8) (loQ R) q.pacc)
    (hf : env.Frame (top + 18446744073709551200#64) (InRange (top + 18446744073709551432#64) tryAllocBytes) M X)
    (hst : env.Static X) (hcode : X.code = M.code)
    (hpost : X.getMem (top + 18446744073709551432#64) = 0#64 →
      (M.getMem (M.getMem (top + 18446744073709551272#64) + 8#64)).toNat * (8#64).toNat < 2 ^ 63 ∧
      (((M.getMem (M.getMem (top + 18446744073709551272#64) + 8#64)).toNat * (8#64).toNat = 0 ∧
        X.getMem (taCapAt (top + 18446744073709551432#64)) = 0#64 ∧
        X.getMem (taPtrAt (top + 18446744073709551432#64)) = 8#64) ∨
      ((M.getMem (M.getMem (top + 18446744073709551272#64) + 8#64)).toNat * (8#64).toNat ≠ 0 ∧
        X.getMem (taCapAt (top + 18446744073709551432#64)) =
          M.getMem (M.getMem (top + 18446744073709551272#64) + 8#64) ∧
        env.Fresh M X (X.getMem (taPtrAt (top + 18446744073709551432#64)))
          ((M.getMem (M.getMem (top + 18446744073709551272#64) + 8#64)).toNat * (8#64).toNat) ∧
        (X.getMem (taPtrAt (top + 18446744073709551432#64))).toNat % 8 = 0)))
    (htag : X.getMem (top + 18446744073709551432#64) = 0#64)
    (h1 : ¬M.getMem (top + 18446744073709551280#64) = 0#64) (h2 : ¬M.getMem (top + 18446744073709551280#64) = 1#64)
    (r2 : R' .x2 = top + 18446744073709551200#64) (r8 : R' .x8 = R .x8) (r9 : R' .x9 = R .x9)
    (r20 : R' .x20 = R .x20) (r21 : R' .x21 = X.getMem (top + 18446744073709551448#64))
    (r22 : R' .x22 = M.getMem (M.getMem (top + 18446744073709551272#64) + 8#64))
    (r24 : R' .x24 = M.getMem (top + 18446744073709551272#64) + 16#64)
    (r25 : R' .x25 = M.getMem (top + 18446744073709551280#64) + 18446744073709551614#64)
    (r10 : R' .x10 = M.getMem (M.getMem (top + 18446744073709551272#64) + 8#64) <<< 3)
    (r18 : R' .x18 = M.getMem (M.getMem (top + 18446744073709551272#64)))
    (r23 : R' .x23 = X.getMem (top + 18446744073709551440#64))
    (h3 : M.getMem (M.getMem (top + 18446744073709551272#64) + 8#64) ≤
      M.getMem (top + 18446744073709551280#64) + 18446744073709551614#64) :
    LeCore words k j env ret top regs m M0 Mh Mp { q with paths := mm }
      (M.getMem (M.getMem (top + 18446744073709551272#64))).toNat (pos + 2) R' X := by
  have hlay := env.layout
  have hM := hF.2.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have ht : 416 ≤ top.toNat := by omega
  have esp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨hM1, rd⟩ := hM.call_at slots (F := 416) (by decide) hlim esp hf
    (fun a ha => by have := res_out hlim htop ha; omega)
    (fun a ha ho => hf.getMem_above (by omega) (BitVec.le_def.1 ha) ho) hcode hst
  have hG : MainT.Grow env M X := grow_call hf hnxM fun a ha => by have := res_out hlim htop ha; omega
  obtain ⟨hFr, hPA⟩ := keepR hlim hF hP hM1 (fun B hB _ => hB.trans hG) hG.1
    (fun a ha => rd a (by omega) fun ho => by have := res_out hlim htop ho; omega) (r2.trans hF.1.symm) r8 r9 r20
  have hK : FwK top M X := fun b hb => rd b (by omega) fun ho => by have := res_out hlim htop ho; omega
  have hPC' := hPC.fwk (R' := R') hK hG.1 ht (by omega) r8 r20
  obtain ⟨hn0, hnh, hnp⟩ := hP.next_le
  have hN0 := hF.2.2.2.2.2.2
  -- the decoder: the path's index and leaf length
  have hlen := hD.len_toNat
  have hl0 : 2 ≤ (M.getMem (top + 18446744073709551280#64)).toNat := by
    have a1 : (M.getMem (top + 18446744073709551280#64)).toNat ≠ 0 := fun h => h1 (BitVec.eq_of_toNat_eq
      (by simpa using h))
    have a2 : (M.getMem (top + 18446744073709551280#64)).toNat ≠ 1 := fun h => h2 (BitVec.eq_of_toNat_eq
      (by simpa using h))
    omega
  have hp0 : pos < words.length := by omega
  have hp1 : pos + 1 < words.length := by omega
  have ew0 := spa_word hD hC.1 hM (k := 0) (by omega)
  have ew1 := spa_word hD hC.1 hM (k := 1) (by omega)
  simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero, BitVec.add_zero] at ew0 ew1
  have hD2 := hD.advance (k := 2) (s' := .leaf { q with paths := mm } words[pos].toNat words[pos + 1].toNat)
    (by omega) (by rw [spa_drop hp0, spa_drop hp1]; simp only [MainDecode.step, hmm])
  rw [← ew1, ← ew0, show M.getMem (top + 18446744073709551272#64) + BitVec.ofNat 64 (8 * 2) =
    M.getMem (top + 18446744073709551272#64) + 16#64 from rfl,
    show M.getMem (top + 18446744073709551280#64) - BitVec.ofNat 64 2 =
      M.getMem (top + 18446744073709551280#64) + 18446744073709551614#64 by bv_omega, ← r22, ← r24, ← r25] at hD2
  -- the leaf's buffer
  have hpo := hpost htag
  have hb := mbuf_ta (Mp := Mp) hnp hpo
  rw [taPtr_res, ← r21] at hb
  have e440 : taCapAt (top + 18446744073709551432#64) = top + 18446744073709551440#64 := by
    simp only [taCapAt, Layouts.RawVecInner.cap]; rw [BitVec.add_assoc]; rfl
  rw [taPtr_res, e440, ← r21, ← r23, ← r22] at hpo
  simp only [show (8#64 : Word).toNat = 8 from rfl] at hpo
  have e1 : inputPtrAt (top + 18446744073709551272#64) = top + 18446744073709551272#64 := by simp [inputPtrAt]
  have e2 : inputLenAt (top + 18446744073709551272#64) = top + 18446744073709551280#64 := by
    simp only [inputLenAt, Layouts.Input.f0, Layouts.SliceE.len]; rw [BitVec.add_assoc]; rfl
  obtain ⟨-, hq0, hq8, hql⟩ := hF.2.2.1
  simp only [e1, e2] at hq0 hq8 hql
  have e24 : (R' .x24).toNat = (M.getMem (top + 18446744073709551272#64)).toNat + 16 := by
    rw [r24, toNat_add_ofNat (by omega)]
  have el : (R' .x25).toNat = (M.getMem (top + 18446744073709551280#64)).toNat - 2 := by
    rw [r25, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hnl := BitVec.le_def.1 h3
  rw [← r22, ← r25, el] at hnl
  refine ⟨⟨hFr, hPA, by rw [r22]; exact hb, by rw [e24]; omega, by rw [e24]; omega, by rw [e24, el]; omega,
    by rw [el]; exact hnl, ?_⟩, hPC', hD2, ?_, by rw [r20]; exact hpa, hpl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r10, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ← r22]; omega
  · rw [r18]; exact BitVec.eq_of_toNat_eq (by simp)
  · have e : loQ R' = loQ R := by simp only [loQ, r8, r20]
    rw [r8, e]; exact hPa
  · rcases hpo with ⟨-, ⟨h0, hc, -⟩ | ⟨-, hc, -⟩⟩
    · rw [hc]; simp only [BitVec.toNat_ofNat]; omega
    · rw [hc]
  · rcases hpo with ⟨hlt, ⟨h0, hc, -⟩ | ⟨-, hc, -⟩⟩
    · rw [hc]; simp
    · rw [hc]; omega
  · have := hG.1
    rcases hpo with ⟨-, ⟨h0, -, hp⟩ | ⟨-, -, ⟨-, hf2⟩, -⟩⟩
    · unfold Env.Live; rw [hp]; simp only [BitVec.toNat_ofNat]; omega
    · unfold Env.Live; omega
  · rcases hpo with ⟨-, ⟨h0, -, -⟩ | ⟨-, -, -, h8⟩⟩
    · left; omega
    · right; exact h8

/-- `ILeW` for an empty leaf. -/
theorem LeCore.ile0 {words : List Word} {k j : Nat} {M0 Mh Mp : MachineState} {q : Loop} {idx pos : Nat}
    {R : Reg → Word} {M : MachineState} (h : LeCore words k j env ret top regs m M0 Mh Mp q idx pos R M)
    (h22 : R .x22 = 0#64) : ILeW words k j env ret top regs m R M :=
  h.ile (by rw [h22]; exact ⟨by simpa using (R .x21).isLt, fun k hk => absurd hk (by simp)⟩)

/-- `ILfW` at the copy loop's entry, no word copied. -/
theorem LeCore.ilf0 {words : List Word} {k j : Nat} {M0 Mh Mp : MachineState} {q : Loop} {idx pos : Nat}
    {R : Reg → Word} {M : MachineState} (h : LeCore words k j env ret top regs m M0 Mh Mp q idx pos R M)
    (h22 : ¬R .x22 = 0#64) (h11 : R .x11 = R .x21 + R .x10) (h12 : R .x12 = R .x24) (h13 : R .x13 = R .x21) :
    ILfW words k j env ret top regs m R M := by
  have hn : (R .x22).toNat ≠ 0 := fun e => h22 (BitVec.eq_of_toNat_eq (by simpa using e))
  have hX := (env.next M).isLt
  have hL : (R .x21).toNat + 8 * (R .x22).toNat ≤ (env.next M).toNat := h.2.2.2.2.2.2.2.2.2.1
  have h10 : (R .x10).toNat = 8 * (R .x22).toNat := h.1.2.2.2.2.2.2.2
  refine h.ilf h22 (by rw [h11, BitVec.toNat_add, h10]; omega) (w := 0) (by omega) (by rw [h12]; omega)
    (by rw [h13]; omega) ⟨by simpa using (R .x21).isLt, fun k hk => absurd hk (by simp)⟩

/-- **`SPaW`**: from `IPaW k i`, `ILfW k i` or `ILeW k i`, or the abort. -/
theorem sPaW (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needT : Nat} (hnT : 416 + needT ≤ need)
    (hta : TryAllocRv64SpecT env p L.tryAllocateInInVerifierRv64.idx needT)
    (herr : Aborts env p L.handleError.idx 0) (hhalt : Aborts env p L.halt.idx 0) (words : List Word) :
    SPaW env words p i need := by
  intro k j Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have gLf : Goes env p i Q ret top rest regs m 386 (ILfW words k j) := houts (386, ILfW words k j) (by simp)
  have gLe : Goes env p i Q ret top rest regs m 396 (ILeW words k j) := houts (396, ILeW words k j) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  clear houts
  obtain ⟨M0, Mh, Mp, ⟨hF, hP⟩, q, hHd, ⟨pos, hD⟩, hph, hpa, hacc, hpl, hSt, hPh, hO, hPa, hQ⟩ := hI
  have hPC : PC env top R M0 Mh M q k := ⟨hHd, hph, hacc, hSt, hPh, hO, hQ⟩
  clear hHd hph hacc hSt hPh hO hQ
  obtain ⟨mm, hmm⟩ : ∃ mm, q.paths = mm + 1 := ⟨q.paths - 1, by have := hP.2.2.2.2.1; omega⟩
  have hpa' : mm + 1 + j = (R .x20).toNat := by omega
  clear hpa
  have hR : R .x2 = top + 18446744073709551200#64 := hF.1
  have hM := hF.2.1
  have e1 : inputPtrAt (top + 18446744073709551272#64) = top + 18446744073709551272#64 := by simp [inputPtrAt]
  have e2 : inputLenAt (top + 18446744073709551272#64) = top + 18446744073709551280#64 := by
    simp only [inputLenAt, Layouts.Input.f0, Layouts.SliceE.len]; rw [BitVec.add_assoc]; rfl
  obtain ⟨-, hq0, hq8, hql⟩ := hF.2.2.1
  simp only [e1, e2] at hq0 hq8 hql
  have hlay := env.layout
  have htop := hW.top_le
  have hst : env.Static M := hM.2.2.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have esp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e432 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hW' : Windows env (top + 18446744073709551200#64) M := (hW.after hM.2.1 hM.1.1).callee (by omega)
  rv_introT hR
  rv_symT hp stop [386, 396] with [hL, hlim] using [hhalt, herr, hta]
  · exact .inr (by rw [e432, esp]; omega)
  · simp only [tryAllocBytes]; omega
  · decide
  · decide
  · decide
  · decide
  · exact .inr ⟨by rw [e432]; omega, by rw [e432]; simp only [tryAllocBytes]; omega⟩
  · rw [e432]; omega
  · exact hret4_14.2.1
  · refine gLe _ _ (LeCore.ile0 (M0 := M0) (Mh := Mh) (Mp := Mp) (q := { q with paths := mm })
      (idx := (M.getMem (M.getMem (top + 18446744073709551272#64))).toNat) (pos := pos + 2) ?_ hc)
    exact leCore_of hlim htop hal hC hF hP hPC hD hmm hpa' hpl hPa hret4_14 hret4_15 hret4_18 hret4_16
      hc_4 hc_1 hc_2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hc_3
  · refine gLf _ _ (LeCore.ilf0 (M0 := M0) (Mh := Mh) (Mp := Mp) (q := { q with paths := mm })
      (idx := (M.getMem (M.getMem (top + 18446744073709551272#64))).toNat) (pos := pos + 2) ?_ hc rfl rfl rfl)
    exact leCore_of hlim htop hal hC hF hP hPC hD hmm hpa' hpl hPa hret4_14 hret4_15 hret4_18 hret4_16
      hc_4 hc_1 hc_2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hc_3

end Rv64mc.Proof.MainW

/-- info: 'Rv64mc.Proof.MainW.sPaW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.sPaW
