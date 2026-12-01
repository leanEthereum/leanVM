/-
  Rv64mc.Proof.MainB.SPa

  `main`'s part `SPaB` with no abort (labels 168 to 192): at the path loop's head with a path left (`q.paths = mm + 1`
  from `q.paths + i = n` and `i < n`), the decoder's next step is the path's two header words (`idx`, then the leaf's
  length `l`), and on an input that decodes there are at least `3` words left (`Tracks.path_le`) and `l` at most the
  words left after the header (`Tracks.leaf_le`): the three `halt` branches (labels 169, 171, 175) are refuted. The
  leaf's buffer (`l` words of `8` bytes) by `try_allocate_in`'s no-abort contract (`TaW`): it fits, as `NEXT + 64`
  (words left) is at most `Tb + owe` and `owe` at most `24` a word left (`Tracks.owe_le`); its `Err` (label 269) is
  refuted by the tag `0`. Then `ILeB` (`ileB_of`, as `MainT.ile_of` with the same `M0`) for an empty leaf or `ILfB`,
  the decoder at the leaf with the reader in registers, its budget paid by the two words read.

  ## Main results

  * `ileB_of`, `ilfB_of`, `sPaB`
-/

import Rv64mc.Proof.MainB.SPaBase
import Rv64mc.Proof.MainT.SPa

namespace Rv64mc.Proof.MainB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Proof.MainT (Mem Fr PA PA.next_le keepR grow_call res_out taPtr_res mbuf_ta fw)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **`ILeB` after the leaf's `try_allocate_in`** at label 182, as `MainT.ile_of` with the same `M0`, the decoder
    at the leaf given. -/
theorem ileB_of {words : List Word} {M0 Mh Mp M X : MachineState} {R R' : Reg → Word} {k j : Nat} {q : Loop}
    {idx : Nat} (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hF : Fr env ret top regs m M0 R M) (hP : PA env top M0 Mh Mp k j R M)
    (hBc : BcW env M0 (top + 18446744073709551288#64))
    (hDB : DB env words (.leaf q idx (M.getMem (M.getMem (top + 18446744073709551272#64) + 8#64)).toNat)
      (M.getMem (top + 18446744073709551272#64) + 16#64)
      (M.getMem (top + 18446744073709551280#64) + 18446744073709551614#64) X)
    (hph : q.phases + 1 + k = (M.getMem (top + 18446744073709551240#64)).toNat)
    (hpa : q.paths + 1 + j = (R .x20).toNat)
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
    (h3 : M.getMem (M.getMem (top + 18446744073709551272#64) + 8#64) ≤
      M.getMem (top + 18446744073709551280#64) + 18446744073709551614#64)
    (r2 : R' .x2 = top + 18446744073709551200#64) (r8 : R' .x8 = R .x8) (r9 : R' .x9 = R .x9)
    (r20 : R' .x20 = R .x20) (r21 : R' .x21 = X.getMem (top + 18446744073709551448#64))
    (r22 : R' .x22 = M.getMem (M.getMem (top + 18446744073709551272#64) + 8#64))
    (r24 : R' .x24 = M.getMem (top + 18446744073709551272#64) + 16#64)
    (r25 : R' .x25 = M.getMem (top + 18446744073709551280#64) + 18446744073709551614#64)
    (r10 : R' .x10 = M.getMem (M.getMem (top + 18446744073709551272#64) + 8#64) <<< 3) :
    ILeB words k j env ret top regs m R' X := by
  have hlay := env.layout
  have hM := hF.2.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have esp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨hM1, rd⟩ := hM.call_at slots (F := 416) (by decide) hlim esp hf
    (fun a ha => by have := res_out hlim htop ha; omega)
    (fun a ha ho => hf.getMem_above (by omega) (BitVec.le_def.1 ha) ho) hcode hst
  have hG : MainT.Grow env M X := grow_call hf hnxM fun a ha => by have := res_out hlim htop ha; omega
  obtain ⟨hFr, hPA⟩ := keepR hlim hF hP hM1 (fun B hB _ => hB.trans hG) hG.1
    (fun a ha => rd a (by omega) fun ho => by have := res_out hlim htop ho; omega) (r2.trans hF.1.symm) r8 r9 r20
  have g240 : X.getMem (top + 18446744073709551240#64) = M.getMem (top + 18446744073709551240#64) := by
    have e := fw (top := top) (c := 18446744073709551240) (by omega) (by omega) (by omega)
    exact rd _ (by omega) fun ho => by have := res_out hlim htop ho; omega
  obtain ⟨hn0, hnh, hnp⟩ := hP.next_le
  have e1 : inputPtrAt (top + 18446744073709551272#64) = top + 18446744073709551272#64 := by simp [inputPtrAt]
  have e2 : inputLenAt (top + 18446744073709551272#64) = top + 18446744073709551280#64 := by
    simp only [inputLenAt, Layouts.Input.f0, Layouts.SliceE.len]; rw [BitVec.add_assoc]; rfl
  obtain ⟨-, hq0, hq8, hql⟩ := hF.2.2.1
  simp only [e1, e2] at hq0 hq8 hql
  rw [← r22, ← r24, ← r25] at hDB
  generalize M.getMem (top + 18446744073709551272#64) = a at hq0 hq8 hql r24 r22 h3 hpost r10
  generalize M.getMem (top + 18446744073709551280#64) = l at hql h1 h2 h3 r25
  generalize M.getMem (a + 8#64) = n at hpost h3 r22 r10
  have hl1 : l ≠ 0#64 := h1
  have hl0 : 2 ≤ l.toNat := by
    have a1 : l.toNat ≠ 0 := fun h => hl1 (BitVec.eq_of_toNat_eq (by simpa using h))
    have a2 : l.toNat ≠ 1 := fun h => h2 (BitVec.eq_of_toNat_eq (by simpa using h))
    omega
  have el : (l + 18446744073709551614#64).toNat = l.toNat - 2 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hnl : n.toNat ≤ l.toNat - 2 := by rw [← el]; exact BitVec.le_def.1 h3
  have hb := mbuf_ta (Mp := Mp) hnp (hpost htag)
  rw [taPtr_res, ← r21] at hb
  refine ⟨M0, Mh, Mp, ⟨hFr, hPA, by rw [r22]; exact hb, ?_, ?_, ?_, ?_, ?_⟩, hBc, q, idx, hDB,
    by rw [g240]; exact hph, by rw [r20]; exact hpa⟩
  · rw [r24, toNat_add_ofNat (by omega)]; omega
  · rw [r24, toNat_add_ofNat (by omega)]; omega
  · rw [r24, r25, toNat_add_ofNat (by omega), el]; omega
  · rw [r22, r25, el]; exact hnl
  · rw [r10, r22, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

/-- **`ILfB` at the copy loop's entry** from `ILeB` with the leaf not empty. -/
theorem ilfB_of {words : List Word} {k j : Nat} {R : Reg → Word} {M : MachineState}
    (h : ILeB words k j env ret top regs m R M) (h22 : ¬R .x22 = 0#64) (h11 : R .x11 = R .x21 + R .x10)
    (h12 : R .x12 = R .x24) (h13 : R .x13 = R .x21) : ILfB words k j env ret top regs m R M := by
  obtain ⟨M0, Mh, Mp, ⟨hF, hP, hB, hRd⟩, hBc, hD⟩ := h
  have hn : (R .x22).toNat ≠ 0 := fun h => h22 (BitVec.eq_of_toNat_eq (by simpa using h))
  have hB' := hB
  rcases hB' with hB' | ⟨-, hB2, -⟩
  · omega
  have hX := (env.next M).isLt
  refine ⟨M0, Mh, Mp, ⟨hF, hP, hB, hRd, h22, ?_, 0, by omega, by rw [h12]; omega, by rw [h13]; omega⟩, hBc, hD⟩
  rw [h11, BitVec.toNat_add, hRd.2.2.2.2]; omega

/-- **`SPaB`**: from `IPaB k i`, `ILfB k i` or `ILeB k i`; the aborts refuted. -/
theorem sPaB (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA : Nat} (hnA : 416 + needA ≤ need) (hta : TaW env p L.tryAllocateInInVerifierRv64.idx needA)
    (words : List Word) : SPaB env words p i need := by
  intro k j Q ret top rest regs m hstk hal hW h2 hC houts R M hI
  have gLf : Goes env p i Q ret top rest regs m 386 (ILfB words k j) := houts (386, ILfB words k j) (by simp)
  have gLe : Goes env p i Q ret top rest regs m 396 (ILeB words k j) := houts (396, ILeB words k j) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  clear houts
  obtain ⟨M0, Mh, Mp, ⟨hF, hP⟩, hBc, q, ⟨pos, hD, hbud⟩, hph, hpa⟩ := hI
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
  have hE : env.heapEnd.toNat = 0x78000000 := by rw [hC.2.2.2]; rfl
  have esp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e432 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hW' : Windows env (top + 18446744073709551200#64) M := (hW.after hM.2.1 hM.1.1).callee (by omega)
  -- the decoder: two header words, then a leaf of at most the words left
  have hdec := hC.2.2.1
  have hj : j < (R .x20).toNat := hP.2.2.2.2.1
  obtain ⟨mm, hmm⟩ : ∃ mm, q.paths = mm + 1 := ⟨q.paths - 1, by omega⟩
  have htr := hD.2.2.2.2
  have hpl := Tracks.path_le htr hdec
  have howe := Tracks.owe_le htr hdec
  rw [List.length_drop] at hpl howe
  have hlen := hD.len_toNat
  have h0 : pos < words.length := by omega
  have h1 : pos + 1 < words.length := by omega
  have ew0 := spa_word hD hC.1 hM (k := 0) (by omega)
  have ew1 := spa_word hD hC.1 hM (k := 1) (by omega)
  simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero, BitVec.add_zero] at ew0 ew1
  have hD2 := hD.advance (k := 2) (s' := .leaf { q with paths := mm } words[pos].toNat words[pos + 1].toNat)
    (by omega) (by rw [spa_drop h0, spa_drop h1]; simp only [MainDecode.step, hmm])
  have hll := Tracks.leaf_le hD2.2.2.2.2 hdec
  rw [List.length_drop] at hll
  have hwl := hC.2.1
  unfold maxInputWords at hwl
  rw [← ew1] at hD2 hll
  rw [← ew0] at hD2
  rw [show M.getMem (top + 18446744073709551272#64) + BitVec.ofNat 64 (8 * 2) =
    M.getMem (top + 18446744073709551272#64) + 16#64 from rfl,
    show M.getMem (top + 18446744073709551280#64) - BitVec.ofNat 64 2 =
      M.getMem (top + 18446744073709551280#64) + 18446744073709551614#64 by bv_omega] at hD2
  simp only [owe, hmm] at hbud howe
  have hTb := Tb_val
  have hcode : M.code = m.code := hM.2.1
  clear hC hdec htr hD
  rv_introT hR
  rv_symT hp stop [386, 396, 538, 546, 554] with [hL, hlim] using [hta]
  · exfalso; have := congrArg BitVec.toNat hc; rw [hlen] at this; simp at this; omega
  · exfalso; have := congrArg BitVec.toNat hc; rw [hlen] at this; simp at this; omega
  · exfalso
    have hc' := BitVec.lt_def.1 hc
    rw [BitVec.toNat_add, hlen] at hc'
    simp only [BitVec.toNat_ofNat] at hc'
    omega
  · exact .inr (by rw [e432, esp]; omega)
  · simp only [tryAllocBytes]; omega
  · decide
  · decide
  · decide
  · decide
  · exact .inr ⟨by rw [e432]; omega, by rw [e432]; simp only [tryAllocBytes]; omega⟩
  · rw [e432]; omega
  · simp only [BitVec.toNat_ofNat]; omega
  · unfold Runtime.TryAllocateInB.taBudgetRv64
    rw [Tactic.rf_set_x1, Tactic.rf_get_x11, Tactic.rf_get_x13, show (8#64 : Word).toNat = 8 from rfl]
    omega
  · exact absurd hret1_18 hc
  all_goals
    unfold Runtime.TryAllocateInB.taBudgetRv64 at hret1_19
    rw [Tactic.rf_set_x1, Tactic.rf_get_x11, Tactic.rf_get_x13, show (8#64 : Word).toNat = 8 from rfl]
      at hret1_19
  · exact gLe _ _ (ileB_of (words := words) (q := { q with paths := mm })
      (idx := (M.getMem (M.getMem (top + 18446744073709551272#64))).toNat) hlim htop hF hP hBc
      ⟨pos + 2, hD2, by simp only [owe]; omega⟩ hph (by show mm + 1 + j = _; omega) hret1_14 hret1_15 hret1_20
      hret1_16 hret1_18 hc_1 hc_2 hc_3 rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  · exact gLf _ _ (ilfB_of (ileB_of (words := words) (q := { q with paths := mm })
      (idx := (M.getMem (M.getMem (top + 18446744073709551272#64))).toNat) hlim htop hF hP hBc
      ⟨pos + 2, hD2, by simp only [owe]; omega⟩ hph (by show mm + 1 + j = _; omega) hret1_14 hret1_15 hret1_20
      hret1_16 hret1_18 hc_1 hc_2 hc_3 rfl rfl rfl rfl rfl rfl rfl rfl rfl) hc rfl rfl rfl)

end Rv64mc.Proof.MainB

/-- info: 'Rv64mc.Proof.MainB.sPaB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.sPaB
