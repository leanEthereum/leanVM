/-
  Rv64mc.Proof.MainW.SLe

  `main`'s part `SLeW` (labels 198 to 218), functionally: `MainT.sLe`'s run, its `halt` (no word after the leaf) and
  `handle_error` stopping the run. Past the `halt`, the decoder reads the leaf's `l` words (`DecodeAt.read_leaf`:
  the leaf is `((words.drop pos).take l).map BF64.ofBitVec`, whose `toBitVec` map is the copied words) and the
  siblings' count `h` past them (`read_sibCount`), at the reader stored back (labels 204, 205). The siblings' buffer
  by `try_allocate_in` (count `h`, size `32`; `TryAllocRv64Post`: capacity, fresh after the leaf's buffer, 8-aligned
  unless empty). `leW_core` (`MainT.le_post` with the snapshots named) gives `SibCore`, from which `ISbAW` with
  `sacc = []` (`SibCore.sb`) or, with no sibling, the decoder's zero-word step `.sib q idx leaf 0 [] → .path (q.push
  idx leaf [])` and `IPsW` (`SibCore.ps`).

  ## Main definitions

  * `SibCore`

  ## Main results

  * `SibCore.ps`, `SibCore.sb`, `leW_core`, `sLeW`
-/

import Rv64mc.Proof.MainW.SPaBase
import Rv64mc.Proof.MainW.Content
import Rv64mc.Proof.MainT.SLe

namespace Rv64mc.Proof.MainW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode Rv64mc.Spec.Transcript
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open Rv64mc.Proof.MainB (DecodeAt spa_word)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.TryAllocateInT (TryAllocRv64SpecT)
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Proof.MainT (Mem Fr PA MBuf RdR fw PA.next_le keep grow_call res_out taPtr_res mbuf_ta left_toNat
  lt_of_ne' LeMem readerB_of)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **After the siblings' `try_allocate_in`**: `MainT.IPs`'s facts with the snapshots named, `PC`, the decoder in the
    siblings' loop with the count `s3` left and none read, at the reader in memory, the index, the paths built, the
    leaf's buffer holding its words, the siblings' buffer's capacity `s9`, allocated, after the leaf's. -/
def SibCore (words : List Word) (k j : Nat) (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ M0 Mh Mp q idx leaf, (Fr env ret top regs m M0 R M ∧ PA env top M0 Mh Mp k j R M ∧
    MBuf env Mp M (R .x21) (8 * (R .x22).toNat) ∧ MBuf env Mp M (R .x27) (32 * (R .x19).toNat)) ∧
    PC env top R M0 Mh M q k ∧
    DW words (.sib q idx leaf (R .x19).toNat []) (M.getMem (top + 18446744073709551272#64))
      (M.getMem (top + 18446744073709551280#64)) ∧
    R .x18 = BitVec.ofNat 64 idx ∧ q.paths + 1 + j = (R .x20).toNat ∧ q.pacc.length = j ∧
    PaW env Mp (R .x8) (loQ R) q.pacc ∧ WBufW env M (R .x21) (R .x23) (R .x22) (leaf.map BF64.toBitVec) ∧
    (R .x19).toNat ≤ (R .x25).toNat ∧ (R .x25).toNat < 2 ^ 63 ∧ env.Live M (R .x27) (32 * (R .x19).toNat) ∧
    ((R .x22).toNat = 0 ∨ (R .x19).toNat = 0 ∨ (R .x21).toNat + 8 * (R .x22).toNat ≤ (R .x27).toNat)

section SibCore

variable {words : List Word} {k j : Nat} {R : Reg → Word} {M : MachineState}

/-- **No sibling**: `IPsW`, the decoder's step to the paths' loop with the path pushed. -/
theorem SibCore.ps (h : SibCore words k j env ret top regs m R M) (h19 : R .x19 = 0#64) :
    IPsW words k j env ret top regs m R M := by
  obtain ⟨M0, Mh, Mp, q, idx, leaf, hT, ⟨hHd, hph, hacc, hSt, hPh, hO, hQ⟩, hD, h18, hpa, hpl, hPa, hW, h1, h2, h3,
    -⟩ := h
  have e : (R .x19).toNat = 0 := by rw [h19]; rfl
  rw [e] at hD
  exact ⟨M0, Mh, Mp, hT, q.push idx leaf [], { leafIndex := idx, leaf := leaf, path := [] }, hHd, sib0 hD, hph,
    hpa, hacc, hSt, hPh, hO, hQ, ⟨q.pacc, rfl, hpl, hPa⟩, h18, hW,
    ⟨fun k hk => absurd hk (by simp), e.symm, h1, h2, h3⟩⟩

/-- **Siblings**: `ISbAW` with none read, the counter `s8` and the destination `s10` set. -/
theorem SibCore.sb (h : SibCore words k j env ret top regs m R M) (h19 : ¬R .x19 = 0#64) (h24 : R .x24 = R .x19)
    (h26 : R .x26 = R .x27) : ISbAW words k j env ret top regs m R M := by
  obtain ⟨M0, Mh, Mp, q, idx, leaf, ⟨hF, hP, hB1, hB2⟩, ⟨hHd, hph, hacc, hSt, hPh, hO, hQ⟩, hD, h18, hpa, hpl, hPa,
    hW, h1, h2, h3, h4⟩ := h
  exact ⟨(R .x19).toNat, M0, Mh, Mp, ⟨hF, hP, hB1, hB2, by rw [h24], by rw [h24]; exact h19, Nat.le_refl _,
    by rw [h26]⟩, q, idx, leaf, [], hHd, hD, h18, hph, hpa, hacc, hpl, hSt, hPh, hO, hPa, hQ, hW,
    fun k hk => absurd hk (by simp), by simp, h1, h2, h3, h4⟩

end SibCore

/-- **`SibCore` after the siblings' `try_allocate_in`** at label 211: `MainT.le_post` with the snapshots named, the
    decoder over the leaf's words and the siblings' count. -/
theorem leW_core {words : List Word} {k j : Nat} {R R' : Reg → Word} {M X : MachineState} {s : Word}
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hal : top.toNat % 16 = 0) (hC : MCtxW env words regs m) (h : ILeW words k j env ret top regs m R M)
    (hc1 : ¬R .x25 = R .x22)
    (hf : env.Frame (top + 18446744073709551200#64) (InRange (top + 18446744073709551432#64) tryAllocBytes)
      (LeMem top R M) X)
    (hst : env.Static X) (hcode : X.code = (LeMem top R M).code)
    (hpost : X.getMem (top + 18446744073709551432#64) = 0#64 →
      s.toNat * (32#64).toNat < 2 ^ 63 ∧
      ((s.toNat * (32#64).toNat = 0 ∧ X.getMem (taCapAt (top + 18446744073709551432#64)) = 0#64 ∧
        X.getMem (taPtrAt (top + 18446744073709551432#64)) = 1#64) ∨
      (s.toNat * (32#64).toNat ≠ 0 ∧ X.getMem (taCapAt (top + 18446744073709551432#64)) = s ∧
        env.Fresh (LeMem top R M) X (X.getMem (taPtrAt (top + 18446744073709551432#64))) (s.toNat * (32#64).toNat) ∧
        (X.getMem (taPtrAt (top + 18446744073709551432#64))).toNat % 8 = 0)))
    (htag : X.getMem (top + 18446744073709551432#64) = 0#64)
    (r2 : R' .x2 = top + 18446744073709551200#64) (r8 : R' .x8 = R .x8) (r9 : R' .x9 = R .x9)
    (r20 : R' .x20 = R .x20) (r21 : R' .x21 = R .x21) (r22 : R' .x22 = R .x22) (r19 : R' .x19 = s)
    (r27 : R' .x27 = X.getMem (top + 18446744073709551448#64)) (r18 : R' .x18 = R .x18) (r23 : R' .x23 = R .x23)
    (r25 : R' .x25 = X.getMem (top + 18446744073709551440#64)) (hs : s = M.getMem (R .x24 + R .x10)) :
    SibCore words k j env ret top regs m R' X := by
  obtain ⟨M0, Mh, Mp, ⟨hF, hP, hB, hRd⟩, q, idx, pos, hHd, hD, h18, hph, hpa, hacc, hpl, hSt, hPh, hO, hPa, hQ,
    hWB⟩ := h
  obtain ⟨hRd0, hRd8, hRdl, hRd22, hRd10⟩ := hRd
  have hlt := lt_of_ne' hRd22 hc1
  have hlay := env.layout
  have hM := hF.2.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have ht : 416 ≤ top.toNat := by omega
  have e272 : (top + 18446744073709551272#64).toNat = top.toNat - 344 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e280 : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have esp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have eq : (R .x24 + R .x10 + 8#64).toNat = (R .x24).toNat + 8 * (R .x22).toNat + 8 := by
    rw [toNat_add_ofNat (by rw [BitVec.toNat_add, hRd10]; omega), BitVec.toNat_add, hRd10]; omega
  have el := left_toNat (R .x25) (R .x22) hlt
  obtain ⟨hM1, hn1⟩ := hM.slot slots (F := 416) (a := top + 18446744073709551272#64)
    (v := R .x24 + R .x10 + 8#64) hlim (by omega) (by omega)
  obtain ⟨hM2, hn2⟩ := hM1.slot slots (F := 416) (a := top + 18446744073709551280#64)
    (v := R .x25 + (R .x22 ^^^ 18446744073709551615#64)) hlim (by omega) (by omega)
  have hnS : env.next (LeMem top R M) = env.next M := hn2.trans hn1
  obtain ⟨hMX, rd⟩ := hM2.call_at slots (F := 416) (by decide) hlim esp hf
    (fun a ha => by have := res_out hlim htop ha; omega)
    (fun a ha ho => hf.getMem_above (by omega) (BitVec.le_def.1 ha) ho) hcode hst
  have hG : MainT.Grow env M X := by
    refine MainT.Grow.trans ?_ (grow_call hf (by rw [hnS]; exact hnxM)
      fun a ha => by have := res_out hlim htop ha; omega)
    exact ((MainT.Grow.refl M).setMem_stack hnxM (by omega)).setMem_stack hnxM (by omega)
  have hne : top + 18446744073709551280#64 ≠ top + 18446744073709551272#64 := Tactic.ne_of_toNat (by omega)
  have g272 : X.getMem (top + 18446744073709551272#64) = R .x24 + R .x10 + 8#64 := by
    rw [rd _ (by omega) fun ho => by have := res_out hlim htop ho; omega,
      MachineState.getMem_setMem_ne hne.symm, MachineState.getMem_setMem_eq]
  have g280 : X.getMem (top + 18446744073709551280#64) = R .x25 + (R .x22 ^^^ 18446744073709551615#64) := by
    rw [rd _ (by omega) fun ho => by have := res_out hlim htop ho; omega, MachineState.getMem_setMem_eq]
  have hRB : Runtime.InputDigestT.ReaderB env (top + 18446744073709551272#64) X :=
    readerB_of (q := R .x24 + R .x10 + 8#64) (l := R .x25 + (R .x22 ^^^ 18446744073709551615#64))
      (by omega) (by omega) (by omega) g272
      (by rw [show top + 18446744073709551272#64 + 8#64 = top + 18446744073709551280#64 by
        rw [BitVec.add_assoc]; rfl]; exact g280)
      (by omega) (by omega) (by rw [el]; omega)
      (by have := hF.2.2.2.2.2.2; have := hF.2.2.2.2.1.1; omega)
  have hk : ∀ a : Word, (top.toNat - 400 ≤ a.toNat ∧ a.toNat < top.toNat - 344) ∨
      (top.toNat - 328 ≤ a.toNat ∧ a.toNat < top.toNat - 264) → X.getMem a = M.getMem a := fun a ha => by
    rw [rd a (by omega) fun ho => by have := res_out hlim htop ho; omega,
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  have hK : FwK top M X := fun a ha => by
    rw [rd a (by omega) fun ho => by have := res_out hlim htop ho; omega,
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  obtain ⟨hFr, hPA⟩ := keep hlim hF hP hMX hRB (fun B hB _ => hB.trans hG) hG.1 hk (r2.trans hF.1.symm) r8 r9 r20
  obtain ⟨hn0, hnh, hnp⟩ := hP.next_le
  have hN0 := hF.2.2.2.2.2.2
  have hb := mbuf_ta (Mp := Mp) (by rw [hnS]; exact hnp) (hpost htag)
  rw [taPtr_res, ← r27, ← r19] at hb
  have hPC := (show PC env top R M0 Mh M q k from ⟨hHd, hph, hacc, hSt, hPh, hO, hQ⟩).fwk (R' := R') hK hG.1 ht
    (by omega) r8 r20
  -- the decoder: the leaf's words, then the siblings' count
  have hlen := hD.len_toNat
  have hD1 := hD.read_leaf (by omega)
  have hpl' : pos + (R .x22).toNat < words.length := by omega
  have ew := spa_word hD hC.1 hM hpl'
  have e10 : R .x10 = BitVec.ofNat 64 (8 * (R .x22).toNat) := BitVec.eq_of_toNat_eq (by
    rw [hRd10, BitVec.toNat_ofNat]; omega)
  rw [← e10] at ew hD1
  have hD2 := hD1.read_sibCount hpl'
  rw [← ew] at hD2
  have eL : R .x25 - BitVec.ofNat 64 (R .x22).toNat - 1#64 = R .x25 + (R .x22 ^^^ 18446744073709551615#64) :=
    BitVec.eq_of_toNat_eq (by rw [hD2.len_toNat, left_toNat _ _ hlt, hlen]; omega)
  rw [eL] at hD2
  -- the siblings' buffer
  have e440 : taCapAt (top + 18446744073709551432#64) = top + 18446744073709551440#64 := by
    simp only [taCapAt, Layouts.RawVecInner.cap]; rw [BitVec.add_assoc]; rfl
  have hpo := hpost htag
  rw [taPtr_res, e440, ← r27, ← r25, ← r19] at hpo
  simp only [show (32#64 : Word).toNat = 32 from rfl] at hpo
  have hnL : (env.next (LeMem top R M)).toNat = (env.next M).toNat := by rw [hnS]
  refine ⟨M0, Mh, Mp, q, idx, ((words.drop pos).take (R .x22).toNat).map BF64.ofBitVec,
    ⟨hFr, hPA, by rw [r21, r22]; exact hB.grow hG.1, hb⟩, hPC,
    ⟨pos + (R .x22).toNat + 1, by rw [g272, g280, r19, hs]; exact hD2⟩, by rw [r18]; exact h18,
    by rw [r20]; exact hpa, hpl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : loQ R' = loQ R := by simp only [loQ, r8, r20]
    rw [r8, e]; exact hPa
  · rw [r21, r22, r23, List.map_map]
    simp only [Function.comp_def, BF64.toBitVec_ofBitVec, List.map_id']
    exact hWB.grow hG
  · rcases hpo with ⟨-, ⟨h0, hc, -⟩ | ⟨-, hc, -⟩⟩
    · rw [hc]; simp only [BitVec.toNat_ofNat]; omega
    · rw [hc]
  · rcases hpo with ⟨hlt', ⟨h0, hc, -⟩ | ⟨-, hc, -⟩⟩
    · rw [hc]; simp
    · rw [hc]; omega
  · have := hG.1
    rcases hpo with ⟨-, ⟨h0, -, hp⟩ | ⟨-, -, ⟨-, hf2⟩, -⟩⟩
    · unfold Env.Live; rw [hp]; simp only [BitVec.toNat_ofNat]; omega
    · unfold Env.Live; omega
  · rw [r21, r22]
    rcases hpo with ⟨-, ⟨h0, -, -⟩ | ⟨-, -, ⟨hf1, -⟩, -⟩⟩
    · right; left; omega
    · rcases hB with hB | ⟨-, hB, -⟩
      · left; omega
      · right; right; omega

/-- **`SLeW`**: from `ILeW k i`, `ISbAW k i` or `IPsW k i`, or the abort. -/
theorem sLeW (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needT : Nat} (hnT : 416 + needT ≤ need)
    (hta : TryAllocRv64SpecT env p L.tryAllocateInInVerifierRv64.idx needT)
    (herr : Aborts env p L.handleError.idx 0) (hhalt : Aborts env p L.halt.idx 0) (words : List Word) :
    SLeW env words p i need := by
  intro k j Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have gSb : Goes env p i Q ret top rest regs m 438 (ISbAW words k j) := houts (438, ISbAW words k j) (by simp)
  have gPs : Goes env p i Q ret top rest regs m 308 (IPsW words k j) := houts (308, IPsW words k j) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  clear houts
  have hI0 := hI
  obtain ⟨M0, Mh, Mp, ⟨hF, hP, hB, hRd⟩, -⟩ := hI
  have hR : R .x2 = top + 18446744073709551200#64 := hF.1
  have hM := hF.2.1
  have hlay := env.layout
  have htop := hW.top_le
  have hst : env.Static M := hM.2.2.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  obtain ⟨hRd0, hRd8, hRdl, hRd22, hRd10⟩ := hRd
  have esp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e432 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hW' : Windows env (top + 18446744073709551200#64) M := (hW.after hM.2.1 hM.1.1).callee (by omega)
  clear hF hP hB
  rv_introT hR
  rv_symT hp stop [438, 308] with [hL, hlim] using [hhalt, herr, hta]
  all_goals
    have hlt : (R .x22).toNat < (R .x25).toNat := by
      first | exact lt_of_ne' hRd22 hc | exact lt_of_ne' hRd22 hc_1
    have e : (R .x24 + R .x10).toNat = (R .x24).toNat + 8 * (R .x22).toNat := by
      rw [BitVec.toNat_add, hRd10]; omega
  · rw [inWindow_iff, e]; omega
  · rw [e]; omega
  · exact .inr (by rw [e432, esp]; omega)
  · simp only [tryAllocBytes]; omega
  · decide
  · decide
  · decide
  · decide
  · exact .inr ⟨by rw [e432]; omega, by rw [e432]; simp only [tryAllocBytes]; omega⟩
  · rw [e432]; omega
  · exact hret2_14.2.1
  · refine gPs _ _ (SibCore.ps ?_ hc)
    exact leW_core hlim htop hal hC hI0 hc_1 hret2_14 hret2_15 hret2_18 hret2_16 hc_2
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · refine gSb _ _ (SibCore.sb ?_ hc rfl rfl)
    exact leW_core hlim htop hal hC hI0 hc_1 hret2_14 hret2_15 hret2_18 hret2_16 hc_2
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

end Rv64mc.Proof.MainW

/-- info: 'Rv64mc.Proof.MainW.sLeW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.sLeW
