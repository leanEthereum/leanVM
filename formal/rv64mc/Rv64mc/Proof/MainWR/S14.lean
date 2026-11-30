/-
  Rv64mc.Proof.MainWR.S14

  `main`'s combined part `S14WR` (labels 14 to 28): `MainB.s14B`'s run (both `halt`s refuted, `Bytecode::new` by its
  two contracts joined, `MainB.newBF`), cut at label 25 (`I25WR`), each end cut closing the `MainW` half as
  `MainW.s14W` does (the decoder with the bytecode's words explicit, `Bytecode::new`'s result on them) and the `MainB`
  half as `MainB.s14B` does.

  ## Main definitions

  * `I25WR`

  ## Main results

  * `s14aWR`, `s14bWR`, `s14WR`
-/

import Rv64mc.Proof.MainWR.Defs
import Rv64mc.Proof.MainW.S14

namespace Rv64mc.Proof.MainWR

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Proof.MainT (Mem sp I25 readerB_of newPre)
open Rv64mc.Proof.MainB (DecodeAt MPartB I14B I25B NewB NewF input_kept newBF s14_dec s14_abort0 s14_abort1
  s14_newPre s14_bud s14_bcw)
open Rv64mc.Proof.MainW (I25W s14_decW ws_eq toBitVec_map_ofBitVec)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

/-- Label 25 (pc 50) for both halves. -/
abbrev I25WR (words : List Word) : Inv := cj (I25W words) (I25B words)

/-- **`S14WR` to label 25**: the input's first word, its check, the reader's stores; both `halt`s refuted. -/
theorem s14aWR (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 416 ≤ need) (words : List Word) :
    MPartB env words p i need 28 (I14B words) [(50, I25WR words)] := by
  intro Q ret top rest regs m hstk hal hW h2 hC houts R M hI
  have g25 : Goes env p i Q ret top rest regs m 50 (I25WR words) := houts (50, I25WR words) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨hpre, hwl, hd, hend⟩ := hC
  obtain ⟨⟨hR, hR10, hM⟩, hNx⟩ := hI
  have hRR : R .x2 = top + 18446744073709551200#64 ∧ R .x10 = regs .x10 := ⟨hR, hR10⟩
  clear hR hR10 houts
  have hlay := env.layout
  have htop := hW.top_le
  have hst : env.Static M := hM.2.2.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have hW' : Windows env (top + 18446744073709551200#64) M :=
    (hW.after hM.2.1 hM.1.1).callee (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have hkept := input_kept hpre hM
  have hD0 := DecodeAt.start hpre
  obtain ⟨h10, hcap, -, hnx⟩ := hpre
  have hcap' : words.length ≤ 2 ^ 25 := hcap
  rv_introT hRR
  rv_symT hp stop [50, 554] with [hlim]
  · exact absurd (s14_abort0 hD0 hc) hd
  all_goals
    have hL0 : 0 < words.length := Nat.pos_of_ne_zero fun h0 => hc_1 (by rw [h10, h0])
    have hw0 : M.getMem 268435456#64 = words[0] := by simpa [inputBase] using hkept 0 hL0
  · exact absurd (s14_abort1 hD0 h10 hcap' hL0 hw0 (BitVec.lt_def.1 hc)) hd
  have hLe : (regs .x10 + 18446744073709551615#64).toNat = words.length - 1 := by
    rw [h10, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hn : (M.getMem 268435456#64).toNat ≤ words.length - 1 := by rw [← hLe]; exact BitVec.le_def.1 hc
  obtain ⟨bc, hD⟩ := s14_dec hD0 h10 hcap' hL0 hw0 hn
  have hDW := s14_decW hD0 h10 hcap' hL0 hw0 hn
  have e272 : (top + 18446744073709551272#64).toNat = top.toNat - 344 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e280 : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e8 : top + 18446744073709551272#64 + 8#64 = top + 18446744073709551280#64 := by rw [BitVec.add_assoc]; rfl
  have hne : top + 18446744073709551280#64 ≠ top + 18446744073709551272#64 := Tactic.ne_of_toNat (by omega)
  obtain ⟨hM1, hn1⟩ := hM.slot slots (F := 416) (a := top + 18446744073709551272#64)
    (v := M.getMem 268435456#64 <<< 3 + 268435464#64) hlim (by omega) (by omega)
  obtain ⟨hM2, hn2⟩ := hM1.slot slots (F := 416) (a := top + 18446744073709551280#64)
    (v := regs .x10 + 18446744073709551615#64 - M.getMem 268435456#64) hlim (by omega) (by omega)
  have hq : (M.getMem 268435456#64 <<< 3 + 268435464#64).toNat = (M.getMem 268435456#64).toNat * 8 + 268435464 := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
  have hl : (regs .x10 + 18446744073709551615#64 - M.getMem 268435456#64).toNat =
      words.length - 1 - (M.getMem 268435456#64).toNat := by
    rw [BitVec.toNat_sub, hLe]; omega
  have hnm : (env.next m).toNat = 0x20000000 := by rw [hnx]; rfl
  have hnM := hM.1.1
  have r1 : ((M.setMem (top + 18446744073709551272#64) (M.getMem 268435456#64 <<< 3 + 268435464#64)).setMem
      (top + 18446744073709551280#64) (regs .x10 + 18446744073709551615#64 - M.getMem 268435456#64)).getMem
      (top + 18446744073709551272#64) = M.getMem 268435456#64 <<< 3 + 268435464#64 := by
    rw [MachineState.getMem_setMem_ne hne.symm, MachineState.getMem_setMem_eq]
  have r2 : ((M.setMem (top + 18446744073709551272#64) (M.getMem 268435456#64 <<< 3 + 268435464#64)).setMem
      (top + 18446744073709551280#64) (regs .x10 + 18446744073709551615#64 - M.getMem 268435456#64)).getMem
      (top + 18446744073709551280#64) = regs .x10 + 18446744073709551615#64 - M.getMem 268435456#64 :=
    MachineState.getMem_setMem_eq
  refine g25 _ _ ⟨⟨⟨rfl, rfl, by rw [Tactic.rf_get_x12]; omega, hM2, readerB_of (by omega) (by omega) (by omega)
    (by rw [r1]) (by rw [e8, r2]) (by omega) (by omega) (by omega) (by rw [hend]; decide),
    by rw [hn2, hn1]; omega⟩, ?_, ?_⟩, ⟨rfl, rfl, by rw [Tactic.rf_get_x12]; omega, hM2, readerB_of (by omega)
    (by omega) (by omega) (by rw [r1]) (by rw [e8, r2]) (by omega) (by omega) (by omega) (by rw [hend]; decide),
    by rw [hn2, hn1]; omega⟩, by rw [hn2, hn1, hNx], ?_, bc, _, by rw [r1, r2]; exact hD⟩
  · rw [Tactic.rf_get_x12]; omega
  · rw [Tactic.rf_get_x12, r1, r2]; exact ⟨_, hDW⟩
  · rw [Tactic.rf_get_x12]
    have := hwl; unfold maxInputWords at this; omega

/-- **`S14WR` from label 25**: `Bytecode::new` with no abort and functionally, then `I28WR`. -/
theorem s14bWR (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needF : Nat} (hnN : 416 + needN ≤ need) (hnF : 416 + needF ≤ need)
    (hnb : NewB env p L.new.idx needN) (hnf : NewF env p L.new.idx needF) (words : List Word) :
    MPartB env words p i need 50 (I25WR words) [(56, I28WR words)] := by
  intro Q ret top rest regs m hstk hal hW h2 hC houts R M hI
  have g28 : Goes env p i Q ret top rest regs m 56 (I28WR words) := houts (56, I28WR words) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hnew' := newBF hnb hnf (Nat.le_max_left needN needF) (Nat.le_max_right needN needF)
  have hnX : 416 + max needN needF ≤ need := by
    rcases Nat.le_total needN needF with h | h
    · rw [Nat.max_eq_right h]; exact hnF
    · rw [Nat.max_eq_left h]; exact hnN
  generalize max needN needF = X at hnew' hnX
  obtain ⟨hnx0, hwl, -, hend⟩ := hC
  obtain ⟨⟨-, hlenW, posW, hDW⟩, ⟨hR, h11, h12, hM, hRB, hnx⟩, hNx, h12b, bc, pos, hD⟩ := hI
  have hkept := input_kept hnx0 hM
  have hRR : R .x2 = top + 18446744073709551200#64 ∧ R .x11 = 268435464#64 := ⟨hR, h11⟩
  clear hR h11 houts hnb hnf
  have hlay := env.layout
  have htop := hW.top_le
  have hst : env.Static M := hM.2.2.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have esp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hW' : Windows env (top + 18446744073709551200#64) M := (hW.after hM.2.1 hM.1.1).callee (by omega)
  have hNM : (env.next M).toNat = 0x20000000 := by rw [hNx, hnx0.2.2.2]; rfl
  have hE : env.heapEnd.toNat = 0x78000000 := by rw [hend]; rfl
  rv_introT hRR
  rv_symT hp stop [56] with [hL, hlim] using [hnew']
  · exact s14_newPre hlim htop hal rfl rfl rfl rfl h12b hNM hE
  · obtain ⟨ws, ⟨-, hPre⟩, ⟨hPB, hbud⟩, hPF⟩ := hret1_16
    have hout : ∀ a : Word, Spec.Whir.SretOut 64 (Tactic.rf (R .x0) (R .x1) (top + 18446744073709551200#64)
        (R .x3) (R .x4) (R .x5) (R .x6) (R .x7) (R .x8) (R .x9) (top + 18446744073709551432#64) (268435464#64)
        (R .x12) (R .x13) (R .x14) (R .x15) (R .x16) (R .x17) (R .x18) (R .x19) (R .x20) (R .x21) (R .x22) (R .x23)
        (R .x24) (R .x25) (R .x26) (R .x27) (R .x28) (R .x29) (R .x30) (R .x31)) M a →
        top.toNat - 184 ≤ a.toNat ∧ a.toNat < top.toNat - 120 := fun a ha => by
      unfold Spec.Whir.SretOut InRange at ha
      rw [Tactic.rf_get_x10, BitVec.toNat_add, BitVec.toNat_ofNat] at ha
      omega
    obtain ⟨hM3, rd⟩ := hM.call_at slots (F := 416) (by decide) hlim esp hret1_14
      (fun a ha => by have := hout a ha; omega)
      (fun a ha ho => hret1_14.getMem_above (by omega) (BitVec.le_def.1 ha) ho) hret1_17 hret1_15
    have e1 : inputPtrAt (top + 18446744073709551272#64) = top + 18446744073709551272#64 := by simp [inputPtrAt]
    have e2 : inputLenAt (top + 18446744073709551272#64) = top + 18446744073709551280#64 := by
      simp only [inputLenAt, Layouts.Input.f0, Layouts.SliceE.len]; rw [BitVec.add_assoc]; rfl
    have e272 : (top + 18446744073709551272#64).toNat = top.toNat - 344 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e280 : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have k272 : m1.getMem (top + 18446744073709551272#64) = M.getMem (top + 18446744073709551272#64) :=
      rd _ (by omega) fun ho => by have := hout _ ho; omega
    have k280 : m1.getMem (top + 18446744073709551280#64) = M.getMem (top + 18446744073709551280#64) :=
      rd _ (by omega) fun ho => by have := hout _ ho; omega
    have hRB3 := hRB.of_eq (m := M) (M := m1) (by rw [e1]; exact k272) (by rw [e2]; exact k280)
    have hlen := hD.len_toNat
    have hwl' : words.length < 2 ^ 16 := hwl
    have hws := ws_eq hPre.1.2.2.2.1.2 hPre.1.2.2.2.1.1 hlenW hkept
    refine g28 _ _ ⟨⟨⟨rfl, hM3, hRB3, hPB.1.imp id fun h => ⟨h.1, h.2.1⟩⟩, _, ⟨posW, by rw [k272, k280]; exact hDW⟩,
      ?_⟩, ⟨rfl, hM3, hRB3, hPB.1.imp id fun h => ⟨h.1, h.2.1⟩⟩,
      ⟨bc, pos, by rw [k272, k280]; exact hD, s14_bud hbud hNM h12b hwl'⟩, s14_bcw hPB.2 hPF.2 (by omega)⟩
    simp only [Tactic.rf_set_x1, Tactic.rf_get_x12] at hws
    rw [toBitVec_map_ofBitVec, ← hws]
    exact hPF.2

/-- **`S14WR`**: from `I14B`, the bytecode's words, `Bytecode::new` with no abort, then `I28WR`. -/
theorem s14WR (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needF : Nat} (hnN : 416 + needN ≤ need) (hnF : 416 + needF ≤ need)
    (hnb : NewB env p L.new.idx needN) (hnf : NewF env p L.new.idx needF) (words : List Word) :
    S14WR env words p i need := by
  intro Q ret top rest regs m hstk hal hW h2 hC houts
  exact s14aWR p i L hp (by omega) words hstk hal hW h2 hC fun o ho => by
    simp only [List.mem_singleton] at ho
    subst ho
    exact s14bWR p i L hp hL hnN hnF hnb hnf words hstk hal hW h2 hC houts

end Rv64mc.Proof.MainWR

/-- info: 'Rv64mc.Proof.MainWR.s14WR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainWR.s14WR
