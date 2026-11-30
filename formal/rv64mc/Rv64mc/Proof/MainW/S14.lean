/-
  Rv64mc.Proof.MainW.S14

  `main`'s part `S14W` (labels 14 to 27): `MainT.s14`'s run, cut at label 25 (`I25W`) as it is, with the decoder read
  through the input's first word `n` and the `n` bytecode words (`s14_decW`, `MainB`'s `read_count`, `read_code`), so
  that the bytecode it reaches is `bc = ((words.drop 1).take n).map BF64.ofBitVec`. Both `halt`s stop the run as in
  `MainT`. `Bytecode::new` is called by its functional contract (`BytecodeNewW.FnT`, joined over the slice by
  `HoldsT.exists_ghost`: `newW`); the slice it is given is the input's words `1 .. n` in memory (`ws_eq`), whose
  `BF64` round trip is `bc.map BF64.toBitVec` (`toBitVec_map_ofBitVec`), so its result is `ResultBytecodeAt` of
  `Model.newRust (bc.map BF64.toBitVec)`.

  ## Main definitions

  * `I25W`

  ## Main results

  * `newW`, `s14_decW`, `ws_eq`, `s14_preW`, `s14aW`, `s14bW`, `s14W`
-/

import Rv64mc.Proof.MainW.Cuts
import Rv64mc.Proof.MainW.Bytes
import Rv64mc.Proof.MainB.S14

namespace Rv64mc.Proof.MainW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Proof.MainT (Mem sp I25 readerB_of newPre)
open Rv64mc.Proof.MainB (DecodeAt input_kept s14_e1 s14_e2)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

/-- **`Bytecode::new`'s functional contract for some slice.** -/
theorem newW {p : Lprog (Op Reg) Reg} {j need : Nat} (h : Bytecode.BytecodeNewW.FnT env p j need) :
    HoldsT env p j need (fun r m => ∃ ws, Bytecode.BytecodeNewW.PreF env ws r m)
      (fun r m r' m' => ∃ ws, Bytecode.BytecodeNewW.PreF env ws r m ∧ Bytecode.BytecodeNewW.PostF env ws r m r' m')
      (Spec.Whir.SretOut 64) AbortStop :=
  HoldsT.exists_ghost h

/-- The decoder past the input's first word `w` and the `w` words after it, at the reader `main` stores. -/
theorem s14_decW {words : List Word} {x10 w : Word} (h0 : DecodeAt words .count 0 inputBase x10)
    (h10 : x10 = BitVec.ofNat 64 words.length) (hcap : words.length ≤ 2 ^ 25) (hL : 0 < words.length)
    (hw : w = words[0]) (hn : w.toNat ≤ words.length - 1) :
    DecodeAt words (.pub (((words.drop 1).take w.toNat).map BF64.ofBitVec)) (w.toNat + 1) (w <<< 3 + 268435464#64)
      (x10 + 18446744073709551615#64 - w) := by
  have D := (h0.read_count hL).read_code (n := words[0].toNat) (by rw [← hw]; omega)
  rw [← hw] at D
  rw [s14_e1 w, s14_e2 h10 hcap hn hL, show w.toNat + 1 = 0 + 1 + w.toNat by omega]
  exact D

/-- **The slice `main` hands `Bytecode::new`** is the input's words `1 .. n`. -/
theorem ws_eq {words ws : List Word} {M : MachineState} {n : Word} (hW : WordsAt M 268435464#64 ws)
    (hl : n = BitVec.ofNat 64 ws.length) (hn : n.toNat + 1 ≤ words.length)
    (hm : ∀ i (h : i < words.length), M.getMem (inputBase + BitVec.ofNat 64 (8 * i)) = words[i]) :
    ws = (words.drop 1).take n.toNat := by
  have h1 := hW.1
  have hlen : ws.length = n.toNat := by
    rw [hl, BitVec.toNat_ofNat]; simp only [BitVec.toNat_ofNat] at h1; omega
  apply List.ext_getElem (by simp only [List.length_take, List.length_drop]; omega)
  intro k hk _
  rw [← hW.2 k hk, List.getElem_take, List.getElem_drop]
  have hk' : 1 + k < words.length := by omega
  rw [← hm _ hk']
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show inputBase.toNat = 268435456 from rfl]
  simp only [BitVec.toNat_ofNat] at h1
  omega

/-- `Bytecode::new`'s functional precondition at `main`'s call, for the `n` words after the input's first. -/
theorem s14_preW {top n : Word} {R : Reg → Word} {M : MachineState} (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) (h2 : R .x2 = top + 18446744073709551200#64)
    (h10 : R .x10 = top + 18446744073709551432#64) (h11 : R .x11 = 268435464#64) (h12 : R .x12 = n)
    (hn : n.toNat ≤ 2 ^ 25 - 1) (hnx : 0x20000000 ≤ (env.next M).toNat) :
    ∃ ws, Bytecode.BytecodeNewW.PreF env ws R M := by
  obtain ⟨ws, hws⟩ := newPre (M := M) hlim htop hal h2 h10 h11 h12 hn hnx
  refine ⟨ws, hws, ?_⟩
  rw [h2, h10, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- Label 25 (pc 50), the reader stored: `MainT.I25`, and the decoder at the public input at the reader in memory,
    past the bytecode's `a2` words. -/
def I25W (words : List Word) : Inv := fun env ret top regs m R M =>
  I25 env ret top regs m R M ∧ (R .x12).toNat + 1 ≤ words.length ∧
    ∃ pos, DecodeAt words (.pub (((words.drop 1).take (R .x12).toNat).map BF64.ofBitVec)) pos
      (M.getMem (top + 18446744073709551272#64)) (M.getMem (top + 18446744073709551280#64))

/-- **`S14W` to label 25**: the input's first word, its check, the reader's stores. -/
theorem s14aW (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need : Nat} (hn : 416 ≤ need) (hhalt : Aborts env p L.halt.idx 0) (words : List Word) :
    MPartW env words p i need 28 MainT.I14 [(50, I25W words)] := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have g25 : Goes env p i Q ret top rest regs m 50 (I25W words) := houts (50, I25W words) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨hpre, hend⟩ := hC
  obtain ⟨hR, hR10, hM⟩ := hI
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
  rv_introT hRR
  rv_symT hp stop [50] with [hL, hlim] using [hhalt]
  have hcap' : words.length ≤ 2 ^ 25 := hcap
  have hL0 : words.length ≠ 0 := fun h0 => hc_1 (by rw [h10, h0])
  have hw0 : M.getMem 268435456#64 = words[0]'(by omega) := by simpa [inputBase] using hkept 0 (by omega)
  have hLe : (regs .x10 + 18446744073709551615#64).toNat = words.length - 1 := by
    rw [h10, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hn : (M.getMem 268435456#64).toNat ≤ words.length - 1 := by rw [← hLe]; exact BitVec.le_def.1 hc
  have hD := s14_decW hD0 h10 hcap' (by omega) hw0 hn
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
  refine g25 _ _ ⟨⟨rfl, rfl, by rw [Tactic.rf_get_x12]; omega, hM2, readerB_of (by omega) (by omega) (by omega)
    (by rw [r1]) (by rw [e8, r2]) (by omega) (by omega) (by omega) (by rw [hend]; decide),
    by rw [hn2, hn1]; omega⟩, ?_, ?_⟩
  · rw [Tactic.rf_get_x12]; omega
  · rw [Tactic.rf_get_x12, r1, r2]; exact ⟨_, hD⟩

/-- **`S14W` from label 25**: `Bytecode::new` by its functional contract, then `I28W`. -/
theorem s14bW (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN : Nat} (hnN : 416 + needN ≤ need) (hnew : Bytecode.BytecodeNewW.FnT env p L.new.idx needN)
    (words : List Word) : MPartW env words p i need 50 (I25W words) [(56, I28W words)] := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have g28 : Goes env p i Q ret top rest regs m 56 (I28W words) := houts (56, I28W words) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hnew' := newW hnew
  obtain ⟨⟨hR, h11, h12, hM, hRB, hnx⟩, hlen, pos, hD⟩ := hI
  have hkept := input_kept hC.1 hM
  have hRR : R .x2 = top + 18446744073709551200#64 ∧ R .x11 = 268435464#64 := ⟨hR, h11⟩
  clear hR h11 houts hC hnew
  have hlay := env.layout
  have htop := hW.top_le
  have hst : env.Static M := hM.2.2.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have esp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hW' : Windows env (top + 18446744073709551200#64) M := (hW.after hM.2.1 hM.1.1).callee (by omega)
  rv_introT hRR
  rv_symT hp stop [56] with [hL, hlim] using [hnew']
  · exact s14_preW hlim htop hal rfl rfl rfl rfl h12 hnx
  · obtain ⟨ws, hPre, hPT, hRes⟩ := hret1_16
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
    have hws := ws_eq hPre.1.2.2.2.1.2 hPre.1.2.2.2.1.1 hlen hkept
    refine g28 _ _ ⟨⟨rfl, hM3, hRB3, hPT.imp id fun h => ⟨h.1, h.2.1⟩⟩, _, ⟨pos, by rw [k272, k280]; exact hD⟩, ?_⟩
    simp only [Tactic.rf_set_x1, Tactic.rf_get_x12] at hws
    rw [toBitVec_map_ofBitVec, ← hws]
    exact hRes

/-- **`S14W`**: from `I14`, the bytecode's words, `Bytecode::new`, then `I28W`, or the abort. -/
theorem s14W (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN : Nat} (hnN : 416 + needN ≤ need) (hnew : Bytecode.BytecodeNewW.FnT env p L.new.idx needN)
    (hhalt : Aborts env p L.halt.idx 0) (words : List Word) : S14W env words p i need := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts
  exact s14aW p i L hp hL (by omega) hhalt words hstop hstk hal hW h2 hC fun o ho => by
    simp only [List.mem_singleton] at ho
    subst ho
    exact s14bW p i L hp hL hnN hnew words hstop hstk hal hW h2 hC houts

end Rv64mc.Proof.MainW

/-- info: 'Rv64mc.Proof.MainW.s14W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.s14W
