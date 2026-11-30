/-
  Rv64mc.Proof.MainB.S93

  `main`'s part `S93B` (labels 93 to 131 or 237) with no abort, on an input that decodes: `MainT.s93`'s run with the
  decoder. The number of phases `ph` is the input's word at the reader (`DecodeAt.read_phaseCount`); the outer
  `try_allocate_in` (`ph` headers of 24 bytes) fits, since the budget at `.phase h ph []` pays `24 ph` for the words
  left (`Tracks.owe_le`), and returns `Ok`, so its error branch to `handle_error` is refuted. With no phases the
  decoder steps to `.done` with no word read (`I237B`), else `IPhB 0`. `BcW` at `M0` is carried unchanged.

  ## Main results

  * `S93.db_mono`, `S93.next_stack`, `S93.stay`, `S93.i237B`, `S93.iphB`, `s93B`
-/

import Rv64mc.Proof.MainB.Callees
import Rv64mc.Proof.MainT.S93

namespace Rv64mc.Proof.MainB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Proof.MainT (Mem sp Fr MBuf Done readerB_of)
open Rv64mc.Proof.MainT.K93 (e272 fr_reader2 fr_call ta_out mbuf_of fr_slot)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

namespace S93

/-- `DB` with `NEXT` no higher. -/
theorem db_mono {words : List Word} {s : St} {a l : Word} {X Y : MachineState} (h : DB env words s a l X)
    (hn : (env.next Y).toNat ≤ (env.next X).toNat) : DB env words s a l Y := by
  obtain ⟨pos, hD, hb⟩ := h
  exact ⟨pos, hD, by omega⟩

/-- A store on the stack keeps `NEXT`. -/
theorem next_stack {X : MachineState} {a v : Word} (h : env.stackLimit.toNat ≤ a.toNat) :
    env.next (X.setMem a v) = env.next X :=
  Tactic.next_setMem (Tactic.ne_of_toNat (by have := env.layout; omega))

/-- **A step of the decoder that reads no word.** -/
theorem stay {words : List Word} {s s' : St} {pos : Nat} {ptr len : Word} (h : DecodeAt words s pos ptr len)
    (e : MainDecode.step s (words.drop pos) = .next s' (words.drop pos)) : DecodeAt words s' pos ptr len :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.next e⟩

/-- **`I237B`** with no phases: `MainT.s93_i237` with `BcW` and the decoder. -/
theorem i237B {words : List Word} {ret top : Word} {regs : Reg → Word} {m M0 X : MachineState}
    {R R' : Reg → Word} {P w s n : Word} {v : Decoded} (hF : Fr env ret top regs m M0 R X) (hR : R' .x2 = sp top)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hw : X.getMem (top + 18446744073709551280#64) = w)
    (hMB : MBuf env M0 X s (16 * n.toNat)) (h8 : R' .x8 = w) (h9 : R' .x9 = 0#64) (h18 : R' .x18 = n)
    (h20 : R' .x20 = s) (hBc : BcW env M0 (top + 18446744073709551288#64))
    (hDB : DB env words (.done v) (X.getMem (top + 18446744073709551272#64)) w X) :
    I237B words env ret top regs m R' (X.setMem (top + 18446744073709551248#64) P) := by
  have a248 : (top + 18446744073709551248#64).toNat = top.toNat - 368 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have a280 : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have a272 := e272 (by omega : 416 ≤ top.toNat)
  obtain ⟨hF', hn⟩ := fr_slot P hF hR hlim (b := top + 18446744073709551248#64) (by omega) (by omega)
  refine ⟨M0, ⟨hF', ?_, by rw [h20, h18]; exact hMB.grow (by rw [hn]), .inl (by rw [h9]; rfl), ?_⟩, hBc, v, ?_⟩
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), hw, h8]
  · rw [h9]; intro j hj; exact absurd hj (by simp)
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), h8]
    exact db_mono hDB (by rw [hn])

/-- **`IPhB 0`**: `MainT.s93_iph` with `BcW` and the decoder at `.phase h ph []`. -/
theorem iphB {words : List Word} {ret top : Word} {regs : Reg → Word} {m M0 X : MachineState} {R R' : Reg → Word}
    {P c s c19 n ph : Word} {h : Head} (hF : Fr env ret top regs m M0 R X) (hR : R' .x2 = sp top)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hMB : MBuf env M0 X s (16 * n.toNat))
    (hP : MBuf env M0 X P (24 * ph.toNat)) (hph : ph ≠ 0#64) (h8 : R' .x8 = 0#64)
    (hBc : BcW env M0 (top + 18446744073709551288#64))
    (hDB : DB env words (.phase h ph.toNat []) (X.getMem (top + 18446744073709551272#64))
      (X.getMem (top + 18446744073709551280#64)) X) :
    IPhB words 0 env ret top regs m R'
      ((((((X.setMem (top + 18446744073709551248#64) P).setMem (top + 18446744073709551208#64) c).setMem
        (top + 18446744073709551216#64) s).setMem (top + 18446744073709551224#64) c19).setMem
          (top + 18446744073709551232#64) n).setMem (top + 18446744073709551240#64) ph) := by
  have ad : ∀ c : Nat, 18446744073709551200 ≤ c → c ≤ 18446744073709551264 →
      (top + BitVec.ofNat 64 c).toNat = top.toNat - (2 ^ 64 - c) := fun c h1 h2 => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨F1, n1⟩ := fr_slot P hF hR hlim (b := top + 18446744073709551248#64)
    (by rw [ad _ (by omega) (by omega)]; omega) (by rw [ad _ (by omega) (by omega)]; omega)
  obtain ⟨F2, n2⟩ := fr_slot c F1 hR hlim (b := top + 18446744073709551208#64)
    (by rw [ad _ (by omega) (by omega)]; omega) (by rw [ad _ (by omega) (by omega)]; omega)
  obtain ⟨F3, n3⟩ := fr_slot s F2 hR hlim (b := top + 18446744073709551216#64)
    (by rw [ad _ (by omega) (by omega)]; omega) (by rw [ad _ (by omega) (by omega)]; omega)
  obtain ⟨F4, n4⟩ := fr_slot c19 F3 hR hlim (b := top + 18446744073709551224#64)
    (by rw [ad _ (by omega) (by omega)]; omega) (by rw [ad _ (by omega) (by omega)]; omega)
  obtain ⟨F5, n5⟩ := fr_slot n F4 hR hlim (b := top + 18446744073709551232#64)
    (by rw [ad _ (by omega) (by omega)]; omega) (by rw [ad _ (by omega) (by omega)]; omega)
  obtain ⟨F6, n6⟩ := fr_slot ph F5 hR hlim (b := top + 18446744073709551240#64)
    (by rw [ad _ (by omega) (by omega)]; omega) (by rw [ad _ (by omega) (by omega)]; omega)
  have hn : env.next ((((((X.setMem (top + 18446744073709551248#64) P).setMem
      (top + 18446744073709551208#64) c).setMem (top + 18446744073709551216#64) s).setMem
        (top + 18446744073709551224#64) c19).setMem (top + 18446744073709551232#64) n).setMem
          (top + 18446744073709551240#64) ph) = env.next X := by
    rw [n6, n5, n4, n3, n2, n1]
  have hph0 : 0 < ph.toNat := by
    rcases Nat.eq_zero_or_pos ph.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by rw [h]; rfl)) hph
    · exact h
  refine ⟨M0, ⟨F6, ⟨?_, ?_⟩, by rw [h8]; rfl, ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩, hBc, h, ph.toNat,
    [], ?_, ?_⟩
  · simp only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq, ne_eq, BitVec.add_right_inj,
      not_false_eq_true, BitVec.reduceEq]
    exact hMB.grow (by rw [hn])
  · simp only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq, ne_eq, BitVec.add_right_inj,
      not_false_eq_true, BitVec.reduceEq]
    exact hP.grow (by rw [hn])
  · simp only [MachineState.getMem_setMem_eq]
    exact hph0
  · simp only [MachineState.getMem_setMem_ne, ne_eq, BitVec.add_right_inj, not_false_eq_true, BitVec.reduceEq]
    exact db_mono hDB (by rw [hn])
  · simp only [MachineState.getMem_setMem_eq, Nat.add_zero]

end S93

/-- **`S93B`**: from `I93B`, the number of phases, the outer `try_allocate_in` (no error), then `IPhB 0` or
    `I237B`. -/
theorem s93B (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA : Nat} (hnA : 416 + needA ≤ need)
    (hta : TaW env p L.tryAllocateInInVerifierRv64.idx needA) (words : List Word) : S93B env words p i need := by
  intro Q ret top rest regs m hstk hal hW h2 hC houts R M hI
  have g1 : Goes env p i Q ret top rest regs m 262 (IPhB words 0) := houts (262, IPhB words 0) (by simp)
  have g2 : Goes env p i Q ret top rest regs m 474 (I237B words) := houts (474, I237B words) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨M0, ⟨hFr, hMB, h10, hq1, hq2, hq3⟩, hBc, hh, pos, hDA, hbud⟩ := hI
  obtain ⟨hpre, hw, hd, hend⟩ := hC
  have hR : R .x2 = top + 18446744073709551200#64 := hFr.1
  clear houts
  have hlay := env.layout
  have htop := hW.top_le
  have hM := hFr.2.1
  have hst : env.Static M := hM.2.2.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have hhe8 : env.heapEnd.toNat = 0x78000000 := by rw [hend]; rfl
  have esp : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e432 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have a272 := e272 (by omega : 416 ≤ top.toNat)
  have a280 : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hW' : Windows env (top + 18446744073709551200#64) M := (hW.after hM.2.1 hM.1.1).callee (by omega)
  have h10' : (R .x10).toNat ≠ 0 := fun h => h10 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  have hq8 : (R .x11 + 8#64).toNat = (R .x11).toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hl1 : (R .x10 + 18446744073709551615#64).toNat = (R .x10).toNat - 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e8 : top + 18446744073709551272#64 + 8#64 = top + 18446744073709551280#64 := by rw [BitVec.add_assoc]; rfl
  have hne : top + 18446744073709551280#64 ≠ top + 18446744073709551272#64 := by
    rw [ne_eq, BitVec.add_right_inj]; decide
  -- the decoder: the phases' count read, its budget
  have hpl : pos < words.length := by have := hDA.len_toNat; omega
  have hrw : M.getMem (R .x11) = words[pos] := by
    have := hDA.getMem (k := 0) (input_kept hpre hM) (by simpa using hpl)
    simpa using this
  have D1 : DecodeAt words (.phase hh (M.getMem (R .x11)).toNat []) (pos + 1) (R .x11 + 8#64)
      (R .x10 + 18446744073709551615#64) := by
    rw [hrw, show R .x10 + 18446744073709551615#64 = R .x10 - 1#64 by bv_omega]
    exact hDA.read_phaseCount hpl
  have hown : 24 * (M.getMem (R .x11)).toNat ≤ 24 * (words.length - (pos + 1)) := by
    have := Tracks.owe_le D1.2.2.2.2 hd
    rwa [List.length_drop] at this
  have h16 : (M.getMem (R .x11)).toNat < 2 ^ 16 := count_lt hw (Tracks.phase_le D1.2.2.2.2 hd)
  have hbud' : (env.next M).toNat + 64 * (words.length - pos) ≤ Tb := by
    rw [show owe (.phaseCount hh) = 0 from rfl, Nat.add_zero] at hbud; exact hbud
  have hTb : Tb = 681065216 := Tb_val
  clear hDA hbud
  obtain ⟨hF2, hn2⟩ := fr_reader2 hFr hFr.1 hlim (q := R .x11 + 8#64) (l := R .x10 + 18446744073709551615#64)
    (readerB_of (by omega) (by omega) (by omega)
      (by rw [MachineState.getMem_setMem_ne hne.symm, MachineState.getMem_setMem_eq])
      (by rw [e8, MachineState.getMem_setMem_eq]) (by omega) (by omega) (by omega) (by omega))
  have hG2 := hF2.2.2.2.2.1
  rv_introT hR
  rv_symT hp stop [262, 474, 566] with [hL, hlim] using [hta]
  all_goals try (first | omega | (simp only [tryAllocBytes, BitVec.toNat_ofNat]; omega))
  · unfold Runtime.TryAllocateInB.taBudgetRv64
    rw [Tactic.rf_set_x1, Tactic.rf_get_x11, Tactic.rf_get_x13, hn2, hhe8,
      show (24#64 : Word).toNat = 24 from rfl]
    omega
  · exact absurd hret1_18 hc
  all_goals
    unfold Runtime.TryAllocateInB.taBudgetRv64 at hret1_19
    rw [Tactic.rf_set_x1, Tactic.rf_get_x11, Tactic.rf_get_x13, hn2, show (24#64 : Word).toNat = 24 from rfl]
      at hret1_19
    have hF1 := fr_call hF2 hFr.1 hlim hret1_14
      (fun a ha => by have := ta_out (o := top + 18446744073709551432#64) rfl ha; omega)
      (fun a ha ho => hret1_14.getMem_above (by omega) (BitVec.le_def.1 ha) ho) hret1_20 hret1_15
    have hP := mbuf_of hret1_16 hc_1 hG2.1
    rw [show (24#64 : Word).toNat = 24 from rfl, Nat.mul_comm,
      show top + 18446744073709551432#64 + 16#64 = top + 18446744073709551448#64 by rw [BitVec.add_assoc]; rfl]
      at hP
    have r272 : m1.getMem (top + 18446744073709551272#64) = R .x11 + 8#64 := by
      rw [hret1_14.getMem_above (by omega) (by rw [a272]; omega)
        (fun ho => by have := ta_out (o := top + 18446744073709551432#64) rfl ho; omega),
        MachineState.getMem_setMem_ne hne.symm, MachineState.getMem_setMem_eq]
    have r280 : m1.getMem (top + 18446744073709551280#64) = R .x10 + 18446744073709551615#64 := by
      rw [hret1_14.getMem_above (by omega) (by rw [a280]; omega)
        (fun ho => by have := ta_out (o := top + 18446744073709551432#64) rfl ho; omega),
        MachineState.getMem_setMem_eq]
  · have h0 : (M.getMem (R .x11)).toNat = 0 := by rw [hc]; rfl
    refine g2 _ _ (S93.i237B (w := R .x10 + 18446744073709551615#64) (v := hh.value []) hF1 ?_ hlim r280
      (hMB.grow (by rw [← hn2]; exact hret1_14.1)) ?_ ?_ ?_ ?_ hBc ?_)
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]
    · rw [Tactic.rf_get_x9]; exact hc
    · rw [Tactic.rf_get_x18]
    · rw [Tactic.rf_get_x20]
    · rw [r272]
      rw [h0] at D1
      refine ⟨pos + 1, S93.stay D1 rfl, ?_⟩
      rw [show owe (.done (hh.value [])) = 0 from rfl]
      omega
  · refine g1 _ _ (S93.iphB hF1 ?_ hlim (hMB.grow (by rw [← hn2]; exact hret1_14.1)) hP hc ?_ hBc (h := hh) ?_)
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]
    · rw [r272, r280]
      refine ⟨pos + 1, D1, ?_⟩
      rw [show owe (.phase hh (M.getMem (R .x11)).toNat []) = 24 * (M.getMem (R .x11)).toNat from rfl]
      omega

end Rv64mc.Proof.MainB

/-- info: 'Rv64mc.Proof.MainB.s93B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.s93B
