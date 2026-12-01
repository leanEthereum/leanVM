/-
  Rv64mc.Proof.MainW.S93

  `main`'s part `S93W` (labels 93 to 131 or 237), functionally: `MainT.s93`'s run (the abort of `handle_error` a
  stop) with `MainB.s93B`'s decoder and the content read. The number of phases `ph` is the input's word at the reader
  (`DecodeAt.read_phaseCount`). With no phase the decoder steps to `.done` with no word read and `I237W` holds with
  the stream in registers and no phase built (`try_allocate_in`'s capacity `0`, pointer `8`, `ta_zero`); else
  `IPhW 0`: the stream moved to the frame words, below the fresh `P` (`ta_pos`), the capacity `ph` at `sp + 0x08`.
  The stream and the public input are kept across the call and the stores (`StW.grow`, `hdW_keep`, `hdW_store`).

  ## Main results

  * `S93W.stay`, `S93W.i237W`, `S93W.iphW`, `s93W`
-/

import Rv64mc.Proof.MainW.PhBase
import Rv64mc.Proof.MainB.Cuts
import Rv64mc.Proof.MainT.S93

namespace Rv64mc.Proof.MainW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode Rv64mc.Spec.Transcript
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.TryAllocateInT (TryAllocRv64SpecT)
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Proof.MainT (Mem sp Fr MBuf Done readerB_of)
open Rv64mc.Proof.MainT.K93 (e272 fr_reader2 fr_call ta_out mbuf_of fr_slot)
open Rv64mc.Proof.MainB (DecodeAt input_kept)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

namespace S93W

/-- **A step of the decoder that reads no word.** -/
theorem stay {words : List Word} {s s' : St} {pos : Nat} {ptr len : Word} (h : DecodeAt words s pos ptr len)
    (e : MainDecode.step s (words.drop pos) = .next s' (words.drop pos)) : DecodeAt words s' pos ptr len :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.next e⟩

/-- **`I237W`** with no phases: `MainB.S93.i237B`'s facts, the decoder at `.done`, the stream in registers, no
    phases built. -/
theorem i237W {words : List Word} {ret top : Word} {regs : Reg → Word} {m M0 X : MachineState}
    {R R' : Reg → Word} {P w s n c19 : Word} {hh : Head} (hF : Fr env ret top regs m M0 R X)
    (hR : R' .x2 = sp top) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hw : X.getMem (top + 18446744073709551280#64) = w) (hMB : MBuf env M0 X s (16 * n.toNat)) (h8 : R' .x8 = w)
    (h9 : R' .x9 = 0#64) (h11 : R' .x11 = 0#64) (h18 : R' .x18 = n) (h19 : R' .x19 = c19) (h20 : R' .x20 = s)
    (hHd : HdW env top M0 X hh.bytecode hh.publicInput)
    (hD : DW words (.done (hh.value [])) (X.getMem (top + 18446744073709551272#64)) w)
    (hSt : StW env X s c19 n hh.stream) (hP : P.toNat ≤ (env.next X).toNat) :
    I237W words env ret top regs m R' (X.setMem (top + 18446744073709551248#64) P) := by
  have a248 : (top + 18446744073709551248#64).toNat = top.toNat - 368 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have a280 : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have a272 := e272 (by omega : 416 ≤ top.toNat)
  have hlay := env.layout
  obtain ⟨hF', hn⟩ := fr_slot P hF hR hlim (b := top + 18446744073709551248#64) (by omega) (by omega)
  have hG : MainT.Grow env X (X.setMem (top + 18446744073709551248#64) P) :=
    (MainT.Grow.refl X).setMem_stack hF.2.1.1.2.1 (by omega)
  refine ⟨M0, ⟨hF', ?_, by rw [h20, h18]; exact hMB.grow (by rw [hn]), .inl (by rw [h9]; rfl), ?_⟩, hh.value [],
    hdW_store hHd (by omega) hal (by omega), ?_, by rw [h20, h19, h18]; exact hSt.grow hG, by rw [h9]; rfl,
    fun j hj => absurd hj (Nat.not_lt_zero _), by rw [h9, h11], by rw [h11]; decide, ?_⟩
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), hw, h8]
  · rw [h9]; intro j hj; exact absurd hj (by simp)
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), h8]; exact hD
  · rw [MachineState.getMem_setMem_eq, h9]; unfold Env.Live; rw [hn]; simpa using hP

/-- **`IPhW 0`**: `MainB.S93.iphB`'s facts; the stream moved to the frame words, below `P`; no phase built; the
    capacity `c` at `sp + 0x08`. -/
theorem iphW {words : List Word} {ret top : Word} {regs : Reg → Word} {m M0 X : MachineState} {R R' : Reg → Word}
    {P c s c19 n ph : Word} {hh : Head} (hF : Fr env ret top regs m M0 R X) (hR : R' .x2 = sp top)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hMB : MBuf env M0 X s (16 * n.toNat))
    (hP : MBuf env M0 X P (24 * ph.toNat)) (hph : ph ≠ 0#64) (h8 : R' .x8 = 0#64)
    (hHd : HdW env top M0 X hh.bytecode hh.publicInput)
    (hD : DW words (.phase hh ph.toNat []) (X.getMem (top + 18446744073709551272#64))
      (X.getMem (top + 18446744073709551280#64)))
    (hSt : StW env X s c19 n hh.stream) (hSP : s.toNat + 16 * n.toNat ≤ P.toNat) (hc : ph.toNat ≤ c.toNat)
    (hc63 : c.toNat < 2 ^ 63) :
    IPhW words 0 env ret top regs m R'
      ((((((X.setMem (top + 18446744073709551248#64) P).setMem (top + 18446744073709551208#64) c).setMem
        (top + 18446744073709551216#64) s).setMem (top + 18446744073709551224#64) c19).setMem
          (top + 18446744073709551232#64) n).setMem (top + 18446744073709551240#64) ph) := by
  have ad : ∀ c : Nat, 18446744073709551200 ≤ c → c ≤ 18446744073709551264 →
      (top + BitVec.ofNat 64 c).toNat = top.toNat - (2 ^ 64 - c) := fun c h1 h2 => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hlay := env.layout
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
  have hnx := hF.2.1.1.2.1
  have hG : MainT.Grow env X ((((((X.setMem (top + 18446744073709551248#64) P).setMem
      (top + 18446744073709551208#64) c).setMem (top + 18446744073709551216#64) s).setMem
        (top + 18446744073709551224#64) c19).setMem (top + 18446744073709551232#64) n).setMem
          (top + 18446744073709551240#64) ph) := by
    refine (((((((MainT.Grow.refl X).setMem_stack hnx ?_).setMem_stack hnx ?_).setMem_stack hnx ?_).setMem_stack
      hnx ?_).setMem_stack hnx ?_).setMem_stack hnx ?_) <;> rw [ad _ (by omega) (by omega)] <;> omega
  have hph0 : 0 < ph.toNat := by
    rcases Nat.eq_zero_or_pos ph.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by rw [h]; rfl)) hph
    · exact h
  have st : ∀ (b v : Word) {Y : MachineState},
      HdW env top M0 Y hh.bytecode hh.publicInput → (b = top + 18446744073709551248#64 ∨
        b = top + 18446744073709551208#64 ∨ b = top + 18446744073709551216#64 ∨ b = top + 18446744073709551224#64 ∨
        b = top + 18446744073709551232#64 ∨ b = top + 18446744073709551240#64) →
      HdW env top M0 (Y.setMem b v) hh.bytecode hh.publicInput := fun b v _ hY hb =>
    hdW_store hY (by omega) hal (by
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [ad _ (by omega) (by omega)] <;> omega)
  have hHd' := st _ ph (st _ n (st _ c19 (st _ s (st _ c (st _ P hHd (.inl rfl)) (.inr (.inl rfl)))
    (.inr (.inr (.inl rfl)))) (.inr (.inr (.inr (.inl rfl))))) (.inr (.inr (.inr (.inr (.inl rfl))))))
    (.inr (.inr (.inr (.inr (.inr rfl)))))
  have hPl : P.toNat + 24 * ph.toNat ≤ (env.next X).toNat := by
    rcases hP with h0 | ⟨-, h2, -⟩
    · omega
    · exact h2
  refine ⟨M0, ⟨F6, ⟨?_, ?_⟩, by rw [h8]; rfl, ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩, hh, ph.toNat,
    [], hHd', ?_, ?_, rfl, ⟨?_, ?_⟩, fun j hj => absurd hj (Nat.not_lt_zero _), ?_, ?_, ?_⟩
  all_goals simp only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq, ne_eq, BitVec.add_right_inj,
      not_false_eq_true, BitVec.reduceEq, Nat.add_zero]
  all_goals first
    | exact hMB.grow (by rw [hn])
    | exact hP.grow (by rw [hn])
    | exact hph0
    | exact hD
    | exact hSt.grow hG
    | exact hSP
    | exact hc
    | exact hc63
    | (unfold Env.Live; rw [hn]; exact hPl)

end S93W

/-- **`S93W`**: from `I93W`, the number of phases, the outer `try_allocate_in`, then `IPhW 0` or `I237W`, or the
    abort. -/
theorem s93W (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needH : Nat} (hnA : 416 + needA ≤ need) (hnH : 416 + needH ≤ need)
    (hta : TryAllocRv64SpecT env p L.tryAllocateInInVerifierRv64.idx needA)
    (hhe : Aborts env p L.handleError.idx needH) (words : List Word) : S93W env words p i need := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have g1 : Goes env p i Q ret top rest regs m 262 (IPhW words 0) := houts (262, IPhW words 0) (by simp)
  have g2 : Goes env p i Q ret top rest regs m 474 (I237W words) := houts (474, I237W words) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨M0, ⟨hFr, hMB, h10, hq1, hq2, hq3⟩, hh, hHd, ⟨pos, hDA⟩, hSt⟩ := hI
  obtain ⟨hpre, hend⟩ := hC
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
  have hpl : pos < words.length := by have := hDA.len_toNat; omega
  have hrw : M.getMem (R .x11) = words[pos] := by
    have := hDA.getMem (k := 0) (input_kept hpre hM) (by simpa using hpl)
    simpa using this
  have D1 : DecodeAt words (.phase hh (M.getMem (R .x11)).toNat []) (pos + 1) (R .x11 + 8#64)
      (R .x10 + 18446744073709551615#64) := by
    rw [hrw, show R .x10 + 18446744073709551615#64 = R .x10 - 1#64 by bv_omega]
    exact hDA.read_phaseCount hpl
  clear hDA
  obtain ⟨hF2, hn2⟩ := fr_reader2 hFr hFr.1 hlim (q := R .x11 + 8#64) (l := R .x10 + 18446744073709551615#64)
    (readerB_of (by omega) (by omega) (by omega)
      (by rw [MachineState.getMem_setMem_ne hne.symm, MachineState.getMem_setMem_eq])
      (by rw [e8, MachineState.getMem_setMem_eq]) (by omega) (by omega) (by omega) (by omega))
  have hG2 := hF2.2.2.2.2.1
  rv_introT hR
  rv_symT hp stop [262, 474] with [hL, hlim] using [hta, hhe]
  all_goals try (first | omega | (simp only [tryAllocBytes, BitVec.toNat_ofNat]; omega))
  · exact hret1_14.2.1
  all_goals
    have hF1 := fr_call hF2 hFr.1 hlim hret1_14
      (fun a ha => by have := ta_out (o := top + 18446744073709551432#64) rfl ha; omega)
      (fun a ha ho => hret1_14.getMem_above (by omega) (BitVec.le_def.1 ha) ho) hret1_18 hret1_15
    have hG : MainT.Grow env M m1 :=
      (((MainT.Grow.refl M).setMem_stack hnxM (by omega)).setMem_stack hnxM (by omega)).frame hret1_14 hnxM
        fun a ha => by have := ta_out (o := top + 18446744073709551432#64) rfl ha; omega
    have hk1 : ∀ c : Word, top.toNat - 264 ≤ c.toNat → c.toNat < top.toNat - 232 → m1.getMem c = M.getMem c :=
      fun c h1 h2 => by
        rw [hret1_14.getMem_above (by omega) (by rw [esp]; exact Nat.le_trans (Nat.sub_le_sub_left (by decide) _) h1)
          (fun ho => by have := ta_out (o := top + 18446744073709551432#64) rfl ho; omega),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    have hHd1 := hdW_keep hHd (by omega) hal hk1
    have hSt1 := hSt.grow hG
    have r272 : m1.getMem (top + 18446744073709551272#64) = R .x11 + 8#64 := by
      rw [hret1_14.getMem_above (by omega) (by rw [a272]; omega)
        (fun ho => by have := ta_out (o := top + 18446744073709551432#64) rfl ho; omega),
        MachineState.getMem_setMem_ne hne.symm, MachineState.getMem_setMem_eq]
    have r280 : m1.getMem (top + 18446744073709551280#64) = R .x10 + 18446744073709551615#64 := by
      rw [hret1_14.getMem_above (by omega) (by rw [a280]; omega)
        (fun ho => by have := ta_out (o := top + 18446744073709551432#64) rfl ho; omega),
        MachineState.getMem_setMem_eq]
    have e440 : top + 18446744073709551432#64 + 8#64 = top + 18446744073709551440#64 := by
      rw [BitVec.add_assoc]; rfl
    have e448 : top + 18446744073709551432#64 + 16#64 = top + 18446744073709551448#64 := by
      rw [BitVec.add_assoc]; rfl
    have h0M : (env.next M0).toNat ≤ (env.next M).toNat := by have := hG2.1; rwa [hn2] at this
    have hS := hSt.2.2.2.2
    unfold Env.Live at hS
  · obtain ⟨z1, z2⟩ := ta_zero hret1_16 hc_1 hc
    rw [e440] at z1
    rw [e448] at z2
    have h0 : (M.getMem (R .x11)).toNat = 0 := by rw [hc]; rfl
    refine g2 _ _ (S93W.i237W (w := R .x10 + 18446744073709551615#64) (hh := hh) hF1 ?_ hlim hal r280
      (hMB.grow hG.1) ?_ ?_ ?_ ?_ ?_ ?_ hHd1 ?_ hSt1 ?_)
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]
    · rw [Tactic.rf_get_x9]; exact hc
    · rw [Tactic.rf_get_x11]; exact z1
    · rw [Tactic.rf_get_x18]
    · rw [Tactic.rf_get_x19]
    · rw [Tactic.rf_get_x20]
    · rw [r272]
      rw [h0] at D1
      exact ⟨pos + 1, S93W.stay D1 rfl⟩
    · rw [z2]; have := hF1.2.2.2.2.2.2; have := hG2.1; have := hG.1; simp only [BitVec.toNat_ofNat]; omega
  · obtain ⟨z1, z2, z3, z4, z5⟩ := ta_pos hret1_16 hc_1 hc (by decide)
    rw [e440] at z1
    rw [e448] at z3 z4 z5
    have hP := mbuf_of hret1_16 hc_1 hG2.1
    rw [show (24#64 : Word).toNat = 24 from rfl, Nat.mul_comm, e448] at hP
    rw [show (24#64 : Word).toNat = 24 from rfl] at z2 z4
    refine g1 _ _ (S93W.iphW (hh := hh) hF1 ?_ hlim hal (hMB.grow hG.1) hP hc ?_ hHd1 ?_ hSt1 ?_ ?_ ?_)
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]
    · rw [r272, r280]; exact ⟨pos + 1, D1⟩
    · rw [hn2] at z3; omega
    · rw [z1]
    · rw [z1]; omega

end Rv64mc.Proof.MainW

/-- info: 'Rv64mc.Proof.MainW.s93W' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.s93W
