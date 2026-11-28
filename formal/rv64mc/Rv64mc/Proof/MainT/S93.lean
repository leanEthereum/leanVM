/-
  Rv64mc.Proof.MainT.S93

  `main`'s part `S93` (labels 93 to 131 or 237): the number of phases `ph` read, the reader stored back, the outer
  buffer by `try_allocate_in` (`ph` headers of 24 bytes; its error to `handle_error`), its pointer at `sp + 0x30`;
  then `I237` when `ph = 0`, else the stream's and the outer vector's frame words stored and `IPh 0`.

  ## Main results

  * `K93.fr_reader2`, `K93.fr_slot`, `K93.mbuf_of`, `s93_i237`, `s93_iph`, `s93`
-/

import Rv64mc.Proof.MainT.S93Keep
import Rv64mc.Proof.MainT.S14

namespace Rv64mc.Proof.MainT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.TryAllocateInT (TryAllocRv64SpecT)
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

namespace K93

/-- **`Fr` across the reader's two stores**, the reader `ReaderB` after them. -/
theorem fr_reader2 {ret top : Word} {regs : Reg → Word} {m M0 M : MachineState} {R R' : Reg → Word} {q l : Word}
    (h : Fr env ret top regs m M0 R M) (hR : R' .x2 = sp top) (hlim : env.stackLimit.toNat + 416 ≤ top.toNat)
    (hrd : Runtime.InputDigestT.ReaderB env (top + 18446744073709551272#64)
      ((M.setMem (top + 18446744073709551272#64) q).setMem (top + 18446744073709551280#64) l)) :
    Fr env ret top regs m M0 R'
      ((M.setMem (top + 18446744073709551272#64) q).setMem (top + 18446744073709551280#64) l) ∧
      env.next ((M.setMem (top + 18446744073709551272#64) q).setMem (top + 18446744073709551280#64) l) =
        env.next M := by
  obtain ⟨-, hM, -, hBc, hG, hk, h0⟩ := h
  have a1 := e272 (by omega : 416 ≤ top.toNat)
  have a2 : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e := e288 (by omega : 416 ≤ top.toNat)
  obtain ⟨hM1, hn1⟩ := hM.slot slots (F := 416) (a := top + 18446744073709551272#64) (v := q) hlim (by omega)
    (by omega)
  obtain ⟨hM2, hn2⟩ := hM1.slot slots (F := 416) (a := top + 18446744073709551280#64) (v := l) hlim (by omega)
    (by omega)
  have hnx : (env.next M0).toNat ≤ env.heapEnd.toNat := hG.1.trans hM.1.2.1
  refine ⟨⟨hR, hM2, hrd, hBc, (hG.setMem_stack hnx (by omega)).setMem_stack hnx (by omega), fun c h1 h2 => ?_,
    h0⟩,
    by rw [hn2, hn1]⟩
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  exact hk c h1 h2

/-- **`Fr` across a store into a frame word** below the reader. -/
theorem fr_slot {ret top : Word} {regs : Reg → Word} {m M0 M : MachineState} {R R' : Reg → Word} {b : Word}
    (v : Word) (h : Fr env ret top regs m M0 R M) (hR : R' .x2 = sp top)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hb1 : top.toNat - 416 ≤ b.toNat)
    (hb2 : b.toNat + 352 ≤ top.toNat) :
    Fr env ret top regs m M0 R' (M.setMem b v) ∧ env.next (M.setMem b v) = env.next M :=
  fr_frame_store h hR hlim hb1 (by omega) (.inl (by omega))
    (readerB_setMem h.2.2.1 (by omega) (.inl (by omega)))

/-- **`try_allocate_in`'s `Ok`**, its postcondition as the executor states it: a buffer `main` allocated after any
    memory `B` no later than the call's. -/
theorem mbuf_of {M X B : MachineState} {o c s pt : Word}
    (hp : X.getMem (taTagAt o) = 0#64 → c.toNat * s.toNat < 2 ^ 63 ∧
      ((c.toNat * s.toNat = 0 ∧ X.getMem (taCapAt o) = 0#64 ∧ X.getMem (taPtrAt o) = pt) ∨
        (c.toNat * s.toNat ≠ 0 ∧ X.getMem (taCapAt o) = c ∧
          env.Fresh M X (X.getMem (taPtrAt o)) (c.toNat * s.toNat) ∧
          (X.getMem (taPtrAt o)).toNat % 8 = 0)))
    (ht : X.getMem o = 0#64) (hB : (env.next B).toNat ≤ (env.next M).toNat) :
    MBuf env B X (X.getMem (o + 16#64)) (c.toNat * s.toNat) := by
  rcases (hp ht).2 with ⟨h0, -⟩ | ⟨-, -, ⟨hf1, hf2⟩, hal⟩
  · exact .inl h0
  · exact .inr ⟨hB.trans hf1, hf2, hal⟩

/-- What `try_allocate_in` writes: its result's `24` bytes. -/
theorem ta_out {regs : Reg → Word} {M : MachineState} {o a : Word} (h : regs .x10 = o)
    (ha : TryAllocOut regs M a) : o.toNat ≤ a.toNat ∧ a.toNat < o.toNat + 24 := by
  unfold TryAllocOut InRange at ha; rw [h] at ha; exact ha

end K93

/-- **`I237`** with no phases: the outer buffer's pointer stored at `sp + 0x30`. -/
theorem s93_i237 {ret top : Word} {regs : Reg → Word} {m M0 X : MachineState} {R R' : Reg → Word}
    {P w s n : Word} (hF : Fr env ret top regs m M0 R X) (hR : R' .x2 = sp top)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hw : X.getMem (top + 18446744073709551280#64) = w)
    (hMB : MBuf env M0 X s (16 * n.toNat)) (h8 : R' .x8 = w) (h9 : R' .x9 = 0#64) (h18 : R' .x18 = n)
    (h20 : R' .x20 = s) : I237 env ret top regs m R' (X.setMem (top + 18446744073709551248#64) P) := by
  have a248 : (top + 18446744073709551248#64).toNat = top.toNat - 368 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have a280 : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨hF', hn⟩ := K93.fr_slot P hF hR hlim (b := top + 18446744073709551248#64) (by omega) (by omega)
  refine ⟨M0, hF', ?_, by rw [h20, h18]; exact hMB.grow (by rw [hn]), .inl (by rw [h9]; rfl), ?_⟩
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), hw, h8]
  · rw [h9]; intro j hj; exact absurd hj (by simp)

/-- **`IPh 0`**: the outer buffer's pointer, its capacity, the stream's three words and `ph` stored. -/
theorem s93_iph {ret top : Word} {regs : Reg → Word} {m M0 X : MachineState} {R R' : Reg → Word}
    {P c s c19 n ph : Word} (hF : Fr env ret top regs m M0 R X) (hR : R' .x2 = sp top)
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hMB : MBuf env M0 X s (16 * n.toNat))
    (hP : MBuf env M0 X P (24 * ph.toNat)) (hph : ph ≠ 0#64) (h8 : R' .x8 = 0#64) :
    IPh 0 env ret top regs m R'
      ((((((X.setMem (top + 18446744073709551248#64) P).setMem (top + 18446744073709551208#64) c).setMem
        (top + 18446744073709551216#64) s).setMem (top + 18446744073709551224#64) c19).setMem
          (top + 18446744073709551232#64) n).setMem (top + 18446744073709551240#64) ph) := by
  have ad : ∀ c : Nat, 18446744073709551200 ≤ c → c ≤ 18446744073709551264 →
      (top + BitVec.ofNat 64 c).toNat = top.toNat - (2 ^ 64 - c) := fun c h1 h2 => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨F1, n1⟩ := K93.fr_slot P hF hR hlim (b := top + 18446744073709551248#64)
    (by rw [ad _ (by omega) (by omega)]; omega) (by rw [ad _ (by omega) (by omega)]; omega)
  obtain ⟨F2, n2⟩ := K93.fr_slot c F1 hR hlim (b := top + 18446744073709551208#64)
    (by rw [ad _ (by omega) (by omega)]; omega) (by rw [ad _ (by omega) (by omega)]; omega)
  obtain ⟨F3, n3⟩ := K93.fr_slot s F2 hR hlim (b := top + 18446744073709551216#64)
    (by rw [ad _ (by omega) (by omega)]; omega) (by rw [ad _ (by omega) (by omega)]; omega)
  obtain ⟨F4, n4⟩ := K93.fr_slot c19 F3 hR hlim (b := top + 18446744073709551224#64)
    (by rw [ad _ (by omega) (by omega)]; omega) (by rw [ad _ (by omega) (by omega)]; omega)
  obtain ⟨F5, n5⟩ := K93.fr_slot n F4 hR hlim (b := top + 18446744073709551232#64)
    (by rw [ad _ (by omega) (by omega)]; omega) (by rw [ad _ (by omega) (by omega)]; omega)
  obtain ⟨F6, n6⟩ := K93.fr_slot ph F5 hR hlim (b := top + 18446744073709551240#64)
    (by rw [ad _ (by omega) (by omega)]; omega) (by rw [ad _ (by omega) (by omega)]; omega)
  have hn : (env.next X).toNat ≤ (env.next ((((((X.setMem (top + 18446744073709551248#64) P).setMem
      (top + 18446744073709551208#64) c).setMem (top + 18446744073709551216#64) s).setMem
        (top + 18446744073709551224#64) c19).setMem (top + 18446744073709551232#64) n).setMem
          (top + 18446744073709551240#64) ph)).toNat := by
    rw [n6, n5, n4, n3, n2, n1]
  have hph0 : 0 < ph.toNat := by
    rcases Nat.eq_zero_or_pos ph.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by rw [h]; rfl)) hph
    · exact h
  refine ⟨M0, F6, ⟨?_, ?_⟩, by rw [h8]; rfl, ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  · simp only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq, ne_eq, BitVec.add_right_inj,
      not_false_eq_true, BitVec.reduceEq]
    exact hMB.grow hn
  · simp only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq, ne_eq, BitVec.add_right_inj,
      not_false_eq_true, BitVec.reduceEq]
    exact hP.grow hn
  · simp only [MachineState.getMem_setMem_eq]
    exact hph0

/-- **`S93`**: from `I93`, the number of phases, the outer `try_allocate_in`, then `IPh 0` or `I237`, or the
    abort. -/
theorem s93 (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needH : Nat} (hnA : 416 + needA ≤ need) (hnH : 416 + needH ≤ need)
    (hta : TryAllocRv64SpecT env p L.tryAllocateInInVerifierRv64.idx needA)
    (hhe : Aborts env p L.handleError.idx needH) : S93 env p i need := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have g1 : Goes env p i Q ret top rest regs m 262 (IPh 0) := houts (262, IPh 0) (by simp)
  have g2 : Goes env p i Q ret top rest regs m 474 I237 := houts (474, I237) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨M0, hFr, hMB, h10, hq1, hq2, hq3⟩ := hI
  obtain ⟨-, -, hend⟩ := hC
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
  have a272 := K93.e272 (by omega : 416 ≤ top.toNat)
  have hW' : Windows env (top + 18446744073709551200#64) M := (hW.after hM.2.1 hM.1.1).callee (by omega)
  have h10' : (R .x10).toNat ≠ 0 := fun h => h10 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  have hq8 : (R .x11 + 8#64).toNat = (R .x11).toNat + 8 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hl1 : (R .x10 + 18446744073709551615#64).toNat = (R .x10).toNat - 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e8 : top + 18446744073709551272#64 + 8#64 = top + 18446744073709551280#64 := by rw [BitVec.add_assoc]; rfl
  have hne : top + 18446744073709551280#64 ≠ top + 18446744073709551272#64 := by
    rw [ne_eq, BitVec.add_right_inj]; decide
  obtain ⟨hF2, hn2⟩ := K93.fr_reader2 hFr hFr.1 hlim (q := R .x11 + 8#64) (l := R .x10 + 18446744073709551615#64)
    (readerB_of (by omega) (by omega) (by omega)
      (by rw [MachineState.getMem_setMem_ne hne.symm, MachineState.getMem_setMem_eq])
      (by rw [e8, MachineState.getMem_setMem_eq]) (by omega) (by omega) (by omega) (by omega))
  have hG2 := hF2.2.2.2.2.1
  rv_introT hR
  rv_symT hp stop [262, 474] with [hL, hlim] using [hta, hhe]
  all_goals try (first | omega | (simp only [tryAllocBytes, BitVec.toNat_ofNat]; omega))
  · exact hret1_14.2.1
  all_goals
    have hF1 := K93.fr_call hF2 hFr.1 hlim hret1_14
      (fun a ha => by have := K93.ta_out (o := top + 18446744073709551432#64) rfl ha; omega)
      (fun a ha ho => hret1_14.getMem_above (by omega) (BitVec.le_def.1 ha) ho) hret1_18 hret1_15
    have hP := K93.mbuf_of hret1_16 hc_1 hG2.1
    rw [show (24#64 : Word).toNat = 24 from rfl, Nat.mul_comm,
      show top + 18446744073709551432#64 + 16#64 = top + 18446744073709551448#64 by rw [BitVec.add_assoc]; rfl]
      at hP
  · have a280 : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    refine g2 _ _ (s93_i237 (w := R .x10 + 18446744073709551615#64) hF1 ?_ hlim ?_
      (hMB.grow (by rw [← hn2]; exact hret1_14.1)) ?_ ?_ ?_ ?_)
    · rw [Tactic.rf_get_x2]
    · rw [hret1_14.getMem_above (by omega) (by rw [a280]; omega)
        (fun ho => by have := K93.ta_out (o := top + 18446744073709551432#64) rfl ho; omega),
        MachineState.getMem_setMem_eq]
    · rw [Tactic.rf_get_x8]
    · rw [Tactic.rf_get_x9]; exact hc
    · rw [Tactic.rf_get_x18]
    · rw [Tactic.rf_get_x20]
  · refine g1 _ _ (s93_iph hF1 ?_ hlim (hMB.grow (by rw [← hn2]; exact hret1_14.1)) hP hc ?_)
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]

end Rv64mc.Proof.MainT

/-- info: 'Rv64mc.Proof.MainT.s93' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainT.s93
