/-
  Rv64mc.Proof.Layout.BuildLayoutT.TailOk

  `build_layout` (function 45) at the `Layout`'s stores (label 457, pc 914): the twelve words of the tables' and the
  three vectors' headers copied from `sp + 0x40` to `sp + 0xd8`, then by `memcpy` (sealed for this site, `mc_sealed`)
  into `sret`, the twelve other words stored at `sret + 0x60` on, the return. `LayT` at `sret` follows from the state
  after the outer loop (`SF` at its exit, `Fr` since).

  ## Main definitions

  * `McPre`, `McPost`, `PC`

  ## Main results

  * `mc_sealed`, `cp_ok`, `lay_fin`, `fin_ok`
-/

import Rv64mc.Proof.Layout.BuildLayoutT.TailErr

namespace Rv64mc.Proof.Layout.BuildLayoutT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

/-- `memcpy`'s arguments at label 485, sealed: `sret` (`s`, a caller's 192-byte object above `top`, aligned), the
    source `sp + 0xd8`, 96 bytes. -/
@[irreducible] def McPre (top s : Word) (r : Reg → Word) (_M : MachineState) : Prop :=
  r .x2 = top + 18446744073709551072#64 ∧ r .x10 = s ∧ r .x11 = top + 18446744073709551288#64 ∧ r .x12 = 96#64 ∧
    StackObj top s 192 ∧ s.toNat % 8 = 0

/-- After `memcpy`, sealed: `sret`'s first twelve words those of the source. -/
@[irreducible] def McPost (top s : Word) (_r : Reg → Word) (M : MachineState) (_r' : Reg → Word) (M' : MachineState) :
    Prop :=
  ∀ w, w < 12 →
    M'.getMem (s + BitVec.ofNat 64 (8 * w)) = M.getMem (top + 18446744073709551288#64 + BitVec.ofNat 64 (8 * w))

/-- **`memcpy`'s contract at label 485**, from `McPre` to `McPost`, writing at most `sret`'s first 96 bytes. -/
theorem mc_sealed {p : Lprog (Op Reg) Reg} {j needM : Nat} {top s : Word}
    (hmc : Runtime.MemcpyT.MemcpySpecT env p j needM) (hlim : env.stackLimit.toNat + 544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (h16 : top.toNat % 16 = 0) :
    HoldsT env p j needM (McPre top s) (McPost top s) (fun _ _ b => InRange s 96 b) := by
  have q1 : (top + 18446744073709551072#64).toNat = top.toNat - 544 := top_sub rfl (by omega)
  have q2 : (top + 18446744073709551288#64).toNat = top.toNat - 328 := top_sub rfl (by omega)
  refine Isa.TContract.mono hmc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold McPre at hcp
    obtain ⟨r2, r10, r11, r12, ⟨s1, s2⟩, sa⟩ := hcp
    unfold CopyPreT CopyPre NoWrap OffStack InRange
    rw [r2, r10, r11, r12, q1, q2]
    simp only [BitVec.toNat_ofNat, true_implies]
    refine ⟨⟨by omega, by omega, fun b h1 h2 => by omega⟩, .inr ⟨.inr ⟨by omega, by omega⟩, .inr (by omega),
      inWindow_iff.2 (.inr ⟨by have := hW'.nextAddr_ge; have := env.layout; omega, by omega⟩), .inr (by omega)⟩⟩
  · have hcp := hpre.1.2.2.2.2.1
    unfold McPre at hcp
    obtain ⟨-, r10, r11, r12, ⟨s1, s2⟩, sa⟩ := hcp
    refine ⟨⟨ha, ⟨hf.1, hf.2.1, fun a hna => hf.2.2 a fun hw => hna ?_⟩, hst, ?_⟩, hc⟩
    · rcases hw with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · refine .inr (.inr (.inr ?_))
        unfold CopyOut DwordsOf at h
        rw [r10, r12, show s = s + BitVec.ofNat 64 0 by simp,
          Proof.Transcript.alignToDword_of_aligned (by simpa using sa) rfl (by simp; omega)] at h
        simpa [sa] using h
    · unfold McPost
      obtain ⟨-, hb, -⟩ := hP
      rw [r10, r11, r12] at hb
      intro w hw
      exact Proof.Transcript.getMem_of_bytes (by rw [toNat_add_ofNat (by omega)]; omega)
        (by rw [toNat_add_ofNat (by rw [q2]; omega), q2]; omega) fun k hk => by
          rw [← PairFormT.add_split, ← PairFormT.add_split]; exact hb _ (by simp; omega)

/-- **Before `memcpy`** (label 481): as `OkS`, the twelve words from `sp + 0xd8` those at `sp + 0x40` at the outer
    loop's exit. -/
def PC (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  ∃ M0 MT B hc hp hl, R .x2 = top + 18446744073709551072#64 ∧ R .x22 = regs .x10 ∧ R .x19 = hp ∧ R .x24 = hl ∧
    SF env top ret regs m MT B hc hp hl M0 ∧ Fr env ret top regs m M0 M ∧ BufT env M (R .x9) (R .x8) 24 ∧
    (R .x21).toNat ≤ (R .x9).toNat ∧ (R .x9).toNat * 24 < 2 ^ 63 ∧
    ∀ w, w < 12 → M.getMem (top + 18446744073709551288#64 + BitVec.ofNat 64 (8 * w)) =
      M0.getMem (top + 18446744073709551136#64 + BitVec.ofNat 64 (8 * w))

set_option hygiene false in
/-- `Fr` across a chain of stores into the frame above `sp + 0xa0`. -/
local macro "frs" : tactic => `(tactic| repeat (refine Fr.slot hlim (by decide) (by decide) ?_))

set_option rv_sym.heap true in
/-- **The headers' copy** (labels 457 to 480, pc 914 to 962). -/
theorem cp_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (_hL : L.WF p)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h962 : ∀ R M, PC env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 962, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, OkS env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 914, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨M0, MT, B, hc, hp', hl, r2, r22, r19, r24, hSF, hFr, hb, h21, h9⟩
  have htl := hW.top_le
  have hM := hFr.mem
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  replace hSF := fun _ : True => hSF
  replace hFr := fun _ : True => hFr
  replace hb := fun _ : True => hb
  rv_introT r2
  rv_symT hp stop [962] with [_hL]
  refine h962 _ _ ⟨M0, MT, B, hc, hp', hl, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x22, r22],
    by rw [Tactic.rf_get_x19, r19], by rw [Tactic.rf_get_x24, r24], hSF trivial, by frs; exact hFr trivial, ?_,
    by rw [Tactic.rf_get_x9, Tactic.rf_get_x21]; exact h21, by rw [Tactic.rf_get_x9]; exact h9, ?_⟩
  · rw [Tactic.rf_get_x9, Tactic.rf_get_x8]
    refine (hb trivial).mono ?_
    nxf; exact Nat.le_refl _
  · intro w hw
    interval_cases w <;>
      (simp only [Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd]; rdf
       exact (hFr trivial).lo hlim (by decide) (by decide))

/-- **The `Layout` at `sret`** (`s`) from the state after the outer loop (`SF` at its exit `M0`): its first twelve
    words those of the tables' and the three vectors' headers there, the placements a vector, the heights' header,
    the bytecode and `log_memory` as saved in the frame, every word below `NEXT` at `M0` kept. -/
theorem lay_fin {X M0 MT : MachineState} {ret top s B hc hp hl : Word} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (hs : StackObj top s 192) (hsa : s.toNat % 8 = 0)
    (hSF : SF env top ret regs m MT B hc hp hl M0) (hn : (env.next M0).toNat ≤ (env.next X).toNat)
    (hnx : (env.next X).toNat ≤ env.heapEnd.toNat) (hk : Kb (env.next M0).toNat M0 X)
    (hX : ∀ w, w < 12 → X.getMem (s + BitVec.ofNat 64 (8 * w)) =
      M0.getMem (top + 18446744073709551136#64 + BitVec.ofNat 64 (8 * w)))
    (hpl : VecT env X (s + 96#64) 24) (hhc : X.getMem (s + 120#64) = hc) (hhp : X.getMem (s + 128#64) = hp)
    (hhl : X.getMem (s + 136#64) = hl) (h144 : X.getMem (s + 144#64) = M0.getMem (top + 18446744073709551080#64))
    (h152 : X.getMem (s + 152#64) = M0.getMem (top + 18446744073709551120#64)) :
    LayT env X s (regs .x11) (regs .x12) (min (regs .x14).toNat 6) := by
  obtain ⟨s1, s2⟩ := hs
  obtain ⟨-, hFV, hFW, ⟨hb, hlm, hlc, hc8⟩, ⟨hT, hTw, hTa, hTn, hTm, hTk⟩, ⟨vP, vQ, vC, -⟩⟩ := hSF
  have hlay := env.layout
  have xw : ∀ w, w < 12 → X.getMem (s + BitVec.ofNat 64 (8 * w)) =
      M0.getMem (top + BitVec.ofNat 64 (18446744073709551136 + 8 * w)) := fun w hw => by
    rw [hX w hw, BitVec.add_assoc, ← BitVec.ofNat_add]
  have x0 := xw 0 (by decide)
  have x1 := xw 1 (by decide)
  have x2 := xw 2 (by decide)
  simp only [Nat.reduceMul, Nat.reduceAdd, BitVec.add_zero] at x0 x1 x2
  rw [hFW.2.2.2.2.1] at x0
  rw [hFW.2.2.2.2.2.1] at x1
  rw [hFW.2.2.2.2.2.2] at x2
  have hw : ∀ c, c ≤ 168 → c % 8 = 0 → InWin env (s + BitVec.ofNat 64 c) 24 ∧
      (s + BitVec.ofNat 64 c).toNat % 8 = 0 := fun c hc h8 => by
    have e : (s + BitVec.ofNat 64 c).toNat = s.toNat + c := toNat_add_ofNat (by omega)
    exact ⟨.inr ⟨by omega, by omega⟩, by omega⟩
  have hn' : (env.next MT).toNat ≤ (env.next X).toNat := by omega
  have hkT : Kb (env.next MT).toNat MT X := hTk.trans hk hTm
  have blk : ∀ {h : Word} {n : Nat}, VI env (env.next MT).toNat M0 (hP top) (hQ top) (hC top) h n →
      n = (vecLen M0 h).toNat → BlkV env M0 h := fun hv e => ⟨hv.1, fun j hj => (hv.2.2.2 j (by omega)).1⟩
  have mv : ∀ {h : Word} (w : Nat), w ≤ 9 → BlkV env M0 h →
      h = top + BitVec.ofNat 64 (18446744073709551136 + 8 * w) →
      BlkV env X (s + BitVec.ofNat 64 (8 * w)) := fun w hw' hv eh => by
    obtain ⟨hw1, hw2⟩ := hw (8 * w) (by omega) (by omega)
    refine hv.move hw1 hw2 hn hk ?_ ?_ ?_
    · rw [xw w (by omega), eh]
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * w + 8 = 8 * (w + 1) by ring, xw (w + 1) (by omega), eh,
        BitVec.add_assoc, ← BitVec.ofNat_add]
      ring_nf
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * w + 16 = 8 * (w + 2) by ring, xw (w + 2) (by omega), eh,
        BitVec.add_assoc, ← BitVec.ofNat_add]
      ring_nf
  obtain ⟨w0, a0⟩ := hw 0 (by omega) (by omega)
  simp only [BitVec.add_zero] at w0 a0
  · have hB6 : BufT env X 6#64 B 80 := by
      rcases hTw with h | h
      · exact .inr ⟨h.1, by unfold Env.Live; simp; omega, hTa⟩
      · omega
    refine ⟨⟨vecT_of w0 a0 x0 x1 x2 hB6 (by decide) (by decide), by rw [vecCap_eq, x0], by rw [vecLen_eq, x2], ?_⟩,
      mv 3 (by omega) (blk vP rfl) rfl, mv 6 (by omega) (blk vQ rfl) rfl, mv 9 (by omega) (blk vC rfl) rfl, hpl,
      ⟨?_, ?_⟩, by rw [h144, hFV.1], by rw [h152, hFV.2.2]⟩
    · rw [vecPtr_eq, x1]
      exact hT.keep hTw hTa hTn hn' hkT
    · obtain ⟨w1, a1⟩ := hw 120 (by omega) (by omega)
      exact vecT_of w1 a1 hhc (by rw [BitVec.add_assoc]; exact hhp) (by rw [BitVec.add_assoc]; exact hhl)
        (hb.mono (by omega)) hlc hc8
    · rw [vecLen_eq, BitVec.add_assoc]; exact hhl.symm ▸ hlm

set_option rv_sym.heap true in
/-- **`memcpy` and the last stores** (labels 481 to 502, pc 962 to the return). -/
theorem fin_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM : Nat} (hnM : 544 + needM ≤ need) (hmc : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hpre : PreT env regs m) (h2 : regs .x2 = top)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0) :
    ∀ R M, PC env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 962, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨M0, MT, B, hc, hp', hl, r2, r22, r19, r24, hSF, hFr, hb, h21, h9, hcw⟩
  have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hM := hFr.mem
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hS0 := hM.2.2.1
  have hnM := hM.1.2.1
  have hs := hpre.1
  rw [h2] at hs
  have hsa := hpre.2.1
  have hmcS := mc_sealed (s := regs .x10) hmc hlim htl h16
  replace hSF := fun _ : True => hSF
  replace hFr := fun _ : True => hFr
  replace hb := fun _ : True => hb
  replace hcw := fun _ : True => hcw
  rv_introT r2
  rv_symT hp stop [174] with [hL, hnM] using [hmcS]
  · unfold McPre
    exact ⟨by rw [up1, Tactic.rf_get_x2], by rw [up1, Tactic.rf_get_x10, r22], by rw [up1, Tactic.rf_get_x11],
      by rw [up1, Tactic.rf_get_x12], hs, hsa⟩
  unfold McPost at hret1_16
  simp only [r22]
  obtain ⟨hs1, hs2⟩ := hs
  have hlay := env.layout
  obtain ⟨hn0, hn1, hk1, -⟩ := Fr.get (hFr trivial)
  have hFW := (hSF trivial).2.2.1
  have hsp : (top + 18446744073709551072#64).toNat = top.toNat - 544 := top_sub rfl (by omega)
  have hM1 : Mem env ret top regs m m1 := Runtime.SavedT.MemOk.call (K := 104) hM Runtime.SavedT.slots_le
    (by omega) (by omega) hret1_14 hret1_17 hret1_15
    (fun a ha => .inr (.inr (.inr (by unfold OutT InRange at *; omega))))
    (fun a h1 h2 => keep1_1 a (Tactic.le_of_toNat (by omega)) (by unfold InRange; omega))
  have e : ∀ k, k < 192 → (regs .x10 + BitVec.ofNat 64 k).toNat = (regs .x10).toNat + k := fun k hk =>
    toNat_add_ofNat (by omega)
  have st : ∀ (X : MachineState) (k : Nat) (v : Word), k + 8 ≤ 192 → Mem env ret top regs m X →
      Mem env ret top regs m (X.setMem (regs .x10 + BitVec.ofNat 64 k) v) ∧
        env.next (X.setMem (regs .x10 + BitVec.ofNat 64 k) v) = env.next X := fun X k v hk hX =>
    mem_out h2 hlim hpre (e k (by omega)) hk hX
  have e96 := e 96 (by decide)
  have e104 := e 104 (by decide)
  have e112 := e 112 (by decide)
  have e120 := e 120 (by decide)
  have e128 := e 128 (by decide)
  have e136 := e 136 (by decide)
  have e144 := e 144 (by decide)
  have e152 := e 152 (by decide)
  have e160 := e 160 (by decide)
  have e168 := e 168 (by decide)
  have e176 := e 176 (by decide)
  have e184 := e 184 (by decide)
  have hnA : ∀ k, k < 192 → regs .x10 + BitVec.ofNat 64 k ≠ env.nextAddr := fun k hk =>
    Tactic.ne_of_toNat (by rw [e k hk]; omega)
  have hn1' := hret1_14.1
  have hnx1 := hret1_14.2.1
  refine ret_ok hp hL hk hW hlim h16 _ _ (by rw [Tactic.rf_get_x2]) ?_ fun r' _ => ?_
  · repeat (refine (st _ _ _ (by omega) ?_).1)
    exact hM1
  refine lay_fin hlim ⟨hs1, hs2⟩ hsa (hSF trivial) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp (disch := exact hnA _ (by decide)) only [Tactic.next_setMem]; omega
  · simp (disch := exact hnA _ (by decide)) only [Tactic.next_setMem]; omega
  · intro x hx
    simp (disch := omega) only [get_ne]
    rw [keep1_2 x (.inl (by omega)) (by unfold InRange; omega), hk1 x hx]
  · intro w hw
    have ew := e (8 * w) (by omega)
    simp (disch := omega) only [get_ne]
    rw [hret1_16 w hw, hcw trivial w hw]
  · have hb1 := hb trivial
    have hw : InWin env (regs .x10 + 96#64) 24 := .inr ⟨by omega, by omega⟩
    exact vecT_of hw (by omega) (by rdf) (by rdf) (by rdf) (Runtime.VecReprT.BufT.mono hb1 (by
      simp (disch := exact hnA _ (by decide)) only [Tactic.next_setMem]; omega)) h21 h9
  · rdf; rw [(hFr trivial).lo hlim (by decide) (by decide)]; exact hFW.1
  · rdf; exact r19
  · rdf; exact r24
  · rdf; exact (hFr trivial).lo hlim (by decide) (by decide)
  · rdf; exact (hFr trivial).lo hlim (by decide) (by decide)

end Rv64mc.Proof.Layout.BuildLayoutT
