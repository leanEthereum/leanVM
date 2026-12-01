/-
  Rv64mc.Proof.Layout.BuildLayoutT.TailErr

  `build_layout` (function 45) at the residual's error (label 432, pc 864): `Err`'s three words stored at `sret`,
  the vectors `count`, `pull`, `push` and the tables dropped, then the return. What the drops ask of the state after
  the outer loop (`SF` at its exit, `Fr` since): each vector of `BusBlock`s a buffer with its length (`bufs3`), the
  tables a buffer of six whose `Flushes`' vectors are buffers (`tabs_drop`, `DropTablesT.TablesT`).

  ## Main results

  * `mem_out`, `tabs_drop`, `bufs3`, `err_ok`
-/

import Rv64mc.Proof.Layout.BuildLayoutT.Loop
import Rv64mc.Proof.Runtime.DropTablesT

namespace Rv64mc.Proof.Layout.BuildLayoutT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

/-- **`Mem` across a store into `sret`**, at an offset below its 192 bytes; `NEXT` kept. -/
theorem mem_out {ret top : Word} {regs : Reg → Word} {m M : MachineState} {k : Nat} {a v : Word}
    (h2 : regs .x2 = top) (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (hpre : PreT env regs m)
    (ha : a.toNat = (regs .x10).toNat + k) (hk : k + 8 ≤ 192) (hM : Mem env ret top regs m M) :
    Mem env ret top regs m (M.setMem a v) ∧ env.next (M.setMem a v) = env.next M := by
  obtain ⟨⟨hs1, hs2⟩, -⟩ := hpre
  rw [h2] at hs1
  have hlay := env.layout
  have hx := hM.1.2.1
  have hn : a ≠ env.nextAddr := Tactic.ne_of_toNat (by omega)
  obtain ⟨hF, hc, hS, hsv⟩ := hM
  refine ⟨⟨Tactic.frame_out hF (show InRange (regs .x10) 192 a from ⟨by omega, by omega⟩) hn, by simp [hc],
    Tactic.static_store hS (.inr (by omega)),
    Runtime.SavedT.Saved.keep (K := 104) (by omega) (fun b h1 h2 => ?_) Runtime.SavedT.slots_le hsv⟩,
    Tactic.next_setMem hn⟩
  rw [get_ne (by omega)]

/-- `B + (80 i + c) + o` as one offset. -/
theorem off_add {B : Word} {i c o : Nat} (h : B.toNat + 80 * i + c + o < 2 ^ 64) :
    B + BitVec.ofNat 64 (80 * i + c) + BitVec.ofNat 64 o = B + BitVec.ofNat 64 (80 * i + (c + o)) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega),
    toNat_add_ofNat (by omega)]
  omega

/-- `DropTablesT.TablesT` kept by a memory agreeing below `NEXT`, `NEXT` no lower. -/
theorem tablesT_keep {X Y : MachineState} {B : Word} (h : Runtime.DropTablesT.TablesT env X B 6)
    (hB : B.toNat + 480 ≤ (env.next X).toNat) (hn : (env.next X).toNat ≤ (env.next Y).toNat)
    (hk : ∀ a : Word, a.toNat < (env.next X).toNat → Y.getMem a = X.getMem a) :
    Runtime.DropTablesT.TablesT env Y B 6 := by
  intro i hi
  obtain ⟨b1, b2⟩ := h i hi
  have := (env.next X).isLt
  have e : ∀ c, c ≤ 72 → (B + BitVec.ofNat 64 (80 * i + c)).toNat = B.toNat + (80 * i + c) := fun c hc =>
    toNat_add_ofNat (by omega)
  rw [hk _ (by rw [e 40 (by omega)]; omega), hk _ (by rw [e 32 (by omega)]; omega),
    hk _ (by rw [e 64 (by omega)]; omega), hk _ (by rw [e 56 (by omega)]; omega)]
  exact ⟨b1.mono hn, b2.mono hn⟩

/-- **The tables' drop precondition** from the six tables, their buffer far from the top of memory. -/
theorem tabs_drop {M : MachineState} {B : Word} (h : TabsT env M B) (hB : B.toNat + 1024 < 2 ^ 64) :
    Runtime.DropTablesT.TablesT env M B 6 := by
  intro i hi
  obtain ⟨-, ⟨h1, h2, -⟩, -⟩ := h i hi
  have one : ∀ c, c ≤ 48 → VecT env M (B + BitVec.ofNat 64 (80 * i + 24) + BitVec.ofNat 64 c) 24 →
      BufT env M (M.getMem (B + BitVec.ofNat 64 (80 * i + (24 + c + 16))))
        (M.getMem (B + BitVec.ofNat 64 (80 * i + (24 + c + 8)))) 24 := fun c hc hv => by
    have hb := Runtime.DropSliceT.BufT.of_le (PairFormT.vecT_bufCap hv) (FormReprT.vecT_buf hv).2.1
    rw [vecLen_eq, vecPtr_eq, off_add (c := 24) (o := c) (by omega), off_add (c := 24 + c) (o := 16) (by omega),
      off_add (c := 24 + c) (o := 8) (by omega)] at hb
    exact hb
  refine ⟨one 0 (by omega) (by simpa using h1), one 24 (by omega) ?_⟩
  rw [show BitVec.ofNat 64 24 = 24#64 from rfl]; exact h2

/-- **The three vectors' drop preconditions** after the outer loop: each one's buffer with its length for the
    capacity, from its header in the frame. -/
theorem bufs3 {ret top : Word} {regs : Reg → Word} {m M0 MT M : MachineState} {B hc hp hl : Word}
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (hSF : SF env top ret regs m MT B hc hp hl M0)
    (hFr : Fr env ret top regs m M0 M) :
    BufT env M (M.getMem (top + 18446744073709551176#64)) (M.getMem (top + 18446744073709551168#64)) 48 ∧
      BufT env M (M.getMem (top + 18446744073709551200#64)) (M.getMem (top + 18446744073709551192#64)) 48 ∧
      BufT env M (M.getMem (top + 18446744073709551224#64)) (M.getMem (top + 18446744073709551216#64)) 48 := by
  obtain ⟨-, -, -, -, -, ⟨vP, vQ, vC, -⟩⟩ := hSF
  have hn := (Fr.get hFr).2.1
  have one : ∀ {h : Word} {n : Nat}, VI env (env.next MT).toNat M0 (hP top) (hQ top) (hC top) h n →
      BufT env M0 (vecLen M0 h) (vecPtr M0 h) 48 := fun hv =>
    Runtime.DropSliceT.BufT.of_le (PairFormT.vecT_bufCap hv.1) (FormReprT.vecT_buf hv.1).2.1
  have b1 := one vP
  have b2 := one vQ
  have b3 := one vC
  simp only [vecLen_eq, vecPtr_eq, BitVec.add_assoc, BitVec.reduceAdd] at b1 b2 b3
  rw [hFr.lo hlim (by decide) (by decide), hFr.lo hlim (by decide) (by decide),
    hFr.lo hlim (by decide) (by decide), hFr.lo hlim (by decide) (by decide),
    hFr.lo hlim (by decide) (by decide), hFr.lo hlim (by decide) (by decide)]
  exact ⟨b1.mono hn, b2.mono hn, b3.mono hn⟩

set_option rv_sym.heap true in
/-- **The residual's error** (label 432, pc 864): `Err` at `sret`, the four drops, the return. -/
theorem err_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needT : Nat} (hnB : 544 + needB ≤ need) (hnT : 544 + needT ≤ need)
    (hdb : Runtime.DropSliceT.DropSliceSpecT env 48 p L.dropGlueVecBusBlock.idx needB)
    (hdt : Runtime.DropTablesT.SpecT env p L.dropGlueVecTable.idx needT)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hpre : PreT env regs m) (h2 : regs .x2 = top)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0) :
    ∀ R M, ErrS env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 864, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨M0, MT, B, hc, hp', hl, r2, r22, hSF, hFr⟩
  have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hM := hFr.mem
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hS0 := hM.2.2.1
  have hnM := hM.1.2.1
  obtain ⟨bP, bQ, bC⟩ := bufs3 hlim hSF hFr
  obtain ⟨hMem, hFV, hFW, -, ⟨hT, hTw, hTa, hTn, hTm, hTk⟩, -⟩ := hSF
  obtain ⟨hn0, hn1, hk1, -⟩ := Fr.get hFr
  have hTs : TabsT env M B := hT.keep hTw hTa hTn (by omega) (hTk.trans hk1 (by omega))
  have hTd := tabs_drop hTs (by have := env.heapEnd.isLt; have := env.layout; omega)
  have hB6 : BufT env M 6#64 B 80 := by
    rcases hTw with h | h
    · exact .inr ⟨h.1, by unfold Env.Live; simp; omega, hTa⟩
    · have := env.layout; omega
  have hs := hpre.1
  rw [h2] at hs
  replace hMem := fun _ : True => hMem
  replace hFV := fun _ : True => hFV
  replace hFW := fun _ : True => hFW
  replace hTd := fun _ : True => hTd
  replace hT := fun _ : True => hT
  replace hTk := fun _ : True => hTk
  replace hk1 := fun _ : True => hk1
  replace hFr := fun _ : True => hFr
  rv_introT r2
  rv_symT hp stop [174] with [hL, hnB, hnT] using [hdb, hdt]
  rv_symT hp stop [174] with [hL, hnB, hnT] using [hdb, hdt]
  all_goals
    have hs1 := hs.1
    have hs2 := hs.2
    have hlay := env.layout
    obtain ⟨hM1, nS1⟩ := mem_out (k := 0) (a := R .x22) (v := 18446744073709551615#64) h2 hlim hpre
      (by rw [r22]; omega) (by omega) hM
    obtain ⟨hM2, nS2⟩ := mem_out (k := 8) (a := R .x22 + 8#64) (v := R .x8) h2 hlim hpre
      (by rw [r22, toNat_add_ofNat (by omega)]) (by omega) hM1
    obtain ⟨hM3, nS3⟩ := mem_out (k := 16) (a := R .x22 + 16#64) (v := M.getMem (top + 18446744073709551392#64)) h2
      hlim hpre (by rw [r22, toNat_add_ofNat (by omega)]) (by omega) hM2
    have hn1 := hret1_14.1
    rw [nS3, nS2, nS1] at hn1
    have hn2 := hret2_14.1
    have hn3 : (env.next M).toNat ≤ (env.next m3).toNat := by have := hret3_14.1; omega
    have hx22 : (R .x22).toNat = (regs .x10).toNat := by rw [r22]
    have hM48 : M.getMem (top + 18446744073709551144#64) = B := by
      rw [(hFr trivial).lo hlim (by decide) (by decide)]; exact (hFW trivial).2.2.2.2.2.1
    have hM50 : M.getMem (top + 18446744073709551152#64) = 6#64 := by
      rw [(hFr trivial).lo hlim (by decide) (by decide)]; exact (hFW trivial).2.2.2.2.2.2
  · rw [hM50, hM48]; exact hB6.mono hn3
  · rw [hM50, hM48]
    have e8 : (R .x22 + 8#64).toNat = (R .x22).toNat + 8 := toNat_add_ofNat (by rw [r22]; omega)
    have e16 : (R .x22 + 16#64).toNat = (R .x22).toNat + 16 := toNat_add_ofNat (by rw [r22]; omega)
    refine tablesT_keep (hTd trivial) (by omega) hn3 fun a ha => ?_
    rw [keep3_2 a (.inl (by omega)), keep2_2 a (.inl (by omega)), keep1_2 a (.inl (by rw [nS3, nS2, nS1]; exact ha)),
      get_ne (by omega), get_ne (by omega), get_ne (by omega)]
  · obtain ⟨G1, g1⟩ := Mem.callF hlim hM3 hret1_14 hret1_16 hret1_15
    obtain ⟨G2, g2⟩ := Mem.callF hlim G1 hret2_14 hret2_16 hret2_15
    obtain ⟨G3, g3⟩ := Mem.callF hlim G2 hret3_14 hret3_16 hret3_15
    obtain ⟨G4, g4⟩ := Mem.callF hlim G3 hret4_14 hret4_16 hret4_15
    have e8 : (R .x22 + 8#64).toNat = (R .x22).toNat + 8 := toNat_add_ofNat (by rw [r22]; omega)
    have e16 : (R .x22 + 16#64).toNat = (R .x22).toNat + 16 := toNat_add_ofNat (by rw [r22]; omega)
    refine ret_ok hp hL hk hW hlim h16 _ _ (by rw [Tactic.rf_get_x2]) G4 fun r' h => absurd ?_ h
    rw [g4 _ (by omega), g3 _ (by omega), g2 _ (by omega), g1 _ (by omega), get_ne (by omega),
      get_ne (by omega), ← r22, MachineState.getMem_setMem_eq]

end Rv64mc.Proof.Layout.BuildLayoutT
