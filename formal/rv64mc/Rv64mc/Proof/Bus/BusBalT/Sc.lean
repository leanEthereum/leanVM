/-
  Rv64mc.Proof.Bus.BusBalT.Sc

  From the batched GKR's return (instruction 100) of `verify_bus_balance` to the claims' closure (instruction 164):
  the GKR's error to the result; the count root's check when `checked` (`BusCountZero`); `log_memory` and
  `log_bytecode` at most the point's length (else `slice_index_fail`); the point's header words to `sp + 0xd8`,
  `sp + 0xf0`, `sp + 0xe8`, the values' pointer to `sp + 0xe0`; `memory = next_scalars(2)` into `sp + 0x1e0`;
  `memory_final` and `bytecode_final` (`next_scalar` twice).

  ## Main definitions

  * `SlOk`, `PtOk`, `SInv`, `St4`, `St3`, `St2`

  ## Main results

  * `sc_mem`, `SlPost.base`, `NssPost.base`, `sc_ok`
-/

import Rv64mc.Proof.Bus.BusBalT.Gk
import Rv64mc.Proof.Runtime.HaltT

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- Reads through `St3`'s stores. -/
local macro "rds" : tactic =>
  `(tactic| simp (disch := decide) only [St3, BitVec.add_assoc, BitVec.reduceAdd, MachineState.getMem_setMem_eq,
    Transcript.getMem_setMem_off])

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- A slice of `l` elements at `q` with some capacity's `VecOk` (`GkrT.SlOk`'s body). -/
def SlOk (env : Env) (M : MachineState) (q l : Word) : Prop := ∃ c, VecOk env M c q l

/-- **The point** (the GKR's `zeta`) by its header words at `sp + 0xd8` (capacity), `sp + 0xf0` (pointer) and
    `sp + 0xe8` (length): `VecOk`, its length at least `log_memory` and `log_bytecode`. -/
def PtOk (env : Env) (top : Word) (m M : MachineState) (a : Word) : Prop :=
  VecOk env M (M.getMem (top + 18446744073709550680#64)) (M.getMem (top + 18446744073709550704#64))
      (M.getMem (top + 18446744073709550696#64)) ∧
    (m.getMem (a + 152#64)).toNat ≤ (M.getMem (top + 18446744073709550696#64)).toNat ∧
    (m.getMem (a + 160#64)).toNat ≤ (M.getMem (top + 18446744073709550696#64)).toNat

/-- At the claims' closure (instruction 164): `GInv`'s registers but the niche, the values' length in `x9`,
    `bytecode_final` in `(x12, x11)`; `BaseM`, `BL3`, the weights, `PtOk`, the values (pointer at `sp + 0xe0`,
    length `x9`) `SlOk`, `memory` at `sp + 0x1e0` a vector of `E`s. -/
def SInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧ R .x23 = regs .x11 ∧
    R .x19 = m.getMem (regs .x11 + 152#64) ∧ R .x18 = m.getMem (regs .x11 + 160#64) ∧
    R .x24 = m.getMem (regs .x11 + 32#64) ∧ R .x26 = m.getMem (regs .x11 + 40#64) ∧
    R .x27 = m.getMem (regs .x11 + 56#64) ∧ R .x20 = m.getMem (regs .x11 + 64#64) ∧
    R .x21 = m.getMem (regs .x11 + 80#64) ∧ R .x25 = m.getMem (regs .x11 + 88#64) ∧
    BaseM env ret top regs m M ∧ BL3 env top m M (regs .x11) ∧
    VecT env M (top + 18446744073709550920#64) 16 ∧ vecLen M (top + 18446744073709550920#64) = 16#64 ∧
    PtOk env top m M (regs .x11) ∧ SlOk env M (M.getMem (top + 18446744073709550688#64)) (R .x9) ∧
    VecT env M (top + 18446744073709550944#64) 16

/-- The four stores after the GKR's checks: the values' pointer to `sp + 0xe0`, the point's header words to
    `sp + 0xd8`, `sp + 0xf0`, `sp + 0xe8`. -/
abbrev St4 (top : Word) (M : MachineState) : MachineState :=
  (((M.setMem (top + 18446744073709550688#64) (M.getMem (top + 18446744073709551224#64))).setMem
    (top + 18446744073709550680#64) (M.getMem (top + 18446744073709551176#64))).setMem
    (top + 18446744073709550704#64) (M.getMem (top + 18446744073709551184#64))).setMem
    (top + 18446744073709550696#64) (M.getMem (top + 18446744073709551192#64))

/-- `memory`'s header moved from `next_scalars`' slot to `sp + 0x1e0`. -/
abbrev St3 (top : Word) (M : MachineState) : MachineState :=
  ((M.setMem (top + 18446744073709550944#64) (M.getMem (top + 18446744073709551176#64))).setMem
    (top + 18446744073709550952#64) (M.getMem (top + 18446744073709551184#64))).setMem
    (top + 18446744073709550960#64) (M.getMem (top + 18446744073709551192#64))

/-- `memory_final` moved from `next_scalar`'s slot to `sp + 0xc8`. -/
abbrev St2 (top : Word) (M : MachineState) : MachineState :=
  (M.setMem (top + 18446744073709550664#64) (M.getMem (top + 18446744073709551184#64))).setMem
    (top + 18446744073709550672#64) (M.getMem (top + 18446744073709551192#64))

/-- **The memory facts at the claims' closure**, from the GKR's return through the stores and the three scalar
    calls. -/
theorem sc_mem (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (h16 : top.toNat % 16 = 0) {M m3 m4 m5 : MachineState}
    (hL3 : BL3 env top m M (regs .x11)) (hWv : VecT env M (top + 18446744073709550920#64) 16)
    (hWl : vecLen M (top + 18446744073709550920#64) = 16#64) (hRes : GkrT.ResOk env M (top + 18446744073709551176#64))
    (htag : ¬ M.getMem (top + 18446744073709551176#64) = 18446744073709551615#64)
    (h19 : m.getMem (regs .x11 + 152#64) ≤ M.getMem (top + 18446744073709551192#64))
    (h18 : m.getMem (regs .x11 + 160#64) ≤ M.getMem (top + 18446744073709551192#64))
    (hF3 : FKeep top (top + 18446744073709551176#64).toNat ((top + 18446744073709551176#64).toNat + 24) (St4 top M)
      m3)
    (hO3 : m3.getMem (top + 18446744073709551176#64) ≠ 18446744073709551615#64 →
      VecT env m3 (top + 18446744073709551176#64) 16)
    (ht3 : ¬ m3.getMem (top + 18446744073709551176#64) = 18446744073709551615#64)
    (hF4 : FKeep top (top + 18446744073709551176#64).toNat ((top + 18446744073709551176#64).toNat + 24) (St3 top m3)
      m4)
    (hF5 : FKeep top (top + 18446744073709551176#64).toNat ((top + 18446744073709551176#64).toNat + 24) (St2 top m4)
      m5)
    (hn3 : (env.next (St4 top M)).toNat ≤ (env.next m3).toNat)
    (hn4 : (env.next (St3 top m3)).toNat ≤ (env.next m4).toNat)
    (hn5 : (env.next (St2 top m4)).toNat ≤ (env.next m5).toNat) :
    BL3 env top m m5 (regs .x11) ∧ VecT env m5 (top + 18446744073709550920#64) 16 ∧
      vecLen m5 (top + 18446744073709550920#64) = 16#64 ∧ PtOk env top m m5 (regs .x11) ∧
      SlOk env m5 (m5.getMem (top + 18446744073709550688#64)) (M.getMem (top + 18446744073709551232#64)) ∧
      VecT env m5 (top + 18446744073709550944#64) 16 := by
  have e4 : env.next (St4 top M) = env.next M := by simp only [St4]; nxf
  have e3 : env.next (St3 top m3) = env.next m3 := by simp only [St3]; nxf
  have e2 : env.next (St2 top m4) = env.next m4 := by simp only [St2]; nxf
  rw [e4] at hn3
  rw [e3] at hn4
  rw [e2] at hn5
  have hG : (top + 18446744073709551176#64).toNat = top.toNat - 1152 + 712 := by tn
  rw [hG] at hF3 hF4 hF5
  -- the frame words below `sp + 0x2c8` from the stores' memory to `m5`, outside `[sp + 0xc8, sp + 0xd8)` and
  -- `[sp + 0x1e0, sp + 0x1f8)`
  have kA : ∀ a b : Nat, top.toNat - 1152 + 216 ≤ a → b ≤ top.toNat - 1152 + 480 →
      FR a b (St4 top M) m5 := fun a b ha hb =>
    ((((((FR.refl.fk hF3 (by omega) (by omega) (.inl (by omega))).set (by tn)).set (by tn)).set (by tn)).fk hF4
      (by omega) (by omega) (.inl (by omega))).set (by tn) |>.set (by tn)).fk hF5 (by omega) (by omega)
      (.inl (by omega))
  have kM : ∀ a b : Nat, top.toNat - 1152 + 248 ≤ a → b ≤ top.toNat → FR a b M (St4 top M) := fun a b ha hb =>
    (((FR.refl.set (by tn)).set (by tn)).set (by tn)).set (by tn)
  have nM5 : (env.next M).toNat ≤ (env.next m5).toNat := by omega
  have hV := hRes htag
  have v1 := GkrT.vecOk_of hV.1
  have v2 := GkrT.vecOk_of hV.2
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at v1 v2
  have r := kA (top.toNat - 1152 + 216) (top.toNat - 1152 + 256) (by omega) (by omega)
  have rd : ∀ c : Word, top.toNat - 1152 + 216 ≤ (top + c).toNat → (top + c).toNat < top.toNat - 1152 + 256 →
      m5.getMem (top + c) = (St4 top M).getMem (top + c) := fun c h1 h2 => r _ h1 h2
  have p0 := rd 18446744073709550680#64 (by tn) (by tn)
  have p1 := rd 18446744073709550704#64 (by tn) (by tn)
  have p2 := rd 18446744073709550696#64 (by tn) (by tn)
  have p3 := rd 18446744073709550688#64 (by tn) (by tn)
  simp only [St4] at p0 p1 p2 p3
  simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off] at p0 p1 p2 p3
  have kB : FR (top.toNat - 1152 + 480) (top.toNat - 1152 + 504) (St3 top m3) m5 :=
    (((FR.refl.fk hF4 (by omega) (by omega) (.inl (by omega))).set (by tn)).set (by tn)).fk hF5 (by omega)
      (by omega) (.inl (by omega))
  have v3 := GkrT.vecOk_of (hO3 ht3)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at v3
  have hM3 : VecT env (St3 top m3) (top + 18446744073709550944#64) 16 :=
    GkrT.vecT_of (.inr ⟨by tn, by tn⟩) (slot_al h16 (by decide)) (by rds) (by rds) (by rds) (v3.mono (by rw [e3]))
  refine ⟨bl3_keep hL3 ((kM _ _ (by omega) (by omega)).trans (kA _ _ (by omega) (by omega))) nM5 hlim,
    ((kM (top.toNat - 1152 + 456) (top.toNat - 1152 + 480) (by omega) (by omega)).trans
      (kA _ _ (by omega) (by omega))).vecT hWv nM5 (by tn) (by tn), ?_,
    ⟨by rw [p0, p1, p2]; exact v1.mono nM5, by rw [p2]; exact BitVec.le_def.1 h19,
      by rw [p2]; exact BitVec.le_def.1 h18⟩, ⟨_, by rw [p3]; exact v2.mono nM5⟩,
    kB.vecT hM3 (by rw [e3]; omega) (by tn) (by tn)⟩
  rw [((kM (top.toNat - 1152 + 456) (top.toNat - 1152 + 480) (by omega) (by omega)).trans
    (kA (top.toNat - 1152 + 456) (top.toNat - 1152 + 480) (by omega)
    (by omega))).len (Layout.FormReprT.vecT_lt hWv) (by tn) (by tn)]
  exact hWl

/-- `SlPost`'s `BaseM`. -/
theorem SlPost.base {r r' : Reg → Word} {M' m' : MachineState} (h : SlPost env ret top regs m r M' r' m') :
    BaseM env ret top regs m m' := by unfold SlPost at h; exact h.1

/-- `NssPost`'s `BaseM`. -/
theorem NssPost.base {r r' : Reg → Word} {M' m' : MachineState} (h : NssPost env ret top regs m r M' r' m') :
    BaseM env ret top regs m m' := by unfold NssPost at h; exact h.1

set_option hygiene false in
/-- An error path of `sc_ok` to `err_ok`, `BaseM` from the last call's post. -/
local macro "xerr" : tactic => `(tactic| (
  refine err_ok env p i L hp hstk (by omega) hW hCX.down hfin _ (by decide) _ _ ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · first
      | exact hX.down.1
      | exact NssPost.base ‹_›
      | exact SlPost.base hret4_16
      | exact SlPost.base hret5_16
      | exact SlPost.base hret7_16
      | exact SlPost.base hret8_16
      | exact SlPost.base hret9_16
      | exact SlPost.base hret10_16
  all_goals first | (intro h; exact absurd h (by decide)) | (intro _; rfl)))

set_option hygiene false in
/-- A `next_scalar` or `next_scalars` call's `SlPre`, `BaseM` through the frame stores before it. -/
local macro "slpre" : tactic => `(tactic| (
  unfold SlPre FSlot
  simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false]
  refine ⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, trivial, ?_⟩
  repeat (apply bs_slot hCX.down.tO hlim (by decide) (by decide))
  first
    | exact hX.down.1
    | exact NssPost.base ‹_›
    | exact SlPost.base hret4_16
    | exact SlPost.base hret7_16
    | exact SlPost.base hret8_16
    | exact SlPost.base hret9_16))

set_option hygiene false in
/-- The claims' closure: `SInv` from `sc_mem` over the three scalar calls' posts. -/
local macro "sfin" h3:ident h4:ident h5:ident f3:ident f4:ident f5:ident : tactic => `(tactic| (
  unfold NssPost at $h3:ident
  unfold SlPost at $h4:ident $h5:ident
  simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at $h3:ident $h4:ident $h5:ident
  obtain ⟨-, hF3, -, hO3⟩ := $h3:ident
  obtain ⟨-, hF4, -⟩ := $h4:ident
  obtain ⟨hB5, hF5, -⟩ := $h5:ident
  obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩ := hY.down
  obtain ⟨-, hL3, hWv, hWl, hRes⟩ := hX.down
  refine hnext _ _ ⟨rfl, rfl, rfl, rfl, y1, y2, y3, y4, y5, y6, y7, y8, hB5,
    sc_mem hlim hW.top_le h16 hL3 hWv hWl hRes (by assumption) (by rw [← y1]; assumption)
      (by rw [← y2]; assumption) hF3 hO3 (by assumption) hF4 hF5 $f3:ident.1 $f4:ident.1 $f5:ident.1⟩))

set_option rv_sym.heap true in
/-- **From the GKR's return to the claims' closure**: `SInv`, an error, or `slice_index_fail`. -/
theorem sc_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needT needF : Nat} (hnS : 1152 + needS ≤ need) (hnT : 1152 + needT ≤ need)
    (hnF : 1152 + needF ≤ need)
    (hns : Transcript.NextScalarT.specT env p L.nextScalar.idx needS)
    (hnss : Transcript.NextScalarsT.specT env p L.nextScalars.idx needT)
    (hsf : Runtime.Aborts env p L.sliceIndexFail.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, ret, top⟩ :: rest, R, M⟩)
    (hnext : ∀ R M, SInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 328, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, GInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 200, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h22, h23, h19, h18, h24, h26, h27, h20, h21, h25, h9, hB, hL3, hWv, hWl, hRes⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hns' := ns_sealed (ret := ret) hns hC.tO hlim hW.top_le
  have hnss' := nss_sealed (ret := ret) hnss hC.tO hlim hW.top_le
  have hsf' : HoldsT env p L.sliceIndexFail.idx needF (fun _ _ => True) (fun _ _ _ _ => False)
      (Stop := AbortStop) := hsf.mono_stop fun _ _ _ _ _ h => h
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x23 = regs .x11 ∧ R .x9 = 18446744073709551615#64 := ⟨h2, h8, h22, h23, h9⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hwT : InWin env (regs .x12) 360 := hB.2.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hL3 (And.intro hWv (And.intro hWl hRes))))
  have hCX := PLift.up hC
  have hY := PLift.up (And.intro h19 (And.intro h18 (And.intro h24 (And.intro h26 (And.intro h27
    (And.intro h20 (And.intro h21 h25)))))))
  clear hB h2 h8 h22 h23 hC hL3 h24 h26 h27 h20 h21 h25 h9 hWv hWl hRes
  rv_introT hR
  rv_symT hp stop [306, 132, 298, 316, 328] with [hL, hlim, hwT, h19, h18] using [hns', hnss', hsf']
  · xerr
  · slpre
  · xerr
  · slpre
  · xerr
  · slpre
  · sfin hret3_16 hret4_16 hret5_16 hret3_14 hret4_14 hret5_14
  · xerr
  · xerr
  · slpre
  · xerr
  · slpre
  · xerr
  · slpre
  · sfin hret8_16 hret9_16 hret10_16 hret8_14 hret9_14 hret10_14
  · xerr

end Rv64mc.Proof.Bus.BusBalT
