/-
  Rv64mc.Proof.Bus.BusBalT.Ok

  The result's stores of `verify_bus_balance` (instructions 843 to 885): from `OInv` at the side loop's exit, the
  claims, the bytecode point, the point, the forms and the totals copied into the result's 120 bytes (through frame
  slots at `sp + 0x2c8`), then the epilogue's `FInv`: `ResOk` from the copies (`vecT_copy`, the elements kept below
  `NEXT`), and `ClaimsFresh` from `OInv`'s `CSep` (`ok_cf`).

  ## Main results

  * `busForms_keep`, `claims_copy`, `ok_lo`, `ok_cf`, `ok_ok`
-/

import Rv64mc.Proof.Bus.BusBalT.Cuts
import Rv64mc.Proof.Bus.BusBalT.Fin
import Rv64mc.Proof.Bus.BusBalT.Keep
import Rv64mc.Proof.Bus.BusBalT.SideK

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- A read at `t` through a store at `t + d`, `d ≠ 0`. -/
theorem rd_r0 {X : MachineState} {t d v : Word} (hd : d ≠ 0#64) : (X.setMem (t + d) v).getMem t = X.getMem t :=
  MachineState.getMem_setMem_ne fun he => hd ((BitVec.add_right_inj t).1 ((BitVec.add_zero t).trans he)).symm

/-- A read at `t + c` through a store at `t`, `c ≠ 0`. -/
theorem rd_0r {X : MachineState} {t c v : Word} (hc : c ≠ 0#64) :
    (X.setMem t v).getMem (t + c) = X.getMem (t + c) :=
  MachineState.getMem_setMem_ne fun he => hc ((BitVec.add_right_inj t).1 (he.trans (BitVec.add_zero t).symm))

/-- A read in the result at `x + c` through a store into the frame. -/
theorem rd_rf {x : Word} (hS : top.toNat ≤ x.toNat) (hl : x.toNat + 120 ≤ 0xc0000000) (ht : 1152 ≤ top.toNat)
    {X : MachineState} {c d v : Word} (hd : 18446744073709550464 ≤ d.toNat) (hc : c.toNat < 120) :
    (X.setMem (top + d) v).getMem (x + c) = X.getMem (x + c) := by
  refine GkrT.rd_set ?_
  have := d.isLt
  rw [BitVec.toNat_add, BitVec.toNat_add]
  omega

/-- A read at the result's start through a store into the frame. -/
theorem rd_rf0 {x : Word} (hS : top.toNat ≤ x.toNat) (ht : 1152 ≤ top.toNat) {X : MachineState} {d v : Word}
    (hd : 18446744073709550464 ≤ d.toNat) : (X.setMem (top + d) v).getMem x = X.getMem x := by
  refine GkrT.rd_set ?_
  have := d.isLt
  rw [BitVec.toNat_add]
  omega

/-- A memory agreeing with `Y` below `s` still does after a store at or above `s`. -/
theorem low_set {X Y : MachineState} {a v : Word} {s : Nat} (h : ∀ b : Word, b.toNat < s → X.getMem b = Y.getMem b)
    (ha : s ≤ a.toNat) : ∀ b : Word, b.toNat < s → (X.setMem a v).getMem b = Y.getMem b := fun b hb => by
  rw [GkrT.rd_set (by omega)]; exact h b hb

/-- **`bus_forms` kept** by a memory agreeing below `NEXT`, `NEXT` no lower. -/
theorem busForms_keep {Y : MachineState} {q : Word} {n : Nat} (h : BusFormsT env M q n)
    (hn : (env.next M).toNat ≤ (env.next Y).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → Y.getMem b = M.getMem b) : BusFormsT env Y q n := by
  obtain ⟨hq, hE⟩ := h
  refine ⟨hq.imp id fun ⟨a, b, c⟩ => ⟨a, b, by omega⟩, fun i hi => ?_⟩
  obtain ⟨hV, hF⟩ := hE i hi
  have := env.heapEnd.isLt
  have hnx : (env.next M).toNat < 2 ^ 64 := (env.next M).isLt
  rcases hq with h0 | ⟨-, -, hql⟩
  · omega
  have e : (q + BitVec.ofNat 64 (24 * i)).toNat = q.toNat + 24 * i := toNat_add_ofNat (by omega)
  have hk' : ∀ b : Word, (q + BitVec.ofNat 64 (24 * i)).toNat ≤ b.toNat →
      b.toNat < (q + BitVec.ofNat 64 (24 * i)).toNat + 24 → Y.getMem b = M.getMem b := fun b h1 h2 =>
    hk b (by rw [e] at h2; omega)
  have e8 : (q + BitVec.ofNat 64 (24 * i) + 8#64).toNat = q.toNat + 24 * i + 8 := by
    rw [toNat_add_ofNat (by omega), e]
  have e16 : (q + BitVec.ofNat 64 (24 * i) + 16#64).toNat = q.toNat + 24 * i + 16 := by
    rw [toNat_add_ofNat (by omega), e]
  have eP : vecPtr Y (q + BitVec.ofNat 64 (24 * i)) = vecPtr M (q + BitVec.ofNat 64 (24 * i)) := by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]; exact hk' _ (by omega) (by omega)
  have eL : vecLen Y (q + BitVec.ofNat 64 (24 * i)) = vecLen M (q + BitVec.ofNat 64 (24 * i)) := by
    rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq]; exact hk' _ (by omega) (by omega)
  refine ⟨Layout.FormReprT.vecT_keep hV hn hk', ?_⟩
  rw [eP, eL]
  refine Layout.FormReprT.FormsT.keep_below hF ?_ hn hk
  rcases (Layout.FormReprT.vecT_buf hV).1 with h0 | ⟨-, hL, -⟩
  · exact .inl h0
  · unfold Env.Live at hL; exact .inr (by omega)

/-- **The claims' header copied** from `S` to `D`, the claims' points kept below `NEXT`. -/
theorem claims_copy {Y : MachineState} {S D : Word} (h : ClaimsT env M S) (hw : InWin env D 24)
    (hal : D.toNat % 8 = 0) (hn : (env.next M).toNat ≤ (env.next Y).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → Y.getMem b = M.getMem b) (h0 : Y.getMem D = M.getMem S)
    (h8 : Y.getMem (D + 8#64) = M.getMem (S + 8#64)) (h16 : Y.getMem (D + 16#64) = M.getMem (S + 16#64)) :
    ClaimsT env Y D := by
  obtain ⟨hV, hP⟩ := h
  refine ⟨Layout.CloneFormsT.vecT_copy hV hw hal hn h0 h8 h16, fun j hj => ?_⟩
  rw [Runtime.VecHdrT.vecLen_eq, h16, ← Runtime.VecHdrT.vecLen_eq] at hj
  rw [Runtime.VecHdrT.vecPtr_eq, h8, ← Runtime.VecHdrT.vecPtr_eq]
  have hnx : (env.next M).toNat < 2 ^ 64 := (env.next M).isLt
  rcases (Layout.FormReprT.vecT_buf hV).1 with h0' | ⟨-, hL, -⟩
  · omega
  · unfold Env.Live at hL
    have e : (vecPtr M S + BitVec.ofNat 64 (48 * j)).toNat = (vecPtr M S).toNat + 48 * j :=
      toNat_add_ofNat (by have : 48 * j + 48 ≤ (vecLen M S).toNat * 48 := by omega
                          omega)
    exact Layout.FormReprT.vecT_keep (hP j hj) hn fun b h3 h4 => hk b (by
      rw [e] at h4; have : 48 * j + 48 ≤ (vecLen M S).toNat * 48 := by omega
      omega)

/-- 24 bytes of the result at `x + k`: in a window and aligned. -/
theorem res_win {x : Word} {k : Nat} (hw : InWin env x 120) (ha : x.toNat % 8 = 0) (hk : k + 24 ≤ 120)
    (hk8 : k % 8 = 0) : InWin env (x + BitVec.ofNat 64 k) 24 ∧ (x + BitVec.ofNat 64 k).toNat % 8 = 0 := by
  have hl := hw.lt
  have e : (x + BitVec.ofNat 64 k).toNat = x.toNat + k := toNat_add_ofNat (by omega)
  exact ⟨hw.sub (by omega) (by omega), by omega⟩

set_option hygiene false in
/-- Reads in the result through the stores into the frame and the result. -/
local macro "rdr" : tactic => `(tactic| ((try simp only [BitVec.add_assoc, BitVec.reduceAdd]) <;>
  simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off, rd_r0, rd_0r,
    rd_rf hS hl ht, rd_rf0 hS ht]))

/-- **`ResOk` from the result's fifteen words**, copied from `OInv`'s headers, the memory below the stack kept. -/
theorem ok_res {Y : MachineState} {x : Word} (hw : InWin env x 120) (ha : x.toNat % 8 = 0)
    (hCl : ClaimsT env M (top + 18446744073709550968#64)) (hV : VecT env M (top + 18446744073709551040#64) 16)
    (hPt : VecOk env M (M.getMem (top + 18446744073709550680#64)) (M.getMem (top + 18446744073709550704#64))
      (M.getMem (top + 18446744073709550696#64)))
    (hF : VecT env M (top + 18446744073709551128#64) 24)
    (hBF : BusFormsT env M (vecPtr M (top + 18446744073709551128#64))
      (vecLen M (top + 18446744073709551128#64)).toNat)
    (hT : VecT env M (top + 18446744073709551104#64) 16) (hnM : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hlo : ∀ b : Word, b.toNat < env.stackLimit.toNat → Y.getMem b = M.getMem b)
    (r0 : Y.getMem x = M.getMem (top + 18446744073709550968#64))
    (r8 : Y.getMem (x + 8#64) = M.getMem (top + 18446744073709550976#64))
    (r16 : Y.getMem (x + 16#64) = M.getMem (top + 18446744073709550984#64))
    (r24 : Y.getMem (x + 24#64) = M.getMem (top + 18446744073709551040#64))
    (r32 : Y.getMem (x + 32#64) = M.getMem (top + 18446744073709551048#64))
    (r40 : Y.getMem (x + 40#64) = M.getMem (top + 18446744073709551056#64))
    (r48 : Y.getMem (x + 48#64) = M.getMem (top + 18446744073709550680#64))
    (r56 : Y.getMem (x + 56#64) = M.getMem (top + 18446744073709550704#64))
    (r64 : Y.getMem (x + 64#64) = M.getMem (top + 18446744073709550696#64))
    (r72 : Y.getMem (x + 72#64) = M.getMem (top + 18446744073709551128#64))
    (r80 : Y.getMem (x + 80#64) = M.getMem (top + 18446744073709551136#64))
    (r88 : Y.getMem (x + 88#64) = M.getMem (top + 18446744073709551144#64))
    (r96 : Y.getMem (x + 96#64) = M.getMem (top + 18446744073709551104#64))
    (r104 : Y.getMem (x + 104#64) = M.getMem (top + 18446744073709551112#64))
    (r112 : Y.getMem (x + 112#64) = M.getMem (top + 18446744073709551120#64)) :
    ClaimsT env Y x ∧ VecT env Y (x + 24#64) 16 ∧ VecT env Y (x + 48#64) 16 ∧
      (VecT env Y (x + 72#64) 24 ∧ BusFormsT env Y (vecPtr Y (x + 72#64)) (vecLen Y (x + 72#64)).toNat) ∧
      VecT env Y (x + 96#64) 16 := by
  have hlay := env.layout
  have hk : ∀ b : Word, b.toNat < (env.next M).toNat → Y.getMem b = M.getMem b := fun b hb => hlo b (by omega)
  have hn : (env.next M).toNat ≤ (env.next Y).toNat := by
    unfold Env.next; rw [hlo _ (by omega)]
  have w24 := res_win hw ha (k := 24) (by decide) (by decide)
  have w48 := res_win hw ha (k := 48) (by decide) (by decide)
  have w72 := res_win hw ha (k := 72) (by decide) (by decide)
  have w96 := res_win hw ha (k := 96) (by decide) (by decide)
  refine ⟨claims_copy hCl (hw.sub (Nat.le_refl _) (by omega)) ha hn hk r0 (by simpa only [BitVec.add_assoc,
      BitVec.reduceAdd] using r8) (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using r16),
    Layout.CloneFormsT.vecT_copy hV w24.1 w24.2 hn r24 (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using r32)
      (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using r40),
    GkrT.vecT_of w48.1 w48.2 r48 (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using r56)
      (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using r64) (hPt.mono hn),
    ⟨Layout.CloneFormsT.vecT_copy hF w72.1 w72.2 hn r72 (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using r80)
      (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using r88), ?_⟩,
    Layout.CloneFormsT.vecT_copy hT w96.1 w96.2 hn r96
      (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using r104)
      (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using r112)⟩
  have eP : vecPtr Y (x + 72#64) = vecPtr M (top + 18446744073709551128#64) := by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using r80
  have eL : vecLen Y (x + 72#64) = vecLen M (top + 18446744073709551128#64) := by
    rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq]
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using r88
  rw [eP, eL]
  exact busForms_keep hBF hn hk

/-- A frame slot lies at or above the stack's limit. -/
theorem lf (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) {c : Word} (hc1 : 18446744073709550464 ≤ c.toNat)
    (hc2 : c.toNat ≤ 18446744073709551504) : env.stackLimit.toNat ≤ (top + c).toNat :=
  Nat.le_trans (by omega) (slot_nat hlim hc1 hc2).1

/-- A word of the result lies at or above the stack's limit. -/
theorem lr {x : Word} (hS : top.toNat ≤ x.toNat) (hl : x.toNat + 120 ≤ 0xc0000000)
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) {k : Nat} (hk : k < 120) :
    env.stackLimit.toNat ≤ (x + BitVec.ofNat 64 k).toNat := by
  rw [toNat_add_ofNat (by omega)]; omega

/-- The result's start lies at or above the stack's limit. -/
theorem lr0 {x : Word} (hS : top.toNat ≤ x.toNat) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) :
    env.stackLimit.toNat ≤ x.toNat := by omega

/-- The memory after the result's stores (instructions 852 to 884), the result at `x`. -/
abbrev OkMem (top x : Word) (M : MachineState) : MachineState :=
  (((((((((((((((((((((M.setMem (top + 18446744073709551176#64) (M.getMem (top + 18446744073709550968#64))).setMem
    (top + 18446744073709551184#64) (M.getMem (top + 18446744073709550976#64))).setMem
    (top + 18446744073709551192#64) (M.getMem (top + 18446744073709550984#64))).setMem
    (top + 18446744073709551200#64) (M.getMem (top + 18446744073709551040#64))).setMem
    (top + 18446744073709551208#64) (M.getMem (top + 18446744073709551048#64))).setMem
    (top + 18446744073709551216#64) (M.getMem (top + 18446744073709551056#64))).setMem
    (x + 96#64) (M.getMem (top + 18446744073709551104#64))).setMem
    (x + 104#64) (M.getMem (top + 18446744073709551112#64))).setMem
    (x + 112#64) (M.getMem (top + 18446744073709551120#64))).setMem
    (x + 64#64) (M.getMem (top + 18446744073709550696#64))).setMem
    (x + 72#64) (M.getMem (top + 18446744073709551128#64))).setMem
    (x + 80#64) (M.getMem (top + 18446744073709551136#64))).setMem
    (x + 88#64) (M.getMem (top + 18446744073709551144#64))).setMem
    x (M.getMem (top + 18446744073709550968#64))).setMem
    (x + 8#64) (M.getMem (top + 18446744073709550976#64))).setMem
    (x + 16#64) (M.getMem (top + 18446744073709550984#64))).setMem
    (x + 24#64) (M.getMem (top + 18446744073709551040#64))).setMem
    (x + 32#64) (M.getMem (top + 18446744073709551048#64))).setMem
    (x + 40#64) (M.getMem (top + 18446744073709551056#64))).setMem
    (x + 48#64) (M.getMem (top + 18446744073709550680#64))).setMem
    (x + 56#64) (M.getMem (top + 18446744073709550704#64)))

/-- **The result's stores' memory**: `BaseM`, and `ResOk` from `OInv`'s facts. -/
theorem ok_fin (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hB : BaseM env ret top regs m M) (hCl : ClaimsT env M (top + 18446744073709550968#64))
    (hV : VecT env M (top + 18446744073709551040#64) 16)
    (hPt : VecOk env M (M.getMem (top + 18446744073709550680#64)) (M.getMem (top + 18446744073709550704#64))
      (M.getMem (top + 18446744073709550696#64)))
    (hF : VecT env M (top + 18446744073709551128#64) 24)
    (hBF : BusFormsT env M (vecPtr M (top + 18446744073709551128#64))
      (vecLen M (top + 18446744073709551128#64)).toNat)
    (hT : VecT env M (top + 18446744073709551104#64) 16) :
    BaseM env ret top regs m (OkMem top (regs .x10) M) ∧ ResOk env (OkMem top (regs .x10) M) (regs .x10) := by
  have hO := hC.tO
  have hS := hC.hS
  have ht : 1152 ≤ top.toNat := Nat.le_trans (Nat.le_add_left _ _) hlim
  have hl : (regs .x10).toNat + 120 ≤ 0xc0000000 := (hC.lts (Nat.le_trans (Nat.le_add_right _ _) hlim)).1
  have hlay := env.layout
  unfold OkMem
  refine ⟨?_, fun _ => ok_res hC.wS hC.aS hCl hV hPt hF hBF hT hB.1.1.2.1 ?_ (by rdr) (by rdr) (by rdr)
    (by rdr) (by rdr) (by rdr) (by rdr) (by rdr) (by rdr) (by rdr) (by rdr) (by rdr) (by rdr) (by rdr) (by rdr)⟩
  · exact
    (bres hC hlim (k := 56) (by decide) (bres hC hlim (k := 48) (by decide) (bres hC hlim (k := 40) (by decide)
      (bres hC hlim (k := 32) (by decide) (bres hC hlim (k := 24) (by decide) (bres hC hlim (k := 16) (by decide)
      (bres hC hlim (k := 8) (by decide) (bres0 hC hlim (bres hC hlim (k := 88) (by decide) (bres hC hlim (k := 80)
      (by decide) (bres hC hlim (k := 72) (by decide) (bres hC hlim (k := 64) (by decide) (bres hC hlim (k := 112)
      (by decide) (bres hC hlim (k := 104) (by decide) (bres hC hlim (k := 96) (by decide) (bs_slot hO hlim (c :=
      18446744073709551216#64) (by decide) (by decide) (bs_slot hO hlim (c := 18446744073709551208#64) (by decide)
      (by decide) (bs_slot hO hlim (c := 18446744073709551200#64) (by decide) (by decide) (bs_slot hO hlim (c :=
      18446744073709551192#64) (by decide) (by decide) (bs_slot hO hlim (c := 18446744073709551184#64) (by decide)
      (by decide) (bs_slot hO hlim (c := 18446744073709551176#64) (by decide) (by decide) hB)))))))))))))))))))))
  · exact
    (low_set (low_set (low_set (low_set (low_set (low_set (low_set (low_set (low_set (low_set (low_set (low_set
      (low_set (low_set (low_set (low_set (low_set (low_set (low_set (low_set (low_set (fun _ _ => rfl) (lf hlim (c
      := 18446744073709551176#64) (by decide) (by decide))) (lf hlim (c := 18446744073709551184#64) (by decide) (by
      decide))) (lf hlim (c := 18446744073709551192#64) (by decide) (by decide))) (lf hlim (c :=
      18446744073709551200#64) (by decide) (by decide))) (lf hlim (c := 18446744073709551208#64) (by decide) (by
      decide))) (lf hlim (c := 18446744073709551216#64) (by decide) (by decide))) (lr hS hl hlim (k := 96) (by
      decide))) (lr hS hl hlim (k := 104) (by decide))) (lr hS hl hlim (k := 112) (by decide))) (lr hS hl hlim (k :=
      64) (by decide))) (lr hS hl hlim (k := 72) (by decide))) (lr hS hl hlim (k := 80) (by decide))) (lr hS hl hlim
      (k := 88) (by decide))) (lr0 hS hlim)) (lr hS hl hlim (k := 8) (by decide))) (lr hS hl hlim (k := 16) (by
      decide))) (lr hS hl hlim (k := 24) (by decide))) (lr hS hl hlim (k := 32) (by decide))) (lr hS hl hlim (k :=
      40) (by decide))) (lr hS hl hlim (k := 48) (by decide))) (lr hS hl hlim (k := 56) (by decide)))

/-- **The memory below the stack kept** by the result's stores. -/
theorem ok_lo (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) :
    ∀ b : Word, b.toNat < env.stackLimit.toNat → (OkMem top (regs .x10) M).getMem b = M.getMem b := by
  have hS := hC.hS
  have hl : (regs .x10).toNat + 120 ≤ 0xc0000000 := (hC.lts (Nat.le_trans (Nat.le_add_right _ _) hlim)).1
  unfold OkMem
  exact
    (low_set (low_set (low_set (low_set (low_set (low_set (low_set (low_set (low_set (low_set (low_set (low_set
      (low_set (low_set (low_set (low_set (low_set (low_set (low_set (low_set (low_set (fun _ _ => rfl) (lf hlim (c
      := 18446744073709551176#64) (by decide) (by decide))) (lf hlim (c := 18446744073709551184#64) (by decide) (by
      decide))) (lf hlim (c := 18446744073709551192#64) (by decide) (by decide))) (lf hlim (c :=
      18446744073709551200#64) (by decide) (by decide))) (lf hlim (c := 18446744073709551208#64) (by decide) (by
      decide))) (lf hlim (c := 18446744073709551216#64) (by decide) (by decide))) (lr hS hl hlim (k := 96) (by
      decide))) (lr hS hl hlim (k := 104) (by decide))) (lr hS hl hlim (k := 112) (by decide))) (lr hS hl hlim (k :=
      64) (by decide))) (lr hS hl hlim (k := 72) (by decide))) (lr hS hl hlim (k := 80) (by decide))) (lr hS hl hlim
      (k := 88) (by decide))) (lr0 hS hlim)) (lr hS hl hlim (k := 8) (by decide))) (lr hS hl hlim (k := 16) (by
      decide))) (lr hS hl hlim (k := 24) (by decide))) (lr hS hl hlim (k := 32) (by decide))) (lr hS hl hlim (k :=
      40) (by decide))) (lr hS hl hlim (k := 48) (by decide))) (lr hS hl hlim (k := 56) (by decide)))

/-- **`ClaimsFresh` after the result's stores**, from `OInv`'s `CSep`: the claims' and the forms' headers copied,
    the forms' pieces read alike below the stack (`fsep_congr`). -/
theorem ok_cf (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hnM : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hBF : BusFormsT env M (vecPtr M (top + 18446744073709551128#64))
      (vecLen M (top + 18446744073709551128#64)).toNat) (hCs : CSep env top m M) :
    ClaimsFresh env m (OkMem top (regs .x10) M) (regs .x10) := by
  have hS := hC.hS
  have ht : 1152 ≤ top.toNat := Nat.le_trans (Nat.le_add_left _ _) hlim
  have hl : (regs .x10).toNat + 120 ≤ 0xc0000000 := (hC.lts (Nat.le_trans (Nat.le_add_right _ _) hlim)).1
  have hlay := env.layout
  have hlo := ok_lo (M := M) hC hlim
  have hn : (env.next M).toNat ≤ (env.next (OkMem top (regs .x10) M)).toNat := by
    unfold Env.next; rw [hlo _ (by omega)]
  obtain ⟨hp, ⟨W, hFS⟩, hap⟩ := hCs
  have ec : vecCap (OkMem top (regs .x10) M) (regs .x10) = vecCap M (top + 18446744073709550968#64) := by
    rw [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecCap_eq]; unfold OkMem; rdr
  have ep : vecPtr (OkMem top (regs .x10) M) (regs .x10) = vecPtr M (top + 18446744073709550968#64) := by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]; unfold OkMem; rdr
  have efp : vecPtr (OkMem top (regs .x10) M) (regs .x10 + 72#64) = vecPtr M (top + 18446744073709551128#64) := by
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecPtr_eq]; unfold OkMem; rdr
  have efl : vecLen (OkMem top (regs .x10) M) (regs .x10 + 72#64) = vecLen M (top + 18446744073709551128#64) := by
    rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq]; unfold OkMem; rdr
  have hpc := (fsep_congr hFS hBF hn fun c hc => hlo c (by have := (hFS.1 c hc).2; omega)).2.2
  intro _
  refine .inr ⟨by rw [ep]; exact hp, fun b hb => ?_⟩
  rw [efp, efl, hpc] at hb
  rw [ep, ec]
  exact hap b hb

set_option rv_sym.heap true in
/-- **The result's stores**: from `OInv` (instruction 843) to `FInv` at the epilogue (69). -/
theorem ok_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hfin : ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, OInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1686, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, hB, hCl, hV, hPt, hF, hBF, hT, hCs⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hc0 := hB.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hCl (And.intro hV (And.intro hPt (And.intro hF (And.intro hBF
    (And.intro hT hCs)))))))
  clear hB hCl hV hPt hF hBF hT hCs
  have hwS := hC.wS
  have haS := hC.aS
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 := ⟨h2, h8⟩
  clear h2 h8
  rv_introT hR
  rv_symT hp stop [138] with [hlim]
  obtain ⟨hB, hCl, hV, hPt, hF, hBF, hT, hCs⟩ := hX.down
  obtain ⟨b, r⟩ := ok_fin hC hlim hB hCl hV hPt hF hBF hT
  exact hfin _ _ ⟨rfl, b, r, ok_cf hC hlim hB.1.1.2.1 hBF hCs⟩

end Rv64mc.Proof.Bus.BusBalT
