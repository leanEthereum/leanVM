/-
  Rv64mc.Proof.Keccak.OpenB.Fin

  The parts of `keccak::open`'s no-abort proof (`OpenB`) around the loop nest (`OpenB.Loop`): the entry checks
  (`p182B`, `p194B`, the latter producing `OInvB` at the first segment: `FW` with the segments' length `2` copied to
  `sp + 0x50` and the slots' length `64` in `s6`) and the row's copy and the result's stores (`p326B`, `p338B`, the
  slot's length `6` stored at `result + 0x10`, so `PostX`).

  ## Main definitions

  * `S194B`

  ## Main results

  * `p182B`, `p194B`, `p326B`, `p338B`
-/

import Rv64mc.Proof.Keccak.OpenB.Head2

namespace Rv64mc.Proof.Keccak.OpenB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Field.ESumWinT (TabW)
open Rv64mc.Proof.Keccak.OpenT (Ctx BaseM CntW S172 S194 F326 OInv fr base_call sponge_keep keepW keepV
  base_slot' next_setMem_frame vec_keep3)
open Rv64mc.Gen.Verifier.Keccak.Open (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `OpenT.S194`, `HW`, the segments' length `2` at `sp + 0x88`, the slots' `64` at `sp + 0xa0`, the slot's `6` at
    `sp + 0x30`. -/
def S194B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  S194 env ret top regs m R M ∧ HW top regs M ∧ M.getMem (top + 18446744073709550456#64) = 2#64 ∧
    M.getMem (top + 18446744073709550480#64) = 64#64 ∧ M.getMem (top + 18446744073709550368#64) = 6#64

set_option rv_sym.heap true in
/-- The count and the claim's weights' length (`OpenT.p182`), the words carried. -/
theorem p182B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hfin : ∀ R M, F326B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 326, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, S194B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 194, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S172B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 182, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hK, hS, h1, h2, h3⟩, hH, h88, ha0, h30⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have h64 := OpenT.claim_rdc hB hC (by omega) (c := 64#64) (by decide)
  obtain ⟨w64, a64⟩ := OpenT.claim_dw hC hW (c := 64#64) (by decide) (by decide)
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hK (And.intro hS (And.intro h1 (And.intro h2 (And.intro h3
    (And.intro hH (And.intro h88 (And.intro ha0 h30)))))))))
  clear hB hK hS h1 h2 h3 hH h88 ha0 h30
  rv_symT hp stop [326, 194] with [hlim]
  all_goals obtain ⟨hB, hK, hS, h1, h2, h3, hH, h88, ha0, h30⟩ := hX.down
  · exact hfin _ _ ⟨⟨rfl, hB, hS, h1⟩, h30, hH.2⟩
  all_goals
    have hk : ∀ c : Word, c ≠ 18446744073709550408#64 →
        (M.setMem (top + 18446744073709550408#64) (M.getMem (regs .x14 + 64#64))).getMem (top + c) =
          M.getMem (top + c) := fun c h => Transcript.getMem_setMem_off h
    have hn2 : (env.next M).toNat ≤ (env.next (M.setMem (top + 18446744073709550408#64)
        (M.getMem (regs .x14 + 64#64)))).toNat := by
      simp (disch := first | exact hlim | decide) only [next_setMem_frame]; exact le_refl _
    have kv : ∀ {c : Word}, c ≠ 18446744073709550408#64 → c + 8#64 ≠ 18446744073709550408#64 →
        c + 16#64 ≠ 18446744073709550408#64 → VecT env M (top + c) 16 →
        VecT env (M.setMem (top + 18446744073709550408#64) (M.getMem (regs .x14 + 64#64))) (top + c) 16 :=
      fun h0 h8 h16 hv => vec_keep3 hv hn2 (hk _ h0) (by rw [BitVec.add_assoc]; exact hk _ h8)
        (by rw [BitVec.add_assoc]; exact hk _ h16)
    have hg := tag_store (v := M.getMem (regs .x14 + 64#64)) (X := M) hC hB hlim
      (c := 18446744073709550408#64) (by decide)
  · exact hfin _ _ ⟨⟨rfl, base_slot' hB hC.tO hlim hnx (by tn) (by tn), (hk _ (by decide)).trans hS,
      kv (by decide) (by decide) (by decide) h1⟩, (hk _ (by decide)).trans h30, hg.trans hH.2⟩
  · exact hok _ _ ⟨⟨⟨⟨rfl, rfl, rfl⟩, base_slot' hB hC.tO hlim hnx (by tn) (by tn),
      (hk _ (by decide)).trans hK, (hk _ (by decide)).trans hS, kv (by decide) (by decide) (by decide) h1,
      kv (by decide) (by decide) (by decide) h2, kv (by decide) (by decide) (by decide) h3⟩, rfl,
      fun h => hc_1 (by rw [hK]; exact h), by rw [MachineState.getMem_setMem_eq, h64], by rw [← h64]; exact hc⟩,
      hw_keep hH (hk _ (by decide)) hg, (hk _ (by decide)).trans h88, (hk _ (by decide)).trans ha0,
      (hk _ (by decide)).trans h30⟩

set_option rv_sym.heap true in
/-- The loops' registers and frame words (`OpenT.p194`) to `OInvB` at the first segment: `FW` (the segments' length
    `2` copied to `sp + 0x50`), the slots' length `64` in `s6`. -/
theorem p194B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hok : ∀ R M, OInvB env ret top regs m 0#64 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 210, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S194B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 194, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨hR, hB, hK, hS, h1, h2, h3⟩, h10, hcnt, h58, hw0⟩, hH, h88, ha0, h30⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have h56 := OpenT.claim_rdc hB hC (by omega) (c := 56#64) (by decide)
  obtain ⟨w56, a56⟩ := OpenT.claim_dw hC hW (c := 56#64) (by decide) (by decide)
  have hwt := OpenT.tabW_of_vec hC.cC.2.2.2.2 hnx
  have hwl := OpenT.len16 hC.cC.2.2.2.2
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hwt hwl
  have hsg := OpenT.tabW_of_vec h2 hnM
  have hsl := OpenT.tabW_of_vec h3 hnM
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsg hsl
  have hR' := And.intro hR h10
  rv_introT hR'
  have hX := PLift.up (And.intro hB (And.intro hK (And.intro hS (And.intro h1 (And.intro hwt (And.intro hsg
    (And.intro hsl (And.intro h58 (And.intro hH (And.intro h88 (And.intro ha0 h30)))))))))))
  clear hB hK hS h1 h2 h3 hwt hsg hsl h58 hH h88 ha0 h30
  rv_symT hp stop [210] with [hlim]
  obtain ⟨hB, hK, hS, h1, hwt, hsg, hsl, h58, hH, h88, ha0, h30⟩ := hX.down
  have hk : ∀ c : Word, c ≠ 18446744073709550392#64 → c ≠ 18446744073709550384#64 →
      c ≠ 18446744073709550400#64 →
      (((M.setMem (top + 18446744073709550392#64) (M.getMem (regs .x14 + 56#64))).setMem
        (top + 18446744073709550384#64) (M.getMem (top + 18446744073709550448#64))).setMem
        (top + 18446744073709550400#64) (M.getMem (top + 18446744073709550456#64))).getMem (top + c) =
        M.getMem (top + c) := fun c h1 h2 h3 => by
    rw [Transcript.getMem_setMem_off h3, Transcript.getMem_setMem_off h2, Transcript.getMem_setMem_off h1]
  have hn3 : (env.next M).toNat ≤ (env.next (((M.setMem (top + 18446744073709550392#64)
      (M.getMem (regs .x14 + 56#64))).setMem (top + 18446744073709550384#64)
      (M.getMem (top + 18446744073709550448#64))).setMem (top + 18446744073709550400#64)
      (M.getMem (top + 18446744073709550456#64)))).toNat := by
    simp (disch := first | exact hlim | decide) only [next_setMem_frame]; exact le_refl _
  have e58 := hk 18446744073709550408#64 (by decide) (by decide) (by decide)
  have hpos : (0#64 : Word).toNat < (regs .x16).toNat := by
    have : (regs .x16).toNat ≠ 0 := fun h => hcnt (BitVec.eq_of_toNat_eq (by simpa using h))
    simp only [BitVec.toNat_ofNat]; omega
  have hfc := hCB.fc
  have hwl' := hCB.wl
  refine hok _ _ ⟨⟨rfl, rfl, hpos, by simp, hsl, ?_, ?_, by rw [e58, h58]; exact hw0,
    by rw [e58, h58]; exact hwl,
    base_slot' (a := top + 18446744073709550400#64) (v := M.getMem (top + 18446744073709550456#64))
      (base_slot' (a := top + 18446744073709550384#64) (v := M.getMem (top + 18446744073709550448#64))
        (base_slot' (a := top + 18446744073709550392#64) (v := M.getMem (regs .x14 + 56#64)) hB hC.tO hlim hnx
          (by tn) (by tn)) hC.tO hlim hnx (by tn) (by tn)) hC.tO hlim hnx (by tn) (by tn),
    (hk _ (by decide) (by decide) (by decide)).trans hK, (hk _ (by decide) (by decide) (by decide)).trans hS,
    vec_keep3 h1 hn3 (hk _ (by decide) (by decide) (by decide))
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hk _ (by decide) (by decide) (by decide))
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hk _ (by decide) (by decide) (by decide))⟩,
    ⟨(hk _ (by decide) (by decide) (by decide)).trans hH.1, hfc, ?_, by rw [e58, h58]; exact hwl',
      (hk _ (by decide) (by decide) (by decide)).trans h30, ?_⟩, ?_⟩
  · simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    exact hsg
  · rw [e58, h58]
    simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    rw [h56]; exact hwt
  · rw [MachineState.getMem_setMem_eq, h88]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  · rw [tag_store hC hB hlim (by decide), tag_store hC hB hlim (by decide), tag_store hC hB hlim (by decide)]
    exact hH.2
  · simp only [Tactic.rf]
    rw [ha0]
    decide

set_option rv_sym.heap true in
/-- The row's copy into the result (`OpenT.p326`), the slot's length and the ground tag carried. -/
theorem p326B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 1296 + needC ≤ need)
    (hmc : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, ((R .x2 = top + 18446744073709550320#64 ∧ R .x8 = regs .x10) ∧ BaseM env ret top regs m M ∧
      VecT env M (top + 18446744073709550352#64) 16) ∧ M.getMem (top + 18446744073709550368#64) = 6#64 ∧
      M.getMem (regs .x11) = 0#64 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 338, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, F326B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 326, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, hB, hS, h1⟩, h30, hg⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  rv_introT h2
  have hX := PLift.up (And.intro hB (And.intro h1 (And.intro h30 hg)))
  clear hB h1 h30 hg
  have hmc' := OpenT.cp_sealed hmc
  rv_symT hp stop [338] with [hL, hlim] using [hmc']
  · exact OpenT.cpre_of hC (hW.after hc0 hn0) hlim (le_trans hn0 hnM)
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rw [hS])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
  obtain ⟨hB, h1, h30, hg⟩ := hX.down
  have hwS := hC.wS
  have hlS := hwS.lt
  have hoS := hC.oS.1
  have hlay := env.layout
  have hco : ∀ a, CopyOut (updReg (Tactic.rf (R .x0) L.s7.hi (top + 18446744073709550320#64) (R .x3) (R .x4) (R .x5)
      (R .x6) (R .x7) (M.getMem (top + 18446744073709550376#64)) (R .x9)
      (M.getMem (top + 18446744073709550376#64) + 24#64) (top + 18446744073709550488#64) (1024#64) (R .x13)
      (R .x14) (R .x15) (R .x16) (R .x17) (R .x18) (R .x19) (R .x20) (R .x21) (R .x22) (R .x23) (R .x24) (R .x25)
      (R .x26) (R .x27) (R .x28) (R .x29) (R .x30) (R .x31)) .x1 (L.base + 676#64)) M a →
      (regs .x10).toNat + 24 ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24 + 1024 := fun a h => by
    have e10 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := toNat_add_ofNat (by omega)
    have := Runtime.VecHdrT.copyOut_in (P := regs .x10 + 24#64) (n := 1024)
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rw [hS])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rfl)
      (by rw [e10]; have := hC.aS; omega) h
    rw [e10] at this
    exact this
  obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_19 hret1_15 (fun a ha => .inr (.inl (by
    have := hco a ha; unfold InRange; omega))) keep1_1
    (sponge_keep hB hC hlim (fun a h1 h2 => keep1_2 a h1 h2) fun a ha => .inr (by
      have := hco a ha; unfold InRange; omega))
  have rd' : ∀ a : Word, top.toNat - 1296 ≤ a.toNat →
      (a.toNat < top.toNat ∨ 18446744073709551616 ≤ a.toNat) → m1.getMem a = M.getMem a := fun a h1 h2 =>
    rd a h1 fun h => by
      have := hco a h
      have := a.isLt
      rcases hoS with h3 | h3 <;> omega
  have hg1 := keep1_2 _ (tag_lt hC hB (by omega)) fun h => by
    have := hco _ h
    have hS' := hC.apST
    unfold Apart at hS'
    simp only [Layouts.Transcript.byteSize] at hS'
    omega
  apply hok
  refine ⟨⟨⟨rfl, ?_⟩, hB1, keepV (k := 1264) h1 (by decide) (by decide) (by omega) hret1_14.1 rd' (by omega)⟩,
    (keepW (k := 1248) (c := 18446744073709550368#64) (by decide) (by decide) (by omega) rd' (by omega)).trans h30,
    hg1.trans hg⟩
  show M.getMem _ = _
  exact hS

set_option rv_sym.heap true in
/-- The slot's challenges and the claim into the result (`OpenT.p338`), to `ret_okB`'s return with `PostX`: the
    slot's length `6` stored at `result + 0x10`, the ground tag apart from the result. -/
theorem p338B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hret : ∀ R M, R .x2 = top + 18446744073709550320#64 ∧ BaseM env ret top regs m M ∧
      (M.getMem (regs .x10) ≠ 18446744073709551615#64 → VecT env M (regs .x10) 16) ∧ PostX regs M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 366, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, ((R .x2 = top + 18446744073709550320#64 ∧ R .x8 = regs .x10) ∧ BaseM env ret top regs m M ∧
      VecT env M (top + 18446744073709550352#64) 16) ∧ M.getMem (top + 18446744073709550368#64) = 6#64 ∧
      M.getMem (regs .x11) = 0#64 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 338, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, h1⟩, h30, hg⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro h1 (And.intro h30 hg)))
  clear hB h1 h30 hg
  rv_symT hp stop [366] with [hlim]
  obtain ⟨hB, h1, h30, hg⟩ := hX.down
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hB.1.1.1 hB.1.1.2.1
  have t8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have t16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have e1 := OpenT.rd_S (M := M) (x := regs .x10) (v := M.getMem (top + 18446744073709550352#64))
    (c := 18446744073709550360#64) (k := 1256) hC hlim hnx (Nat.le_refl _) (by omega) (by decide) (by decide)
  rw [e1]
  have e2 := OpenT.rd_S (M := M.setMem (regs .x10) (M.getMem (top + 18446744073709550352#64)))
    (x := regs .x10 + 8#64) (v := M.getMem (top + 18446744073709550360#64)) (c := 18446744073709550368#64)
    (k := 1248) hC hlim hnx (by omega) (by omega) (by decide) (by decide)
  rw [e2, OpenT.rd_S (k := 1248) (c := 18446744073709550368#64) hC hlim hnx (Nat.le_refl _) (by omega) (by decide)
    (by decide)]
  have hv := Transcript.SumcheckT.hdrV_at 18446744073709550352#64 h1
  simp only [BitVec.reduceAdd] at hv
  have hV3 := Transcript.NextScalarsT.vecT_stores (hwS.sub (Nat.le_refl _) (by omega)) haS hv.1 hv.2.1 hv.2.2
  have t1 : (regs .x10 + 1048#64).toNat = (regs .x10).toNat + 1048 := toNat_add_ofNat (by omega)
  have t2 : (regs .x10 + 1056#64).toNat = (regs .x10).toNat + 1056 := toNat_add_ofNat (by omega)
  have hS' := hC.apST
  unfold Apart at hS'
  simp only [Layouts.Transcript.byteSize] at hS'
  apply hret
  refine ⟨rfl, ?_, fun _ => ?_, fun _ => ⟨?_, ?_⟩⟩
  · exact (OpenT.base_out (OpenT.base_out (OpenT.base_out (OpenT.base_out (OpenT.base_out hB hC hlim
      (Nat.le_refl _) (by omega)).1 hC hlim (by omega) (by omega)).1 hC hlim (by omega) (by omega)).1 hC hlim
      (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)).1 hC hlim
      (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)])).1
  · refine vec_keep3 hV3 ?_ ?_ ?_ ?_
    · have n1 : regs .x10 + 1048#64 ≠ env.nextAddr := hwS.ne_next (by omega) (by omega)
      have n2 : regs .x10 + 1056#64 ≠ env.nextAddr := hwS.ne_next (by omega) (by omega)
      rw [Tactic.next_setMem n2, Tactic.next_setMem n1]
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
    exact h30
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    exact hg

end Rv64mc.Proof.Keccak.OpenB
