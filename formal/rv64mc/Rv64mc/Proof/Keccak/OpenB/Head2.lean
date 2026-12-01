/-
  Rv64mc.Proof.Keccak.OpenB.Head2

  The slots' `eq_kernel` of six coordinates (`p158B`: the slot's buffer `Placed` by `hdr_placed`, its length `64`),
  the row's `memset` (`p172B`), `sumcheck`'s `Err` (`e360B`) and the return (`ret_okB`) of `keccak::open`'s no-abort
  proof (`OpenB`); `open`'s postcondition with no abort (`PostB`: `OpenT.PostT` and `PostX`, the slot's length `6`
  and no ground challenge waiting unless `Err`). `ret_okB` takes `PostX` apart from `OpenT.PostT` in its continuation,
  so that the executor does not try it at the return.

  ## Main definitions

  * `S172B`, `PostX`, `PostB`

  ## Main results

  * `hdr_placed`, `p158B`, `p172B`, `ret_okB`, `e360B`
-/

import Rv64mc.Proof.Keccak.OpenB.Head

namespace Rv64mc.Proof.Keccak.OpenB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.SumcheckRoundPolyT (HdrV)
open Rv64mc.Proof.Keccak.OpenT (Ctx BaseM CntW S158 S172 fr base_call sponge_keep slot_in keepW keepV sret24
  base_slot' next_setMem_frame vec_keep3 vecT_hdr)
open Rv64mc.Gen.Verifier.Keccak.Open (Link tmpl)

/-- A callee's result slot (`SretVecOut`, `SretOut`) as an `InRange` of its address. -/
local macro "sout " h:ident : tactic =>
  `(tactic| (simp only [SretVecOut, Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
    Layouts.Vec.byteSize] at $h:ident; exact $h:ident))

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A vector's buffer of `l` elements `Placed`, from its header (`HdrV`), `NEXT` no lower. -/
theorem hdr_placed {env : Env} {M X : MachineState} {c q l : Word} (hv : HdrV env M c q l)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) : l.toNat = 0 ∨ Runtime.WinB.Placed env X q (16 * l.toNat) := by
  rcases hv.1 with h0 | ⟨-, hl, -⟩
  · have := hv.2.2; omega
  · unfold Env.Live at hl
    unfold Runtime.WinB.Placed
    have := hv.2.2
    omega

/-- `OpenT.S172`, `HW`, the segments' length `2` at `sp + 0x88`, the slots' `64` at `sp + 0xa0`, the slot's `6` at
    `sp + 0x30`. -/
def S172B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  S172 env ret top regs m R M ∧ HW top regs M ∧ M.getMem (top + 18446744073709550456#64) = 2#64 ∧
    M.getMem (top + 18446744073709550480#64) = 64#64 ∧ M.getMem (top + 18446744073709550368#64) = 6#64

set_option rv_sym.heap true in
/-- The slot's pointer and length into the frame, the slots' `eq_kernel` with no abort (`OpenT.p158`): six
    coordinates, the slot's buffer live. -/
theorem p158B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 1296 + needE ≤ need) (hek : EkW env p L.eqKernel.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hok : ∀ R M, S172B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 172, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S158B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 158, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hv, hB, hK, hS, hG⟩, h18, hH, h88, hN⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have htop : 1296 ≤ top.toNat := by omega
  have hsl : Multilinear.EqKernelT.SliceT env (R .x19) (R .x18).toNat :=
    Keccak.TryFromFnT.SliceT.of_buf hv.1 hnM hv.2.2
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hv (And.intro hK (And.intro hS (And.intro hG (And.intro hsl
    (And.intro h18 (And.intro hH (And.intro h88 hN)))))))))
  clear hB hv hK hS hG hsl h18 hH h88 hN
  rv_symT hp stop [172] with [hL, hlim] using [hek]
  all_goals
    obtain ⟨hB, hv, hK, hS, hG, hsl, h18, hH, h88, hN⟩ := hX.down
    have hn2 : (env.next M).toNat ≤ (env.next ((M.setMem (top + 18446744073709550360#64) (R .x19)).setMem
        (top + 18446744073709550368#64) (R .x18))).toNat := by
      simp (disch := first | exact hlim | decide) only [next_setMem_frame]; exact le_refl _
  · exact hsl
  · simp only [Multilinear.EqKernelB.eqBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [h18]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    have hfit := hCB.fit
    unfold eq6B at hfit
    omega
  · exact hdr_placed hv hn2
  have b2 := base_slot' (a := top + 18446744073709550368#64) (v := R .x18)
    (base_slot' (a := top + 18446744073709550360#64) (v := R .x19) hB hC.tO hlim hnx (by tn) (by tn))
    hC.tO hlim hnx (by tn) (by tn)
  have hk : ∀ c : Word, c ≠ 18446744073709550360#64 → c ≠ 18446744073709550368#64 →
      ((M.setMem (top + 18446744073709550360#64) (R .x19)).setMem (top + 18446744073709550368#64)
        (R .x18)).getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => by
    rw [Transcript.getMem_setMem_off h2, Transcript.getMem_setMem_off h1]
  have hSl : VecT env ((M.setMem (top + 18446744073709550360#64) (R .x19)).setMem (top + 18446744073709550368#64)
      (R .x18)) (top + 18446744073709550352#64) 16 := by
    refine vecT_hdr (Or.inr ⟨by tn, by have := hW.top_le; tn⟩) (by tn) ?_
    simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off,
      MachineState.getMem_setMem_eq]
    exact ⟨hv.1.mono hn2, hv.2⟩
  have hG2 := vec_keep3 hG hn2 (hk _ (by decide) (by decide))
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hk _ (by decide) (by decide))
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hk _ (by decide) (by decide))
  obtain ⟨hB1, rd⟩ := base_call b2 hC hlim hret1_14 hret1_25 hret1_15 (fun a ha => .inl (slot_in (k := 1152)
    (c := 18446744073709550464#64) (n := 24) (by decide) (by decide) (by decide) htop (by sout ha)).2)
    keep1_1 (sponge_keep b2 hC hlim (fun a h1 h2 => keep1_2 a h1 h2) fun a ha => .inl (slot_in (k := 1152)
      (c := 18446744073709550464#64) (n := 24) (by decide) (by decide) (by decide) htop (by sout ha)).2)
  have rd' : ∀ a : Word, top.toNat - 1296 ≤ a.toNat → (a.toNat < top.toNat - 1152 ∨ top.toNat - 1152 + 24 ≤ a.toNat)
      → m1.getMem a = ((M.setMem (top + 18446744073709550360#64) (R .x19)).setMem (top + 18446744073709550368#64)
        (R .x18)).getMem a := fun a h1 h2 =>
    rd a h1 fun h => by
      have := (sret24 (k := 1152) (c := 18446744073709550464#64) (by simp only [Lprog.updReg_apply, Tactic.rf,
        reduceCtorEq, ↓reduceIte]) (by decide) htop (by decide) h)
      omega
  have hn1 := hret1_14.1
  have k68 := keepW (k := 1192) (c := 18446744073709550424#64) (by decide) (by decide) htop rd' (by omega)
  have k38 := keepW (k := 1240) (c := 18446744073709550376#64) (by decide) (by decide) htop rd' (by omega)
  have k60 := keepW (k := 1200) (c := 18446744073709550416#64) (by decide) (by decide) htop rd' (by omega)
  have k88 := keepW (k := 1160) (c := 18446744073709550456#64) (by decide) (by decide) htop rd' (by omega)
  have k30 := keepW (k := 1248) (c := 18446744073709550368#64) (by decide) (by decide) htop rd' (by omega)
  rw [hk _ (by decide) (by decide)] at k68 k38 k60 k88
  rw [MachineState.getMem_setMem_eq] at k30
  have hg := keep1_2 _ (tag_lt hC b2 htop) fun h => tag_notIn (c := 18446744073709550464#64) (n := 24) hC b2 hlim
    (by decide) (by decide) (by sout h)
  rw [tag_store hC hB hlim (by decide), tag_store hC hB hlim (by decide)] at hg
  have h22 := hret1_22
  rw [h18, Runtime.VecHdrT.vecLen_eq] at h22
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h22
  exact hok _ _ ⟨⟨⟨rfl, rfl, rfl⟩, hB1, k68.trans hK, k38.trans hS,
    keepV (k := 1264) hSl (by decide) (by decide) htop hn1 rd' (by omega),
    keepV (k := 1176) hG2 (by decide) (by decide) htop hn1 rd' (by omega),
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩⟩, hw_keep hH k60 hg, k88.trans h88, h22,
    k30.trans h18⟩

set_option rv_sym.heap true in
/-- The row's `memset` (`OpenT.p172`), `S172B` kept. -/
theorem p172B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 1296 + needS ≤ need)
    (hms : Runtime.MemsetT.MemsetSafeT env p L.memset.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, S172B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 182, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S172B env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 172, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hK, hS, h1, h2, h3⟩, hH, h88, ha0, h30⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  have htop : 1296 ≤ top.toNat := by omega
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hK (And.intro hS (And.intro h1 (And.intro h2 (And.intro h3
    (And.intro hH (And.intro h88 (And.intro ha0 h30)))))))))
  clear hB hK hS h1 h2 h3 hH h88 ha0 h30
  rv_symT hp stop [182] with [hL, hlim] using [hms]
  obtain ⟨hB, hK, hS, h1, h2, h3, hH, h88, ha0, h30⟩ := hX.down
  have hro : ∀ a, CopyOut (updReg (Tactic.rf (R .x0) L.s4.hi (top + 18446744073709550320#64) (R .x3) (R .x4)
      (R .x5) (R .x6) (R .x7) (regs .x14) (R .x9) (top + 18446744073709550488#64) (0#64) (1024#64) (R .x13)
      (R .x14) (R .x15) (R .x16) (R .x17) (R .x18) (R .x19) (R .x20) (R .x21) (R .x22) (regs .x11) (R .x24)
      (R .x25) (R .x26) (R .x27) (R .x28) (R .x29) (R .x30) (R .x31)) .x1 (L.base + 364#64)) M a →
      top.toNat - 1128 ≤ a.toNat ∧ a.toNat < top.toNat - 104 := fun a h =>
    OpenT.row_out (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) htop hal h
  obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_17 hret1_15 (fun a ha => .inl
    (OpenT.in_frame (hro a ha) (by decide))) keep1_1
    (sponge_keep hB hC hlim (fun a h1 h2 => keep1_2 a h1 h2) fun a ha => .inl (OpenT.in_frame (hro a ha) (by decide)))
  have rd' : ∀ a : Word, top.toNat - 1296 ≤ a.toNat → (a.toNat < top.toNat - 1128 ∨ top.toNat - 104 ≤ a.toNat) →
      m1.getMem a = M.getMem a := fun a h1 h2 => rd a h1 fun h => OpenT.not_in h2 (hro a h)
  have hn1 := hret1_14.1
  have hg := keep1_2 _ (tag_lt hC hB htop) fun h => by
    have := hro _ h
    have hlay := env.layout
    have h1 := hC.tO.1.1
    simp only [Layouts.Transcript.byteSize] at h1
    omega
  exact hok _ _ ⟨⟨⟨rfl, rfl, rfl⟩, hB1,
    (keepW (k := 1192) (c := 18446744073709550424#64) (by decide) (by decide) htop rd' (by omega)).trans hK,
    (keepW (k := 1240) (c := 18446744073709550376#64) (by decide) (by decide) htop rd' (by omega)).trans hS,
    keepV (k := 1264) h1 (by decide) (by decide) htop hn1 rd' (by omega),
    keepV (k := 1176) h2 (by decide) (by decide) htop hn1 rd' (by omega),
    keepV (k := 1152) h3 (by decide) (by decide) htop hn1 rd' (by omega)⟩,
    hw_keep hH (keepW (k := 1200) (c := 18446744073709550416#64) (by decide) (by decide) htop rd' (by omega)) hg,
    (keepW (k := 1160) (c := 18446744073709550456#64) (by decide) (by decide) htop rd' (by omega)).trans h88,
    (keepW (k := 1136) (c := 18446744073709550480#64) (by decide) (by decide) htop rd' (by omega)).trans ha0,
    (keepW (k := 1248) (c := 18446744073709550368#64) (by decide) (by decide) htop rd' (by omega)).trans h30⟩

/-- What `open`'s no-abort postcondition adds to `OpenT.PostT`: unless the result holds `Err`, the slot's challenges
    have `6` elements and no ground challenge waits. -/
def PostX (regs : Reg → Word) (m' : MachineState) : Prop :=
  m'.getMem (regs .x10) ≠ 18446744073709551615#64 →
    m'.getMem (regs .x10 + 16#64) = 6#64 ∧ m'.getMem (regs .x11) = 0#64

/-- **`open`'s no-abort postcondition**: `OpenT.PostT` and `PostX`. -/
def PostB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  OpenT.PostT env regs m r' m' ∧ PostX regs m'

set_option rv_sym.heap true in
/-- **The return** (`OpenT.ret_ok`), `PostX` given apart (`hk` curried, so that the executor does not try it). -/
theorem ret_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (OpenT.PostT env) OpenT.Out ret top regs m r' m' → PostX regs m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1296 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (h2 : regs .x2 = top) :
    ∀ R M, R .x2 = top + 18446744073709550320#64 ∧ BaseM env ret top regs m M ∧
      (M.getMem (regs .x10) ≠ 18446744073709551615#64 → VecT env M (regs .x10) 16) ∧ PostX regs M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 366, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, ⟨hM, hT, hO, hP⟩, hc, hx⟩
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  rv_introT hR
  rv_introT hM
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  rv_symT hp with [hlim]
  refine hk _ _ ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩ hx
  all_goals rv_closeT
  exact hT.1.2.2.2

set_option rv_sym.heap true in
/-- `Err` of `sumcheck` into the result (`OpenT.e360`), to `ret_okB`'s return. -/
theorem e360B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hret : ∀ R M, R .x2 = top + 18446744073709550320#64 ∧ BaseM env ret top regs m M ∧
      (M.getMem (regs .x10) ≠ 18446744073709551615#64 → VecT env M (regs .x10) 16) ∧ PostX regs M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 366, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, (R .x2 = top + 18446744073709550320#64 ∧ R .x9 = regs .x10 ∧ R .x10 = 18446744073709551615#64) ∧
      BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 360, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB⟩
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  rv_introT hR
  rv_symT hp stop [366] with [hlim]
  have ht : (((M.setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) (R .x19)).setMem
      (regs .x10 + 16#64) (R .x18)).getMem (regs .x10) = 18446744073709551615#64 :=
    OpenT.tag_keep (k := 16) (OpenT.tag_keep (k := 8) MachineState.getMem_setMem_eq (by omega) (by omega) (by omega))
      (by omega) (by omega) (by omega)
  exact hret _ _ ⟨rfl, OpenT.base_out3 hB hC hlim, fun h => absurd ht h, fun h => absurd ht h⟩

end Rv64mc.Proof.Keccak.OpenB
