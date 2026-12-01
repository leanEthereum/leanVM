/-
  Rv64mc.Proof.Keccak.OpenT.Head

  The first parts of `keccak::open`'s total proof (`OpenT`): the return (`ret_ok`, instruction 183), `vec![None;
  slot_bits]` (`p90`), the slot's `sumcheck` (`p98`, its `Err` stored by `e360`), the point's suffix length check
  (`p126`), the segments' and the slots' `eq_kernel`s (`p136`, `p158`) and the row's `memset` (`p172`).

  ## Main definitions

  * `CntW`, `S90`, `S98`, `S126`, `S136`, `S158`, `S172`

  ## Main results

  * `ret_ok`, `e360`, `p90`, `p98`, `p126`, `p136`, `p158`, `p172`
-/

import Rv64mc.Proof.Keccak.OpenT.Base

namespace Rv64mc.Proof.Keccak.OpenT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.SumcheckRoundPolyT (HdrV)
open Rv64mc.Gen.Verifier.Keccak.Open (Link tmpl)

/-- A callee's result slot (`SretVecOut`, `SretOut`) as an `InRange` of its address. -/
local macro "sout " h:ident : tactic =>
  `(tactic| (simp only [SretVecOut, Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
    Layouts.Vec.byteSize] at $h:ident; exact $h:ident))

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- The segment count `count` (`a6`) saved at `sp + 0x68`. -/
def CntW (top : Word) (regs : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709550424#64) = regs .x16

/-- The state after the prologue (instruction 45): the stack pointer (`top - 1296`), the result, the transcript, the
    log of the steps, the claim, the value, the slot's bits in `a2`, `BaseM`, `CntW`. -/
def S90 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  (R .x2 = top + 18446744073709550320#64 ∧ R .x9 = regs .x10 ∧ R .x23 = regs .x11 ∧ R .x22 = regs .x12 ∧
    R .x8 = regs .x14 ∧ R .x20 = regs .x17 ∧ R .x19 = regs .x28) ∧ BaseM env ret top regs m M ∧ CntW top regs M

/-- After `vec![None; slot_bits]` (instruction 49): `S90`'s registers, `BaseM`, `CntW`, the vector at
    `sp + 0x78`. -/
def S98 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  (R .x2 = top + 18446744073709550320#64 ∧ R .x9 = regs .x10 ∧ R .x23 = regs .x11 ∧ R .x22 = regs .x12 ∧
    R .x8 = regs .x14 ∧ R .x20 = regs .x17 ∧ R .x19 = regs .x28) ∧ BaseM env ret top regs m M ∧ CntW top regs M ∧
    VecT env M (top + 18446744073709550440#64) 24

set_option rv_sym.heap true in
/-- **The return** (instruction 183): the saved registers back, `PostT` from `BaseM` and the result's tag. -/
theorem ret_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1296 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (h2 : regs .x2 = top) :
    ∀ R M, R .x2 = top + 18446744073709550320#64 ∧ BaseM env ret top regs m M ∧
      (M.getMem (regs .x10) ≠ 18446744073709551615#64 → VecT env M (regs .x10) 16) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 366, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, ⟨hM, hT, hO, hP⟩, hc⟩
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  rv_introT hR
  rv_introT hM
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  rv_symT hp with [hlim]
  exact hT.1.2.2.2

set_option rv_sym.heap true in
/-- `Err` of `sumcheck` into the result (instruction 180), to the return. -/
theorem e360 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 1296 ≤ top.toNat) (hW : Windows env top m) (hC : Ctx env top regs m)
    (hret : ∀ R M, R .x2 = top + 18446744073709550320#64 ∧ BaseM env ret top regs m M ∧
      (M.getMem (regs .x10) ≠ 18446744073709551615#64 → VecT env M (regs .x10) 16) →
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
  refine hret _ _ ⟨rfl, base_out3 hB hC hlim, fun h => absurd ?_ h⟩
  rw [tag_keep (k := 16) (tag_keep (k := 8) MachineState.getMem_setMem_eq (by omega) (by omega) (by omega))
    (by omega) (by omega) (by omega)]

set_option rv_sym.heap true in
/-- `vec![None; slot_bits]` into `sp + 0x78` (instructions 45 to 48), the element at `sp + 0x90`. -/
theorem p90 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 1296 + needE ≤ need)
    (hfe : Runtime.FromElemOptT.FromElemOptSpecT env p L.fromElemGlobal.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, S98 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 98, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S90 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 90, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, hK⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  rv_introT hR
  have hX := PLift.up (And.intro hB hK)
  clear hB hK
  rv_symT hp stop [98] with [hL, hlim] using [hfe]
  obtain ⟨hB, hK⟩ := hX.down
  obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_24 hret1_15 (fun a ha => .inl (slot_in (k := 1176)
    (c := 18446744073709550440#64) (n := 24) (by decide) (by decide) (by decide) (by omega) (by sout ha)).2)
    keep1_1 (sponge_keep hB hC hlim (fun a h1 h2 => keep1_2 a h1 h2) fun a ha => .inl (slot_in (k := 1176)
      (c := 18446744073709550440#64) (n := 24) (by decide) (by decide) (by decide) (by omega) (by sout ha)).2)
  exact hok _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hB1, Eq.trans (by keptS rd) hK,
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩⟩

/-- After the slot's `sumcheck` (instruction 63): the stack pointer, the result, the transcript, the log of the
    steps, the claim, the slot's challenges (`a2`, `s3`, `s2`: capacity, pointer, length), `BaseM`, `CntW`. -/
def S126 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  (R .x2 = top + 18446744073709550320#64 ∧ R .x9 = regs .x10 ∧ R .x23 = regs .x11 ∧ R .x22 = regs .x12 ∧
    R .x8 = regs .x14) ∧ HdrV env M (R .x12) (R .x19) (R .x18) ∧ BaseM env ret top regs m M ∧ CntW top regs M

set_option rv_sym.heap true in
/-- The slot's `sumcheck` into `sp + 0xa8` (instructions 49 to 57), then the branch on its tag: `Err` (180) or
    its challenges in registers (63). -/
theorem p98 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 1296 + needC ≤ need)
    (hsc : Transcript.SumcheckT.specT env p L.sumcheck.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (herr : ∀ R M, (R .x2 = top + 18446744073709550320#64 ∧ R .x9 = regs .x10 ∧ R .x10 = 18446744073709551615#64) ∧
      BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 360, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, S126 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 126, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S98 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 98, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, hK, hV⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hc0 hn0
  have hef := eq_vec24 hV hWM hnM
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hef
  rv_introT hR
  have hX := PLift.up hK
  clear hV hK
  rv_symT hp stop [360, 126] with [hL, hlim] using [hsc]
  · exact hB.2.1.1.2.2.2
  all_goals
    have hK := hX.down
    have hT1 : TranscriptAtT env m1 (regs .x11) :=
      ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
    have hso : ∀ a, Transcript.SumcheckT.Out (updReg (Tactic.rf (R .x0) L.s1.hi (top + 18446744073709550320#64)
        (R .x3) (R .x4) (R .x5) (R .x6) (R .x7) (regs .x14) (regs .x10) (top + 18446744073709550488#64) (regs .x11)
        (regs .x17) (regs .x28) (3#64) (M.getMem (top + 18446744073709550448#64))
        (M.getMem (top + 18446744073709550456#64)) (R .x17) (R .x18) (regs .x28) (regs .x17) (R .x21) (regs .x12)
        (regs .x11) (R .x24) (R .x25) (R .x26) (R .x27) (R .x28) (R .x29) (R .x30) (R .x31)) .x1
        (L.base + 232#64)) M a → ((top.toNat - 1128 ≤ a.toNat ∧ a.toNat < top.toNat - 1128 + 40) ∧
          (top.toNat - 1296 ≤ a.toNat ∧ a.toNat + 104 < top.toNat)) ∨
        InRange (regs .x11) Layouts.Sponge.byteSize a ∨
          a = regs .x11 + BitVec.ofNat 64 Layouts.Transcript.stream_offset := fun a ha => by
      simp only [Transcript.SumcheckT.Out, NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq,
        ↓reduceIte] at ha
      rcases ha with h | h | h
      · exact .inl (slot_in (k := 1128) (c := 18446744073709550488#64) (n := 40) (by decide) (by decide)
          (by decide) (by omega) h)
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_31 hret1_15 (fun a ha => by
      rcases hso a ha with h | h | h
      · exact .inl h.2
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))) keep1_1 hT1.1
    have hK1 : CntW top regs m1 := Eq.trans (rd _ (by rw [fr (k := 1192) (by decide) (by omega)]; omega)
      fun h => by
        rcases hso _ h with h | h | h
        · rw [fr (k := 1192) (by decide) (by omega)] at h; omega
        · exact frame_not_tr hC.tO hlim (le_trans hn0 hnM) (by rw [fr (k := 1192) (by decide) (by omega)]; omega)
            (by rw [fr (k := 1192) (by decide) (by omega)]; omega) (.inl h)
        · exact frame_not_tr hC.tO hlim (le_trans hn0 hnM) (by rw [fr (k := 1192) (by decide) (by omega)]; omega)
            (by rw [fr (k := 1192) (by decide) (by omega)]; omega) (.inr h)) hK
  · exact herr _ _ ⟨⟨rfl, rfl, rfl⟩, hB1⟩
  · have hv := Transcript.SumcheckT.hdrV_at 18446744073709550488#64 (hret1_30 hc).1
    simp only [BitVec.reduceAdd] at hv
    exact hok _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, hv, hB1, hK1⟩

/-- **A frame vector (at `top - k`) kept** when every frame word outside `[lo, hi)` reads as before and the vector
    lies outside it. -/
theorem keepV {env : Env} {M X : MachineState} {top c : Word} {s k lo hi : Nat} (h : VecT env M (top + c) s)
    (hck : c.toNat + k = 18446744073709551616) (hk : k ≤ 1296) (htop : 1296 ≤ top.toNat)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (rd : ∀ a : Word, top.toNat - 1296 ≤ a.toNat → (a.toNat < lo ∨ hi ≤ a.toNat) → X.getMem a = M.getMem a)
    (hd : top.toNat - k + 24 ≤ lo ∨ hi ≤ top.toNat - k) : VecT env X (top + c) s := by
  have e := fr (top := top) hck (by omega)
  exact Layout.FormReprT.vecT_keep h hn fun b h1 h2 => rd b (by omega) (by omega)

/-- **A frame word (at `top - k`) kept** when every frame word outside `[lo, hi)` reads as before. -/
theorem keepW {M X : MachineState} {top c : Word} {k lo hi : Nat}
    (hck : c.toNat + k = 18446744073709551616) (hk : k ≤ 1296) (htop : 1296 ≤ top.toNat)
    (rd : ∀ a : Word, top.toNat - 1296 ≤ a.toNat → (a.toNat < lo ∨ hi ≤ a.toNat) → X.getMem a = M.getMem a)
    (hd : top.toNat - k + 8 ≤ lo ∨ hi ≤ top.toNat - k) : X.getMem (top + c) = M.getMem (top + c) := by
  have e := fr (top := top) hck (by omega)
  exact rd _ (by omega) (by omega)

/-- **A header of three frame words a vector's**, from `HdrV` of the words. -/
theorem vecT_hdr {env : Env} {M : MachineState} {a : Word} (hw : InWin env a 24) (ha : a.toNat % 8 = 0)
    (hv : HdrV env M (M.getMem a) (M.getMem (a + 8#64)) (M.getMem (a + 16#64))) : VecT env M a 16 := by
  obtain ⟨hb, hc, hl⟩ := hv
  have e0 : rvCapAt a = a := BitVec.add_zero a
  refine ⟨hw, ⟨hw.sub (Nat.le_refl _) (by simp only [Layouts.RawVecInner.byteSize]; omega), ha, ?_, ?_⟩, ?_⟩
  · rw [e0]; exact hb
  · rw [e0]; exact hc
  · rw [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecLen_eq]; exact hl

/-- **A suffix of a slice** `[k..]` (`k ≤ l`) a slice (`EqKernelT.SliceT`), at the code's `q + (k << 4)`. -/
theorem suffix_slice {env : Env} {q l k : Word}
    (hs : l.toNat = 0 ∨ (InWin env q (16 * l.toNat) ∧ q.toNat % 8 = 0)) (hk : k.toNat ≤ l.toNat) :
    Multilinear.EqKernelT.SliceT env (q + k <<< 4) (l - k).toNat := by
  have e : (l - k).toNat = l.toNat - k.toNat := by rw [BitVec.toNat_sub_of_le (BitVec.le_def.2 hk)]
  rw [e]
  rcases hs with h0 | ⟨hw, ha⟩
  · exact .inl (by omega)
  · by_cases hz : l.toNat - k.toNat = 0
    · exact .inl hz
    · have hlt := hw.lt
      have e4 : (k <<< 4).toNat = 16 * k.toNat := by
        simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
      have e2 : (q + k <<< 4).toNat = q.toNat + 16 * k.toNat := by rw [BitVec.toNat_add, e4]; omega
      refine .inr ⟨hw.sub (by omega) (by omega), by omega⟩

/-- The result saved at `sp + 0x38`. -/
def SW (top : Word) (regs : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709550376#64) = regs .x10

/-- Before the point's pointer is read (instruction 68): the stack pointer, the transcript, the claim, the point's
    length in `a1`, `pack_bits` in `a0` at most it, the slot's pointer and length in `s3`, `s2`, `BaseM`, `CntW`,
    `SW`, the slot's capacity at `sp + 0x20` (`HdrV`). -/
def S136 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  (R .x2 = top + 18446744073709550320#64 ∧ R .x23 = regs .x11 ∧ R .x8 = regs .x14) ∧
    R .x11 = m.getMem (regs .x14 + 40#64) ∧ R .x10 = regs .x12 + 18446744073709551612#64 ∧ R .x10 ≤ R .x11 ∧
    HdrV env M (M.getMem (top + 18446744073709550352#64)) (R .x19) (R .x18) ∧ BaseM env ret top regs m M ∧
    CntW top regs M ∧ SW top regs M

set_option rv_sym.heap true in
/-- The point's length against `pack_bits` (instructions 63 to 67; short: `slice_index_fail`), the slot's capacity
    and the result into the frame. -/
theorem p126 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needF : Nat} (hnF : 1296 + needF ≤ need)
    (hsf : Aborts env p L.sliceIndexFail.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, S136 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 136, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S126 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 126, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hv, hB, hK⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have h40 := claim_rdc hB hC (by omega) (c := 40#64) (by decide)
  obtain ⟨w40, a40⟩ := claim_dw hC hW (c := 40#64) (by decide) (by decide)
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hv hK))
  clear hB hv hK
  rv_symT hp stop [136] with [hL, hlim] using [hsf]
  obtain ⟨hB, hv, hK⟩ := hX.down
  have hk : ∀ c : Word, c ≠ 18446744073709550352#64 → c ≠ 18446744073709550376#64 →
      ((M.setMem (top + 18446744073709550352#64) (R .x12)).setMem (top + 18446744073709550376#64)
        (regs .x10)).getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => by
    rw [Transcript.getMem_setMem_off h2, Transcript.getMem_setMem_off h1]
  refine hok _ _ ⟨⟨rfl, rfl, rfl⟩, h40, rfl, hc, ?_,
    base_slot' (a := top + 18446744073709550376#64) (v := regs .x10)
      (base_slot' (a := top + 18446744073709550352#64) (v := R .x12) hB hC.tO hlim hnx (by tn) (by tn))
      hC.tO hlim hnx (by tn) (by tn), Eq.trans (hk _ (by decide) (by decide)) hK, ?_⟩
  · have hn2 : (env.next M).toNat ≤ (env.next ((M.setMem (top + 18446744073709550352#64) (R .x12)).setMem
        (top + 18446744073709550376#64) (regs .x10))).toNat := by
      simp (disch := first | exact hlim | decide) only [next_setMem_frame]; exact le_refl _
    rw [Transcript.getMem_setMem_off (by decide), MachineState.getMem_setMem_eq]
    exact ⟨hv.1.mono hn2, hv.2⟩
  · simp (disch := decide) only [SW, MachineState.getMem_setMem_eq]

/-- After the segments' `eq_kernel` (instruction 79): the stack pointer, the transcript, the claim, the slot's
    pointer and length, `BaseM`, `CntW`, `SW`, the slot's capacity (`HdrV`), the segments' vector at `sp + 0x78`. -/
def S158 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  (R .x2 = top + 18446744073709550320#64 ∧ R .x23 = regs .x11 ∧ R .x8 = regs .x14) ∧
    HdrV env M (M.getMem (top + 18446744073709550352#64)) (R .x19) (R .x18) ∧ BaseM env ret top regs m M ∧
    CntW top regs M ∧ SW top regs M ∧ VecT env M (top + 18446744073709550440#64) 16

/-- A callee's `SretOut 24` slot at `top - k` read off its `out'`. -/
theorem sret24 {r : Reg → Word} {M : MachineState} {top c a : Word} {k : Nat} (h10 : r .x10 = top + c)
    (hck : c.toNat + k = 18446744073709551616) (htop : 1296 ≤ top.toNat) (hk : k ≤ 1296)
    (h : Spec.Whir.SretOut Layouts.Vec.byteSize r M a) :
    top.toNat - k ≤ a.toNat ∧ a.toNat < top.toNat - k + 24 := by
  have e := fr (top := top) hck (by omega)
  unfold Spec.Whir.SretOut InRange at h
  rw [h10] at h
  simp only [Layouts.Vec.byteSize] at h
  omega

set_option rv_sym.heap true in
/-- The segments' `eq_kernel` over `claim.point[pack_bits..]` into `sp + 0x78` (instructions 68 to 78), the
    slot's claim into the frame. -/
theorem p136 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 1296 + needE ≤ need)
    (hek : Multilinear.EqKernelT.specT env p L.eqKernel.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, S158 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 158, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S136 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 136, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, h11, h10, hle, hv, hB, hK, hS⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have htop : 1296 ≤ top.toNat := by omega
  have h32 := claim_rdc hB hC (by omega) (c := 32#64) (by decide)
  obtain ⟨w32, a32⟩ := claim_dw hC hW (c := 32#64) (by decide) (by decide)
  have hpt := vec_slice hC.cC.2.2.2.1 hnx
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpt
  have hsl := suffix_slice (q := m.getMem (regs .x14 + 32#64)) (l := m.getMem (regs .x14 + 40#64)) (k := R .x10)
    (hpt.imp_right fun h => h.2) (by rw [← h11]; exact BitVec.le_def.1 hle)
  rw [← h32, ← h11] at hsl
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hv (And.intro hK (And.intro hS hsl))))
  clear hB hv hK hS hpt hsl h11 h10 hle h32
  rv_symT hp stop [158] with [hL, hlim] using [hek]
  all_goals obtain ⟨hB, hv, hK, hS, hsl⟩ := hX.down
  · exact hsl
  have b2 := base_slot' (a := top + 18446744073709550336#64) (v := M.getMem (top + 18446744073709550520#64))
    (base_slot' (a := top + 18446744073709550344#64) (v := M.getMem (top + 18446744073709550512#64)) hB hC.tO hlim
      hnx (by tn) (by tn)) hC.tO hlim hnx (by tn) (by tn)
  obtain ⟨hB1, rd⟩ := base_call b2 hC hlim hret1_14 hret1_24 hret1_15 (fun a ha => .inl (slot_in (k := 1176)
    (c := 18446744073709550440#64) (n := 24) (by decide) (by decide) (by decide) htop (by sout ha)).2)
    keep1_1 (sponge_keep b2 hC hlim (fun a h1 h2 => keep1_2 a h1 h2) fun a ha => .inl (slot_in (k := 1176)
      (c := 18446744073709550440#64) (n := 24) (by decide) (by decide) (by decide) htop (by sout ha)).2)
  have rd' : ∀ a : Word, top.toNat - 1296 ≤ a.toNat → (a.toNat < top.toNat - 1176 ∨ top.toNat - 1176 + 24 ≤ a.toNat)
      → m1.getMem a = ((M.setMem (top + 18446744073709550344#64) (M.getMem (top + 18446744073709550512#64))).setMem
        (top + 18446744073709550336#64) (M.getMem (top + 18446744073709550520#64))).getMem a := fun a h1 h2 =>
    rd a h1 fun h => by
      have := (sret24 (k := 1176) (c := 18446744073709550440#64) (by simp only [Lprog.updReg_apply, Tactic.rf,
        reduceCtorEq, ↓reduceIte]) (by decide) htop (by decide) h)
      omega
  have k20 := keepW (k := 1264) (c := 18446744073709550352#64) (by decide) (by decide) htop rd' (by omega)
  have k68 := keepW (k := 1192) (c := 18446744073709550424#64) (by decide) (by decide) htop rd' (by omega)
  have k38 := keepW (k := 1240) (c := 18446744073709550376#64) (by decide) (by decide) htop rd' (by omega)
  simp (disch := decide) only [Transcript.getMem_setMem_off] at k20 k68 k38
  refine hok _ _ ⟨⟨rfl, rfl, rfl⟩, ?_, hB1, k68.trans hK, k38.trans hS,
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩⟩
  rw [k20]
  have hn1 : (env.next M).toNat ≤ (env.next m1).toNat := by
    have := hret1_14.1
    simp (disch := first | exact hlim | decide) only [next_setMem_frame] at this
    exact this
  exact ⟨hv.1.mono hn1, hv.2⟩

/-- After the slots' `eq_kernel` (instruction 86): the stack pointer, the transcript, the claim, `BaseM`, `CntW`,
    `SW`, the slot's challenges at `sp + 0x20`, the segments' (`sp + 0x78`) and the slots' (`sp + 0x90`) vectors. -/
def S172 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  (R .x2 = top + 18446744073709550320#64 ∧ R .x23 = regs .x11 ∧ R .x8 = regs .x14) ∧ BaseM env ret top regs m M ∧
    CntW top regs M ∧ SW top regs M ∧ VecT env M (top + 18446744073709550352#64) 16 ∧
    VecT env M (top + 18446744073709550440#64) 16 ∧ VecT env M (top + 18446744073709550464#64) 16

set_option rv_sym.heap true in
/-- The slot's pointer and length into the frame, the slots' `eq_kernel` into `sp + 0x90` (instructions 79 to
    85). -/
theorem p158 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 1296 + needE ≤ need)
    (hek : Multilinear.EqKernelT.specT env p L.eqKernel.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, S172 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 172, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S158 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 158, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hv, hB, hK, hS, hG⟩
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
  have hX := PLift.up (And.intro hB (And.intro hv (And.intro hK (And.intro hS (And.intro hG hsl)))))
  clear hB hv hK hS hG hsl
  rv_symT hp stop [172] with [hL, hlim] using [hek]
  all_goals obtain ⟨hB, hv, hK, hS, hG, hsl⟩ := hX.down
  · exact hsl
  have b2 := base_slot' (a := top + 18446744073709550368#64) (v := R .x18)
    (base_slot' (a := top + 18446744073709550360#64) (v := R .x19) hB hC.tO hlim hnx (by tn) (by tn))
    hC.tO hlim hnx (by tn) (by tn)
  have hk : ∀ c : Word, c ≠ 18446744073709550360#64 → c ≠ 18446744073709550368#64 →
      ((M.setMem (top + 18446744073709550360#64) (R .x19)).setMem (top + 18446744073709550368#64)
        (R .x18)).getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => by
    rw [Transcript.getMem_setMem_off h2, Transcript.getMem_setMem_off h1]
  have hn2 : (env.next M).toNat ≤ (env.next ((M.setMem (top + 18446744073709550360#64) (R .x19)).setMem
      (top + 18446744073709550368#64) (R .x18))).toNat := by
    simp (disch := first | exact hlim | decide) only [next_setMem_frame]; exact le_refl _
  have hSl : VecT env ((M.setMem (top + 18446744073709550360#64) (R .x19)).setMem (top + 18446744073709550368#64)
      (R .x18)) (top + 18446744073709550352#64) 16 := by
    refine vecT_hdr (Or.inr ⟨by tn, by have := hW.top_le; tn⟩) (by tn) ?_
    simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off,
      MachineState.getMem_setMem_eq]
    exact ⟨hv.1.mono hn2, hv.2⟩
  have hG2 := vec_keep3 hG hn2 (hk _ (by decide) (by decide))
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hk _ (by decide) (by decide))
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hk _ (by decide) (by decide))
  obtain ⟨hB1, rd⟩ := base_call b2 hC hlim hret1_14 hret1_24 hret1_15 (fun a ha => .inl (slot_in (k := 1152)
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
  rw [hk _ (by decide) (by decide)] at k68 k38
  exact hok _ _ ⟨⟨rfl, rfl, rfl⟩, hB1, k68.trans hK, k38.trans hS,
    keepV (k := 1264) hSl (by decide) (by decide) htop hn1 rd' (by omega),
    keepV (k := 1176) hG2 (by decide) (by decide) htop hn1 rd' (by omega),
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩⟩

/-- The row's `memset`'s `CopyOut` at `sp + 0xa8` (`1024` bytes), as a range of the frame. -/
theorem row_out {r : Reg → Word} {M : MachineState} {top a : Word} (h10 : r .x10 = top + 18446744073709550488#64)
    (h12 : r .x12 = 1024#64) (htop : 1296 ≤ top.toNat) (hal : top.toNat % 16 = 0) (h : CopyOut r M a) :
    top.toNat - 1128 ≤ a.toNat ∧ a.toNat < top.toNat - 104 := by
  have e := fr (top := top) (c := 18446744073709550488#64) (k := 1128) (by decide) (by omega)
  have := Runtime.VecHdrT.copyOut_in h10 (n := 1024) (by rw [h12]; rfl) (by rw [e]; omega) h
  rw [e] at this
  omega

/-- A word in `[lo, hi)` of the frame below the slots lies in the frame below the slots. -/
theorem in_frame {top a : Word} {lo : Nat} (h : top.toNat - lo ≤ a.toNat ∧ a.toNat < top.toNat - 104)
    (hlo : lo ≤ 1296) : top.toNat - 1296 ≤ a.toNat ∧ a.toNat + 104 < top.toNat := by omega

/-- A word outside `[lo, hi)` is not in it. -/
theorem not_in {a : Nat} {lo hi : Nat} (h2 : a < lo ∨ hi ≤ a) : ¬ (lo ≤ a ∧ a < hi) := by omega

set_option rv_sym.heap true in
/-- The row's `memset` (instructions 86 to 90). -/
theorem p172 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS : Nat} (hnS : 1296 + needS ≤ need)
    (hms : Runtime.MemsetT.MemsetSafeT env p L.memset.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hok : ∀ R M, S172 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 182, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S172 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 172, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, hK, hS, h1, h2, h3⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hlim : env.stackLimit.toNat + 1296 ≤ top.toNat := by omega
  have htop : 1296 ≤ top.toNat := by omega
  rv_introT hR
  have hX := PLift.up (And.intro hB (And.intro hK (And.intro hS (And.intro h1 (And.intro h2 h3)))))
  clear hB hK hS h1 h2 h3
  rv_symT hp stop [182] with [hL, hlim] using [hms]
  obtain ⟨hB, hK, hS, h1, h2, h3⟩ := hX.down
  have hro : ∀ a, CopyOut (updReg (Tactic.rf (R .x0) L.s4.hi (top + 18446744073709550320#64) (R .x3) (R .x4)
      (R .x5) (R .x6) (R .x7) (regs .x14) (R .x9) (top + 18446744073709550488#64) (0#64) (1024#64) (R .x13)
      (R .x14) (R .x15) (R .x16) (R .x17) (R .x18) (R .x19) (R .x20) (R .x21) (R .x22) (regs .x11) (R .x24)
      (R .x25) (R .x26) (R .x27) (R .x28) (R .x29) (R .x30) (R .x31)) .x1 (L.base + 364#64)) M a →
      top.toNat - 1128 ≤ a.toNat ∧ a.toNat < top.toNat - 104 := fun a h =>
    row_out (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) htop hal h
  obtain ⟨hB1, rd⟩ := base_call hB hC hlim hret1_14 hret1_17 hret1_15 (fun a ha => .inl
    (in_frame (hro a ha) (by decide))) keep1_1
    (sponge_keep hB hC hlim (fun a h1 h2 => keep1_2 a h1 h2) fun a ha => .inl (in_frame (hro a ha) (by decide)))
  have rd' : ∀ a : Word, top.toNat - 1296 ≤ a.toNat → (a.toNat < top.toNat - 1128 ∨ top.toNat - 104 ≤ a.toNat) →
      m1.getMem a = M.getMem a := fun a h1 h2 => rd a h1 fun h => not_in h2 (hro a h)
  have hn1 := hret1_14.1
  exact hok _ _ ⟨⟨rfl, rfl, rfl⟩, hB1,
    (keepW (k := 1192) (c := 18446744073709550424#64) (by decide) (by decide) htop rd' (by omega)).trans hK,
    (keepW (k := 1240) (c := 18446744073709550376#64) (by decide) (by decide) htop rd' (by omega)).trans hS,
    keepV (k := 1264) h1 (by decide) (by decide) htop hn1 rd' (by omega),
    keepV (k := 1176) h2 (by decide) (by decide) htop hn1 rd' (by omega),
    keepV (k := 1152) h3 (by decide) (by decide) htop hn1 rd' (by omega)⟩

end Rv64mc.Proof.Keccak.OpenT
