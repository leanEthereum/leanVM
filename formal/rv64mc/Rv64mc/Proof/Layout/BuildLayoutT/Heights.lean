/-
  Rv64mc.Proof.Layout.BuildLayoutT.Heights

  `build_layout` (function 45) from label 48 to the call of `tables` (label 179): `log_bytecode` checked, the
  minimum heights stored in the frame, `Vec<usize>::with_capacity(c)` (`c = min(rows, 6)`, `alloc(8 c)` unless `c = 0`)
  at `sp + 0x148` and its `reserve(c)` (`ru_sealed`, which keeps the frame: the buffer had room), then the loop
  storing one log height per row (`hl_loop`).

  ## Main definitions

  * `FV`, `HiT`, `RuPre`, `RuPost`, `PB`, `PA`, `LH`, `TS`

  ## Main results

  * `vecT_of`, `up1`, `fk`, `fk'`, `HiT.of`, `RuPre.upd`, `ru_sealed`, `hd_ok`, `al_ok`, `rs_ok`, `hst`, `hl_loop`
-/

import Rv64mc.Proof.Layout.BuildLayoutT.Frame
import Rv64mc.Proof.Runtime.ReserveT
import Rv64mc.Proof.Runtime.AllocT

namespace Rv64mc.Proof.Layout.BuildLayoutT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

/-- A vector of `s`-byte elements from its header's words. -/
theorem vecT_of {M : MachineState} {a c q l : Word} {s : Nat} (hw : InWin env a 24) (ha : a.toNat % 8 = 0)
    (h0 : M.getMem a = c) (h8 : M.getMem (a + 8#64) = q) (h16 : M.getMem (a + 16#64) = l)
    (hb : BufT env M c q s) (hl : l.toNat ≤ c.toNat) (hc : c.toNat * s < 2 ^ 63) : VecT env M a s := by
  have ec : rvCapAt a = a := by simp only [rvCapAt, Layouts.RawVecInner.cap]; exact BitVec.add_zero _
  have ep : rvPtrAt a = a + 8#64 := by simp only [rvPtrAt, Layouts.RawVecInner.ptr]
  refine ⟨hw, ⟨hw.sub (Nat.le_refl _) (by simp only [Layouts.RawVecInner.byteSize]; omega), ha, ?_, ?_⟩, ?_⟩
  · rw [ec, ep, h0, h8]; exact hb
  · rw [ec, h0]; exact hc
  · rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq, h0, h16]; exact hl

/-- `reserve`'s arguments at label 110, sealed: the stack pointer, the header `sp + 0x148` holding `(c, buffer, 0)`
    with the buffer `BufT`, the additional `c ≤ 6`; `Mem`. -/
@[irreducible] def RuPre (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState)
    (r : Reg → Word) (M' : MachineState) : Prop :=
  r .x2 = top + 18446744073709551072#64 ∧ r .x10 = top + 18446744073709551400#64 ∧
    M'.getMem (top + 18446744073709551400#64) = r .x11 ∧ M'.getMem (top + 18446744073709551416#64) = 0#64 ∧
    BufT env M' (r .x11) (M'.getMem (top + 18446744073709551408#64)) 8 ∧ (r .x11).toNat ≤ 6 ∧
    Mem env ret top regs m M'

/-- After `reserve`, sealed: `Mem`, the frame kept (the buffer had room). -/
@[irreducible] def RuPost (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (_r : Reg → Word)
    (M' : MachineState) (_r' : Reg → Word) (m' : MachineState) : Prop :=
  Mem env ret top regs m m' ∧ ∀ a : Word, top.toNat - 544 ≤ a.toNat → a.toNat < top.toNat → m'.getMem a = M'.getMem a

/-- `RuPre` depends only on the registers `x2`, `x10`, `x11`. -/
theorem RuPre.upd {ret top : Word} {regs R R' : Reg → Word} {m M : MachineState} (h : RuPre env ret top regs m R M)
    (e2 : R' .x2 = R .x2) (e10 : R' .x10 = R .x10) (e11 : R' .x11 = R .x11) : RuPre env ret top regs m R' M := by
  unfold RuPre at h ⊢
  rw [e2, e10, e11]; exact h

/-- **`Vec<usize>::reserve`'s contract at label 110**, from `RuPre` to `RuPost`. -/
theorem ru_sealed {p : Lprog (Op Reg) Reg} {j needR : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState}
    (hrs : Runtime.ReserveT.ReserveSpecT env 8 8 p j needR) (hlim : env.stackLimit.toNat + 544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j needR (RuPre env ret top regs m) (RuPost env ret top regs m) GrowOut (Stop := AbortStop) := by
  have hsl : (top + 18446744073709551400#64).toNat = top.toNat - 216 := top_sub rfl (by omega)
  have hsp : (top + 18446744073709551072#64).toNat = top.toNat - 544 := top_sub rfl (by omega)
  have ec : rvCapAt (top + 18446744073709551400#64) = top + 18446744073709551400#64 := by
    simp only [rvCapAt, Layouts.RawVecInner.cap]; exact BitVec.add_zero _
  have ep : rvPtrAt (top + 18446744073709551400#64) = top + 18446744073709551408#64 := by
    simp only [rvPtrAt, Layouts.RawVecInner.ptr, BitVec.add_assoc]; rfl
  have el : top + 18446744073709551400#64 + 16#64 = top + 18446744073709551416#64 := by
    rw [BitVec.add_assoc]; rfl
  have ep8 : top + 18446744073709551400#64 + 8#64 = top + 18446744073709551408#64 := by
    rw [BitVec.add_assoc]; rfl
  refine Isa.TContract.mono hrs (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold RuPre at hcp
    obtain ⟨e2, e10, h0, h16, hb, hk, -⟩ := hcp
    unfold ReservePre GrowPre
    rw [e2, e10, ec, ep, Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq, el, h0, h16]
    have h24 : Layouts.Vec.byteSize = 24 := rfl
    have h16' : Layouts.RawVecInner.byteSize = 16 := rfl
    have hw : InWin env (top + 18446744073709551400#64) 24 := .inr ⟨by omega, by omega⟩
    have hvt : VecT env M' (top + 18446744073709551400#64) 8 :=
      vecT_of hw (by omega) h0 (by rw [ep8]) (by rw [el, h16]) hb (by simp) (by omega)
    rw [h24, h16']
    refine ⟨⟨⟨.inr (by omega), by omega⟩, ⟨⟨.inr (by omega), by omega⟩, by decide, by decide, by decide, ?_,
      by omega⟩, by simp⟩, hvt⟩
    exact hb.imp id fun hb => hb.2.1
  · have he := hpre.1.1
    have hcp := hpre.1.2.2.2.2.1
    unfold RuPre at hcp
    obtain ⟨e2, e10, h0, h16, -, hk, hB⟩ := hcp
    have e2' : top' = top + 18446744073709551072#64 := he.2.symm.trans e2
    subst e2'
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold RuPost
    obtain ⟨⟨-, hkp, -⟩, -⟩ := hP
    rw [e10, Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq, el, h0, h16] at hkp
    obtain ⟨k1, k2⟩ := hkp (by simp)
    simp only [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecPtr_eq, ep8] at k1 k2
    have hk' : ∀ a : Word, top + 18446744073709551072#64 ≤ a → m'.getMem a = M'.getMem a := fun a ha' => by
      by_cases ho : GrowOut r M' a
      · unfold GrowOut at ho
        rw [e10, ec, ep] at ho
        rcases ho with h | h <;> rw [h]
        · rw [k1, h0]
        · exact k2
      · exact hf.getMem_above (by omega) (by have := BitVec.le_def.1 ha'; omega) ho
    have hsp' : (top + 18446744073709551072#64).toNat = top.toNat - 544 := hsp
    obtain ⟨hM1, -⟩ := hB.call_at (K := 104) (F := 544) Runtime.SavedT.slots_le (by omega) hlim hsp' hf
      (fun a ho => by
        unfold GrowOut at ho
        rw [e10, ec, ep] at ho
        rcases ho with rfl | rfl
        · rw [hsl]; omega
        · rw [top_sub (c := 18446744073709551408#64) (k := 208) rfl (by omega)]; omega)
      (fun a ha' _ => hk' a ha') hc hst
    exact ⟨hM1, fun a h1 h2 => hk' a (Tactic.le_of_toNat (by omega))⟩

/-- A register other than `ra` of a register file whose `ra` was just set. -/
theorem up1 {f : Reg → Word} {v : Word} {r : Reg} (h : r ≠ .x1 := by decide) : updReg f .x1 v r = f r := by
  simp [updReg_apply, h]

/-- A frame word kept by a callee that kept the frame. -/
theorem fk {top : Word} {M' m1 : MachineState} (hlim : 544 ≤ top.toNat)
    (hfk : ∀ a : Word, top.toNat - 544 ≤ a.toNat → a.toNat < top.toNat → m1.getMem a = M'.getMem a) {c : Word}
    (hc1 : 18446744073709551072 ≤ c.toNat) : m1.getMem (top + c) = M'.getMem (top + c) := by
  have := c.isLt
  exact hfk _ (by rw [BitVec.toNat_add]; omega) (by rw [BitVec.toNat_add]; omega)

/-- A frame word kept by a callee that kept everything from `sp` up. -/
theorem fk' {top : Word} {M' m1 : MachineState} (hlim : 544 ≤ top.toNat)
    (hfk : ∀ a : Word, top.toNat - 544 ≤ a.toNat → m1.getMem a = M'.getMem a) {c : Word}
    (hc1 : 18446744073709551072 ≤ c.toNat) : m1.getMem (top + c) = M'.getMem (top + c) := by
  have := c.isLt
  exact hfk _ (by rw [BitVec.toNat_add]; omega)

/-- The arguments saved in the frame (labels 68 to 70): the bytecode at `sp + 8`, `sret` at `sp + 0x28`,
    `log_memory` at `sp + 0x30`. -/
def FV (top : Word) (regs : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551080#64) = regs .x11 ∧ M.getMem (top + 18446744073709551112#64) = regs .x10 ∧
    M.getMem (top + 18446744073709551120#64) = regs .x12

/-- The saved registers `s7` to `s11` as at entry. -/
def HiT (regs R : Reg → Word) : Prop :=
  R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27

theorem HiT.of {regs R R' : Reg → Word} (h : HiT regs R) (a : R' .x23 = R .x23) (b : R' .x24 = R .x24)
    (c : R' .x25 = R .x25) (d : R' .x26 = R .x26) (e : R' .x27 = R .x27) : HiT regs R' :=
  ⟨a.trans h.1, b.trans h.2.1, c.trans h.2.2.1, d.trans h.2.2.2.1, e.trans h.2.2.2.2⟩

/-- **At `tables`' call** (label 179): the rows' pointer and length (`x20`, `x8`), `Mem`, `FV`, the heights'
    capacity at `sp + 0x148`, pointer `x19` and length `x18 = min(rows, 6)`, a vector's. -/
def TS (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709551072#64 ∧ R .x20 = regs .x13 ∧ R .x8 = regs .x14 ∧ HiT regs R ∧
    Mem env ret top regs m M ∧ FV top regs M ∧ BufT env M (M.getMem (top + 18446744073709551400#64)) (R .x19) 8 ∧
    (R .x18).toNat = min (regs .x14).toNat 6 ∧ (R .x18).toNat ≤ (M.getMem (top + 18446744073709551400#64)).toNat ∧
    (M.getMem (top + 18446744073709551400#64)).toNat * 8 < 2 ^ 63

/-- **The heights loop's head** (label 144) after `j` of `c = min(rows, 6)` heights: as `TS` with the buffer `P`
    allocated since the entry, of capacity `c`, the store cursor `x11 = P + 8 j`, its end `x12 = P + 8 c`, the
    minimum's cursor `x10 = sp + 0xf8 + 8 j`, the rows' cursor `x5`. -/
def LH (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (j : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ c P : Nat, R .x2 = top + 18446744073709551072#64 ∧ R .x20 = regs .x13 ∧ R .x8 = regs .x14 ∧ HiT regs R ∧
    Mem env ret top regs m M ∧ FV top regs M ∧ M.getMem (top + 18446744073709551400#64) = BitVec.ofNat 64 c ∧
    c = min (regs .x14).toNat 6 ∧ 0 < c ∧ j < c ∧ R .x19 = BitVec.ofNat 64 P ∧ R .x18 = BitVec.ofNat 64 c ∧
    (env.next m).toNat ≤ P ∧ P + 8 * c ≤ (env.next M).toNat ∧ P % 8 = 0 ∧
    R .x11 = BitVec.ofNat 64 (P + 8 * j) ∧ R .x12 = BitVec.ofNat 64 (P + 8 * c) ∧
    R .x10 = top + BitVec.ofNat 64 (2 ^ 64 - 296 + 8 * j) ∧ R .x5 = regs .x13 + BitVec.ofNat 64 (8 * j)

/-- **At `reserve`'s call** (label 110): the heights' header `(c, P, 0)` at `sp + 0x148` with `c = min(rows, 6)`
    in `x11`, `x21`, `8 c` in `x22`, `P` allocated since the entry unless `c = 0`; the rows' pointer and length;
    `Mem`, `FV`. -/
def PA (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  ∃ c P : Nat, R .x2 = top + 18446744073709551072#64 ∧ R .x10 = top + 18446744073709551400#64 ∧
    R .x11 = BitVec.ofNat 64 c ∧ R .x21 = BitVec.ofNat 64 c ∧ R .x22 = BitVec.ofNat 64 (8 * c) ∧
    R .x20 = regs .x13 ∧ R .x8 = regs .x14 ∧ HiT regs R ∧ Mem env ret top regs m M ∧ FV top regs M ∧
    M.getMem (top + 18446744073709551400#64) = BitVec.ofNat 64 c ∧
    M.getMem (top + 18446744073709551408#64) = BitVec.ofNat 64 P ∧ M.getMem (top + 18446744073709551416#64) = 0#64 ∧
    c = min (regs .x14).toNat 6 ∧ P < 2 ^ 64 ∧
    (c = 0 ∨ ((env.next m).toNat ≤ P ∧ P + 8 * c ≤ (env.next M).toNat ∧ P % 8 = 0))

/-- **At label 71**: `c = min(rows, 6)` in `x21`, the rows' pointer and length, `Mem`, `FV`. -/
def PB (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709551072#64 ∧ R .x21 = BitVec.ofNat 64 (min (regs .x14).toNat 6) ∧
    R .x14 = regs .x14 ∧ R .x20 = regs .x13 ∧ HiT regs R ∧ Mem env ret top regs m M ∧ FV top regs M

set_option rv_sym.heap true in
/-- **From label 48** (pc 96) to label 71 (pc 142): `log_bytecode` checked (`Err(15)` past `30`), the minimum
    heights stored, `c = min(rows, 6)`, the arguments saved. -/
theorem hd_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (h2 : regs .x2 = top) (hpre : PreT env regs m)
    (h142 : ∀ R M, PB env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 142, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, R .x2 = top + 18446744073709551072#64 → ER regs R → Mem env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 96, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 hE hM
  have htl := hW.top_le
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  replace hM : True → Mem env ret top regs m M := fun _ => hM
  obtain ⟨e10, e11, e12, e14, e20, hE⟩ := hE
  replace hE := fun _ : True => hE
  rv_introT r2
  rv_symT hp stop [142, 174] with [hL]
  all_goals
    obtain ⟨e8, e9, e18, e19, e21, e22, e23, e24, e25, e26, e27⟩ := hE trivial
    have hH : HiT regs R := ⟨e23, e24, e25, e26, e27⟩
  · obtain ⟨hM', hP⟩ := err_mem (v := 15#64) h2 hlim hpre (hM trivial)
    rw [← e10] at hM' hP
    exact ret_ok hp hL hk hW hlim h16 _ _ (by rw [Tactic.rf_get_x2]) hM' hP
  all_goals
    refine h142 _ _ ⟨by rw [Tactic.rf_get_x2], ?_, by rw [Tactic.rf_get_x14, e14], by rw [Tactic.rf_get_x20, e20],
      hH.of (by rw [Tactic.rf_get_x23]) (by rw [Tactic.rf_get_x24]) (by rw [Tactic.rf_get_x25])
        (by rw [Tactic.rf_get_x26]) (by rw [Tactic.rf_get_x27]),
      by bmf; exact hM trivial, ⟨by rdf; exact e11, by rdf; exact e10, by rdf; exact e12⟩⟩
    rw [Tactic.rf_get_x21, ← e14]
  · have := BitVec.lt_def.1 ‹R .x14 < 6#64›
    rw [show (6#64 : Word).toNat = 6 from rfl] at this
    rw [Nat.min_eq_left (by omega)]; simp
  · have := BitVec.le_def.1 ‹6#64 ≤ R .x14›
    rw [show (6#64 : Word).toNat = 6 from rfl] at this
    rw [Nat.min_eq_right (by omega)]

set_option rv_sym.heap true in
/-- **From label 71** (pc 142) to `reserve`'s call (pc 218): `alloc(8 c)` unless `c = 0` (null: `handle_error`),
    the heights' header `(c, P, 0)` at `sp + 0x148`. -/
theorem al_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needH : Nat} (hnA : 544 + needA ≤ need) (hnH : 544 + needH ≤ need)
    (halloc : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h218 : ∀ R M, PA env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 218, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PB env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 142, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨r2, r21, r14, r20, hH, hM, hF⟩
  have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hS0 := hM.2.2.1
  have hn0 := hM.1.2.1
  have hc6 : min (regs .x14).toNat 6 ≤ 6 := Nat.min_le_right _ _
  replace hM : True → Mem env ret top regs m M := fun _ => hM
  replace hF : True → FV top regs M := fun _ => hF
  replace hH : True → HiT regs R := fun _ => hH
  rv_introT r2
  rv_symT hp stop [218] with [hL, hnA, hnH] using [halloc, hhe]
  all_goals
    have hcn : (BitVec.ofNat 64 (min (regs .x14).toNat 6)).toNat = min (regs .x14).toNat 6 := by
      rw [BitVec.toNat_ofNat]; omega
    have es : (R .x21 <<< 3).toNat = 8 * min (regs .x14).toNat 6 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, r21, hcn]; omega
  · have h0 : R .x14 = 0#64 := ‹_›
    have hc0 : min (regs .x14).toNat 6 = 0 := by rw [← r14, h0]; rfl
    obtain ⟨f1, f2, f3⟩ := hF trivial
    refine h218 _ _ ⟨0, 8, rfl, rfl, by rw [Tactic.rf_get_x11, r21, hc0], by rw [Tactic.rf_get_x21, r21, hc0], by
      rw [Tactic.rf_get_x22]; apply BitVec.eq_of_toNat_eq; rw [es, hc0]; rfl, by rw [Tactic.rf_get_x20, r20],
      by rw [Tactic.rf_get_x8, r14], (hH trivial).of (by rw [Tactic.rf_get_x23]) (by rw [Tactic.rf_get_x24])
        (by rw [Tactic.rf_get_x25]) (by rw [Tactic.rf_get_x26]) (by rw [Tactic.rf_get_x27]),
      by bmf; exact hM trivial, ⟨by rdf; exact f1, by rdf; exact f2, by rdf; exact f3⟩, by rdf, by rdf,
      by rdf, hc0.symm, by decide, .inl rfl⟩
  · rw [es]; omega
  · have hm1 := Mem.callF hlim (hM trivial) hret1_14 hret1_19 hret1_15
    have hnm := (hM trivial).next_le
    obtain ⟨f1, f2, f3⟩ := hF trivial
    refine h218 _ _ ⟨min (regs .x14).toNat 6, (r1 .x10).toNat, rfl, rfl, by rw [Tactic.rf_get_x11, r21],
      by rw [Tactic.rf_get_x21, r21], by
      rw [Tactic.rf_get_x22]; apply BitVec.eq_of_toNat_eq; rw [es, BitVec.toNat_ofNat]; omega,
      by rw [Tactic.rf_get_x20, r20], by rw [Tactic.rf_get_x8, r14],
      (hH trivial).of (by rw [Tactic.rf_get_x23]) (by rw [Tactic.rf_get_x24])
        (by rw [Tactic.rf_get_x25]) (by rw [Tactic.rf_get_x26]) (by rw [Tactic.rf_get_x27]),
      by bmf; exact hm1.1, ⟨?_, ?_, ?_⟩, by rdf; rw [r21], by rdf; simp, by rdf, rfl, (r1 .x10).isLt,
      .inr ⟨by omega, by nxf; omega, hret1_17⟩⟩
    · rdf; rw [fk' (by omega) hm1.2 (by decide)]; exact f1
    · rdf; rw [fk' (by omega) hm1.2 (by decide)]; exact f2
    · rdf; rw [fk' (by omega) hm1.2 (by decide)]; exact f3

set_option rv_sym.heap true in
/-- **From `reserve`'s call** (pc 218): `reserve(c)`, then the heights loop's head (pc 288) or, with no rows,
    `tables`' call (pc 358). -/
theorem rs_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR : Nat} (hnR : 544 + needR ≤ need)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 8 p L.vecUsize_Reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h288 : ∀ R M, LH env top ret regs m 0 R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 288, ret, top⟩ :: rest, R, M⟩)
    (h358 : ∀ R M, TS env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 358, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PA env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 218, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨c, P, r2, r10, r11, r21, r22, r20, r8, hH, hM, hF, g0, g8, g16, hcm, hP, hb⟩
  have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hru := ru_sealed (ret := ret) (regs := regs) (m := m) hres hlim (by omega) h16
  have hc6 : c ≤ 6 := by omega
  have hpre : RuPre env ret top regs m R M := by
    unfold RuPre
    refine ⟨r2, r10, by rw [g0, r11], g16, ?_, by rw [r11, BitVec.toNat_ofNat]; omega, hM⟩
    rw [r11, g8]
    rcases hb with h0 | ⟨h1, h2, h3⟩
    · exact .inl (by rw [h0]; rfl)
    · have e : (BitVec.ofNat 64 P).toNat = P := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hP]
      have e' : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat]; omega
      refine .inr ⟨?_, ?_, ?_⟩
      · rw [e]; have := hW.next_ge; omega
      · unfold Env.Live; rw [e, e']; omega
      · rw [e]; exact h3
  have hS := hM.2.2.1
  have hn := hM.1.2.1
  have hnm := hM.next_le
  replace hM : True → Mem env ret top regs m M := fun _ => hM
  replace hF : True → FV top regs M := fun _ => hF
  replace hpre : True → RuPre env ret top regs m R M := fun _ => hpre
  have r2' := r2
  rv_introT r2
  rv_symT hp stop [288, 358] with [hL, hnR] using [hru]
  · exact (hpre trivial).upd (by rw [up1, Tactic.rf_get_x2, r2']) (by rw [up1, Tactic.rf_get_x10])
      (by rw [up1, Tactic.rf_get_x11])
  all_goals
    unfold RuPost at hret1_16
    obtain ⟨hM1, hfk⟩ := hret1_16
    obtain ⟨f1, f2, f3⟩ := hF trivial
    have hF1 : FV top regs m1 := ⟨by rw [fk (by omega) hfk (by decide)]; exact f1,
      by rw [fk (by omega) hfk (by decide)]; exact f2, by rw [fk (by omega) hfk (by decide)]; exact f3⟩
    have k0 : m1.getMem (top + 18446744073709551400#64) = BitVec.ofNat 64 c := by
      rw [fk (by omega) hfk (by decide)]; exact g0
    have k8 : m1.getMem (top + 18446744073709551408#64) = BitVec.ofNat 64 P := by
      rw [fk (by omega) hfk (by decide)]; exact g8
    have k16 : m1.getMem (top + 18446744073709551416#64) = 0#64 := by
      rw [fk (by omega) hfk (by decide)]; exact g16
    have hn1 := hM1.next_le
    have hn1' := hret1_14.1
  · have hc0 : c = 0 := by
      have : (regs .x14).toNat = 0 := by rw [← r8, ‹R .x8 = 0#64›]; rfl
      omega
    subst hc0
    refine h358 _ _ ⟨by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x20, r20], by rw [Tactic.rf_get_x8, r8],
      hH.of (by rw [Tactic.rf_get_x23]) (by rw [Tactic.rf_get_x24]) (by rw [Tactic.rf_get_x25])
        (by rw [Tactic.rf_get_x26]) (by rw [Tactic.rf_get_x27]), hM1, hF1, by rw [k0]; exact .inl rfl, ?_, ?_, ?_⟩
    · rw [Tactic.rf_get_x18, k16]; simp; omega
    · rw [Tactic.rf_get_x18, k16]; simp
    · rw [k0]; decide
  · have hc0 : c ≠ 0 := by
      intro h0
      have : (regs .x14).toNat ≠ 0 := fun h => ‹¬R .x8 = 0#64› (by
        apply BitVec.eq_of_toNat_eq; rw [r8, h]; rfl)
      omega
    obtain ⟨b1, b2, b3⟩ := hb.resolve_left hc0
    refine h288 _ _ ⟨c, P, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x20, r20], by rw [Tactic.rf_get_x8, r8],
      hH.of (by rw [Tactic.rf_get_x23]) (by rw [Tactic.rf_get_x24]) (by rw [Tactic.rf_get_x25])
        (by rw [Tactic.rf_get_x26]) (by rw [Tactic.rf_get_x27]), hM1, hF1, k0, hcm, by omega, by omega,
      by rw [Tactic.rf_get_x19, k8], ?_, b1, by omega, b3, ?_, ?_, by rw [Tactic.rf_get_x10]; rfl, ?_⟩
    · rw [Tactic.rf_get_x18, k16, r21]; simp
    · rw [Tactic.rf_get_x11, k8, k16]; simp
    · rw [Tactic.rf_get_x12, k8, k16, r22]
      apply BitVec.eq_of_toNat_eq; simp
    · rw [Tactic.rf_get_x5, r20]; simp

/-- **A store into a block allocated since the entry** keeps `Mem`, `FV`, `NEXT` and every frame word. -/
theorem hst {ret top a v : Word} {regs : Reg → Word} {m M : MachineState}
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (hM : Mem env ret top regs m M) (hF : FV top regs M)
    (h1 : (env.next m).toNat ≤ a.toNat) (h2 : a.toNat + 8 ≤ (env.next M).toNat) :
    Mem env ret top regs m (M.setMem a v) ∧ FV top regs (M.setMem a v) ∧ env.next (M.setMem a v) = env.next M ∧
      ∀ c : Word, 18446744073709551072 ≤ c.toNat → (M.setMem a v).getMem (top + c) = M.getMem (top + c) := by
  revert v
  intro v
  have hlay := env.layout
  have hx := hM.1.2.1
  obtain ⟨hM', hn⟩ := hM.fresh (K := 104) Runtime.SavedT.slots_le (by omega) h1 h2
  have hk : ∀ c : Word, 18446744073709551072 ≤ c.toNat → (M.setMem a v).getMem (top + c) = M.getMem (top + c) :=
    fun c hc => by
      have := c.isLt
      exact get_ne (by rw [BitVec.toNat_add]; omega)
  obtain ⟨f1, f2, f3⟩ := hF
  exact ⟨hM', ⟨by rw [hk _ (by decide)]; exact f1, by rw [hk _ (by decide)]; exact f2,
    by rw [hk _ (by decide)]; exact f3⟩, hn, hk⟩

set_option hygiene false in
/-- The heights loop's exit to `tables`' call. -/
local macro "c358" : tactic => `(tactic| (
  have hj1 : j + 1 = c := by
    have := congrArg BitVec.toNat ‹R .x11 + 8#64 = R .x12›
    rw [toNat_add_ofNat (by omega), e11, r12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt8] at this
    omega
  refine h358 _ _ ⟨by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x20, r20], by rw [Tactic.rf_get_x8, r8],
    (hH trivial).of (by rw [Tactic.rf_get_x23]) (by rw [Tactic.rf_get_x24]) (by rw [Tactic.rf_get_x25])
      (by rw [Tactic.rf_get_x26]) (by rw [Tactic.rf_get_x27]), (hs _).1, (hs _).2.1, ?_, ?_, ?_, ?_⟩
  · rw [g0', Tactic.rf_get_x19, r19]
    refine .inr ⟨by rw [eP]; omega, ?_, by rw [eP]; exact hP8⟩
    unfold Env.Live; rw [(hs _).2.2.1, eP, ec]; omega
  · rw [Tactic.rf_get_x18, r18, ec]; exact hcm
  · rw [Tactic.rf_get_x18, r18, g0']
  · rw [g0', ec]; omega))

set_option hygiene false in
/-- The heights loop's back edge. -/
local macro "c288" : tactic => `(tactic| (
  have hj1 : j + 1 ≠ c := by
    intro h1
    apply ‹¬R .x11 + 8#64 = R .x12›
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat (by omega), e11, r12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt8]; omega
  refine ih (j + 1) (by omega) _ _ ⟨c, P, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x20, r20],
    by rw [Tactic.rf_get_x8, r8], (hH trivial).of (by rw [Tactic.rf_get_x23]) (by rw [Tactic.rf_get_x24])
      (by rw [Tactic.rf_get_x25]) (by rw [Tactic.rf_get_x26]) (by rw [Tactic.rf_get_x27]), (hs _).1, (hs _).2.1,
    g0' _, hcm, hc0, by omega, by rw [Tactic.rf_get_x19, r19], by rw [Tactic.rf_get_x18, r18], hPm,
    by rw [(hs _).2.2.1]; exact hPM, hP8, ?_, by rw [Tactic.rf_get_x12, r12], ?_, ?_⟩
  · rw [Tactic.rf_get_x11, r11, BitVec.ofNat_add_ofNat]; congr 1
  · rw [Tactic.rf_get_x10, r10, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2
  · rw [Tactic.rf_get_x5, r5, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2))

set_option rv_sym.heap true in
/-- **The heights loop**, from its head (pc 288) to `tables`' call (pc 358). -/
theorem hl_loop {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (_hL : L.WF p)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m)
    (h358 : ∀ R M, TS env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 358, ret, top⟩ :: rest, R, M⟩) :
    ∀ j R M, LH env top ret regs m j R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 288, ret, top⟩ :: rest, R, M⟩ := by
  intro j
  induction h : 6 - j generalizing j with
  | zero => intro R M hI; obtain ⟨c, P, -, -, -, -, -, -, -, hcm, -, hj, -⟩ := hI; omega
  | succ n ih =>
  intro R M ⟨c, P, r2, r20, r8, hH, hM, hF, g0, hcm, hc0, hj, r19, r18, hPm, hPM, hP8, r11, r12, r10, r5⟩
  have htl := hW.top_le
  have hlay := env.layout
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hnm := hM.next_le
  have hnx := hM.1.2.1
  have hge := hW.next_ge
  have hrows := hpre.2.2.2.2
  have hn0 : (regs .x14).toNat ≠ 0 := by omega
  obtain ⟨hwr, har⟩ := hrows.resolve_left hn0
  have hlt := hwr.lt
  have e5 : (R .x5).toNat = (regs .x13).toNat + 8 * j := by rw [r5, toNat_add_ofNat (by omega)]
  have w5 := hwr.dword hWM har e5 (by omega) (by omega)
  have e10 : (R .x10).toNat = top.toNat - 296 + 8 * j := by
    rw [r10, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e11 : (R .x11).toNat = P + 8 * j := by rw [r11, BitVec.toNat_ofNat]; omega
  replace hM : True → Mem env ret top regs m M := fun _ => hM
  replace hF : True → FV top regs M := fun _ => hF
  replace hH : True → HiT regs R := fun _ => hH
  have r2' := r2
  rv_introT r2
  rv_symT hp stop [288, 358] with [_hL]
  all_goals rv_symT hp stop [288, 358] with [_hL]
  all_goals
    have hs := fun v => hst (v := v) hlim (hM trivial) (hF trivial) (a := R .x11) (by omega) (by omega)
    have g0' : ∀ v, (M.setMem (R .x11) v).getMem (top + 18446744073709551400#64) = BitVec.ofNat 64 c := fun v => by
      rw [(hs v).2.2.2 _ (by decide)]; exact g0
    have hlt8 : P + 8 * c < 2 ^ 64 := by omega
    have eP : (BitVec.ofNat 64 P).toNat = P := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have ec : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · c358
  · c288
  · c358
  · c288
  · c358
  · c288
  · c358
  · c288

end Rv64mc.Proof.Layout.BuildLayoutT