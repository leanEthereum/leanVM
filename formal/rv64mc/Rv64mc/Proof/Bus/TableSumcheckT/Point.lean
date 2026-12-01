/-
  Rv64mc.Proof.Bus.TableSumcheckT.Point

  `point = challenges.into_iter().rev().collect()` in `table_sumcheck` (instructions 65 to 141): the buffer
  (`alloc(16 n)`, or dangling when `n = 0`), its header at `sp + 0x90`, `reserve` (which keeps it: the capacity is
  already `n`), the spills of the arguments into the frame (`FW`), then the challenges copied in reverse (`l2`, by
  `Total.loop` with the challenges left), to instruction 142 (`S142`).

  ## Main definitions

  * `RsPre`, `RsPost`, `FW`, `PointOk`, `L2`, `S142`

  ## Main results

  * `rs_seal`, `rspre_of`, `pt_ok`, `l2`
-/

import Rv64mc.Proof.Bus.TableSumcheckT.Ent
import Rv64mc.Proof.Runtime.ReserveT
import Rv64mc.Proof.Runtime.AllocT
import Rv64mc.Proof.Runtime.HaltT

namespace Rv64mc.Proof.Bus.TableSumcheckT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

/-- `Vec<E>::reserve`'s precondition, sealed. -/
@[irreducible] def RsPre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  ReservePre env 8 16 regs m ∧ VecT env m (regs .x10) 16

/-- `Vec<E>::reserve`'s postcondition, sealed. -/
@[irreducible] def RsPost (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  ReservePost env 16 regs m r' m' ∧ VecT env m' (regs .x10) 16

/-- `Vec<E>::reserve`'s contract, sealed. -/
theorem rs_seal {env : Env} {p : Lprog (Op Reg) Reg} {j n : Nat} (h : Runtime.ReserveT.ReserveSpecT env 8 16 p j n) :
    HoldsT env p j n (RsPre env) (RsPost env) GrowOut (Stop := AbortStop) := by
  unfold RsPre RsPost; exact h

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`reserve`'s precondition** for a header in the frame below the slots, of length `0`. -/
theorem rspre_of {env : Env} {M : MachineState} {top a cap ptr : Word} {r : Reg → Word}
    (h2 : r .x2 = top + 18446744073709551280#64) (h10 : r .x10 = a)
    (hlim : env.stackLimit.toNat + 336 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (h1 : top.toNat - 336 ≤ a.toNat) (h3 : a.toNat + 136 ≤ top.toNat) (hal : a.toNat % 8 = 0)
    (hc : M.getMem a = cap) (hp : M.getMem (a + 8#64) = ptr) (hl : M.getMem (a + 16#64) = 0#64)
    (hb : BufT env M cap ptr 16) (hcs : cap.toNat * 16 < 2 ^ 63) : RsPre env r M := by
  have hl' := env.layout
  have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
  unfold RsPre
  have hlen : vecLen M a = 0#64 := hl
  have hcap : vecCap M a = cap := by rw [Runtime.VecHdrT.vecCap_eq, hc]
  have hrc : M.getMem (rvCapAt a) = cap := by rw [Runtime.GrowOne.rvCapAt_eq, hc]
  have hrp : M.getMem (rvPtrAt a) = ptr := by rw [Runtime.GrowOne.rvPtrAt_eq, hp]
  refine ⟨⟨?_, ⟨?_, by decide, by decide, by decide, ?_, ?_⟩, ?_⟩, ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩⟩ <;>
    simp only [h2, h10, hlen, hcap, hrc, hrp, Layouts.Vec.byteSize, Layouts.RawVecInner.byteSize]
  · exact ⟨.inr (by omega), by omega⟩
  · exact ⟨.inr (by omega), by omega⟩
  · exact hb.live
  · exact hcs
  · simp
  · exact .inr ⟨by omega, by omega⟩
  · exact .inr ⟨by omega, by omega⟩
  · exact hal
  · exact hb
  · exact hcs
  · simp

/-- The arguments spilled into the frame's low words (below `sp + 0x90`, where no callee writes): the equality
    point's pointer, `bus_forms`' length, the heights' bytes, pointer and length, `tables`' pointer, `sret`, the
    powers' lengths and pointers, `bus_forms`' pointer; the point's buffer `P` and length `N`. -/
def FW (top : Word) (regs : Reg → Word) (P N : Word) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551392#64) = regs .x31 ∧ M.getMem (top + 18446744073709551368#64) = regs .x16 ∧
    M.getMem (top + 18446744073709551408#64) = regs .x14 <<< 3 ∧
    M.getMem (top + 18446744073709551400#64) = regs .x13 ∧ M.getMem (top + 18446744073709551416#64) = regs .x14 ∧
    M.getMem (top + 18446744073709551352#64) = regs .x11 ∧ M.getMem (top + 18446744073709551336#64) = regs .x10 ∧
    M.getMem (top + 18446744073709551328#64) = regs .x28 ∧ M.getMem (top + 18446744073709551304#64) = regs .x30 ∧
    M.getMem (top + 18446744073709551296#64) = regs .x29 ∧ M.getMem (top + 18446744073709551320#64) = regs .x17 ∧
    M.getMem (top + 18446744073709551312#64) = regs .x15 ∧ M.getMem (top + 18446744073709551344#64) = P ∧
    M.getMem (top + 18446744073709551376#64) = N

/-- **`FW` across a memory agreeing on the frame's low words.** -/
theorem FW.keep {top : Word} {regs : Reg → Word} {P N : Word} {M X : MachineState} (h : FW top regs P N M)
    (hlim : 336 ≤ top.toNat)
    (hk : ∀ a : Word, top.toNat - 336 ≤ a.toNat → a.toNat < top.toNat - 192 → X.getMem a = M.getMem a) :
    FW top regs P N X := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  exact ⟨(hk _ (by tn) (by tn)).trans h1, (hk _ (by tn) (by tn)).trans h2, (hk _ (by tn) (by tn)).trans h3,
    (hk _ (by tn) (by tn)).trans h4, (hk _ (by tn) (by tn)).trans h5, (hk _ (by tn) (by tn)).trans h6,
    (hk _ (by tn) (by tn)).trans h7, (hk _ (by tn) (by tn)).trans h8, (hk _ (by tn) (by tn)).trans h9,
    (hk _ (by tn) (by tn)).trans h10, (hk _ (by tn) (by tn)).trans h11, (hk _ (by tn) (by tn)).trans h12,
    (hk _ (by tn) (by tn)).trans h13, (hk _ (by tn) (by tn)).trans h14⟩

/-- **The point**: `N` `E`s at `P`, none or in a window, 8-byte aligned, allocated since the entry. -/
def PointOk (env : Env) (m M : MachineState) (P N : Word) : Prop :=
  N.toNat = 0 ∨ InWin env P (16 * N.toNat) ∧ P.toNat % 8 = 0 ∧ (env.next m).toNat ≤ P.toNat ∧
    P.toNat + 16 * N.toNat ≤ (env.next M).toNat

/-- Instruction 142: the stack pointer, `tables`' length in `x27`; `BaseM`, `FW`, the point. -/
def S142 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  (R .x2 = top + 18446744073709551280#64 ∧ R .x27 = regs .x12) ∧ BaseM env ret top regs m M ∧
    FW top regs P N M ∧ PointOk env m M P N

/-- The reversal's loop head (instruction 133), `j` of the `N` challenges copied: the stack pointer, `x27`, the
    challenges' base less 8 in `x8`, the destination's cursor `x10` (`P + 8 + 16 j`) and the source's `x20`
    (`C + 16 (N - j) - 8`); `BaseM`, `FW`; the buffer `P` allocated since the entry; the challenges `C` in a window,
    aligned. -/
def L2 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N C : Word) (j : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  (R .x2 = top + 18446744073709551280#64 ∧ R .x27 = regs .x12 ∧ R .x8 = C + 18446744073709551608#64) ∧
    (R .x10).toNat = P.toNat + 8 + 16 * j ∧ (R .x20).toNat + 8 = C.toNat + 16 * (N.toNat - j) ∧ j < N.toNat ∧
    BaseM env ret top regs m M ∧ FW top regs P N M ∧ InWin env P (16 * N.toNat) ∧ P.toNat % 8 = 0 ∧
    (env.next m).toNat ≤ P.toNat ∧ P.toNat + 16 * N.toNat ≤ (env.next M).toNat ∧ InWin env C (16 * N.toNat) ∧
    C.toNat % 8 = 0

/-- **`BaseM` and `FW` across two stores into what the function allocated**, at `a` and `b = a + 8`. -/
theorem store2 {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {P N a b v w : Word}
    (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M) (hF : FW top regs P N M)
    (hlim : env.stackLimit.toNat + 336 ≤ top.toNat) (hlo : (env.next m).toNat ≤ a.toNat)
    (hab : b.toNat = a.toNat + 8) (hhi : a.toNat + 16 ≤ (env.next M).toNat) :
    BaseM env ret top regs m ((M.setMem a v).setMem b w) ∧ FW top regs P N ((M.setMem a v).setMem b w) ∧
      env.next ((M.setMem a v).setMem b w) = env.next M := by
  have hl := env.layout
  have hnM := hB.1.1.2.1
  obtain ⟨b1, n1⟩ := base_fresh (a := a) (v := v) hC hB hlim hlo (by omega)
  obtain ⟨b2, n2⟩ := base_fresh (a := b) (v := w) hC b1 hlim (by omega) (by rw [n1]; omega)
  refine ⟨b2, hF.keep (by omega) fun x h1 h2 => ?_, n2.trans n1⟩
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]

/-- The reversal's exit test: the source cursor reaches the challenges' base only after the last one. -/
theorem rev_ne {x20 C : Word} {N j : Nat} (h20 : x20.toNat + 8 = C.toNat + 16 * (N - j)) (hj : j < N)
    (hC8 : 8 ≤ C.toNat) (hne : ¬ x20 + 18446744073709551600#64 = C + 18446744073709551608#64) : j + 1 < N := by
  have e1 : (x20 + 18446744073709551600#64).toNat = x20.toNat - 16 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e2 : (C + 18446744073709551608#64).toNat = C.toNat - 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine Nat.lt_of_le_of_ne (by omega) fun h => hne (BitVec.eq_of_toNat_eq ?_)
  rw [e1, e2]; omega

/-- The source cursor one element lower. -/
theorem rev_x20 {x20 C : Word} {N j : Nat} (h20 : x20.toNat + 8 = C.toNat + 16 * (N - j)) (hj : j + 1 < N) :
    (x20 + 18446744073709551600#64).toNat + 8 = C.toNat + 16 * (N - (j + 1)) := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

set_option rv_sym.heap true in
/-- **The reversal's loop**, from its head: one challenge copied, back to the head or on to instruction 142. -/
theorem l2 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) {P N C : Word}
    (hok : ∀ R M, S142 env ret top regs m P N R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 284, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, (∃ j, k = N.toNat - j ∧ L2 env ret top regs m P N C j R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 266, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun k R M => ∃ j, k = N.toNat - j ∧ L2 env ret top regs m P N C j R M)
    fun k R M ⟨j, hk, hI⟩ ih => ?_
  obtain ⟨hR, h10, h20, hj, hB, hF, hPw, hPa, hP1, hP2, hCw, hCa⟩ := hI
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have hlP := hPw.lt
  have hlC := hCw.lt
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB hF)
  clear hB hF
  rv_introT hR
  rv_symT hp stop [266, 284] with [hlim]
  all_goals
    obtain ⟨hB, hF⟩ := hX.down
    have hx8 : (R .x10 + 18446744073709551608#64).toNat = P.toNat + 16 * j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    obtain ⟨b2, F2, n2⟩ := store2 (v := M.getMem (R .x20 + 18446744073709551608#64)) (w := M.getMem (R .x20))
      hC hB hF hlim (a := R .x10 + 18446744073709551608#64) (b := R .x10) (by omega) (by omega) (by omega)
    have hCge : 8 ≤ C.toNat := by unfold InWin at hCw; omega
  · have hj1 := rev_ne h20 hj hCge hc
    refine ih (k - 1) _ _ (by omega) ⟨j + 1, by omega, ⟨rfl, rfl, rfl⟩, ?_, rev_x20 h20 hj1, hj1, b2, F2, hPw, hPa,
      hP1, by rw [n2]; exact hP2, hCw, hCa⟩
    simp only [Tactic.rf]; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · exact hok _ _ ⟨⟨rfl, rfl⟩, b2, F2, .inr ⟨hPw, hPa, hP1, by rw [n2]; exact hP2⟩⟩

/-- After `reserve` (instruction 111): `KRegs`, the challenges `C` in `x8` and their count `n` in `x21`; `BaseM`,
    `F1`, the heights' pointer and length; the point's header at `sp + 0x90` of length `0`, its buffer
    (`sp + 0x98`) allocated since the entry unless `n = 0`; the challenges in a window. -/
def S111 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (C n : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  (KRegs top regs R ∧ R .x8 = C ∧ R .x21 = n ∧ R .x20 = n <<< 4) ∧ BaseM env ret top regs m M ∧ F1 top regs M ∧
    M.getMem (top + 18446744073709551400#64) = regs .x13 ∧ M.getMem (top + 18446744073709551416#64) = regs .x14 ∧
    M.getMem (top + 18446744073709551440#64) = 0#64 ∧
    PointOk env m M (M.getMem (top + 18446744073709551432#64)) n ∧
    (n.toNat = 0 ∨ InWin env C (16 * n.toNat) ∧ C.toNat % 8 = 0) ∧ 16 * n.toNat < 2 ^ 63

/-- `PointOk` in a later memory. -/
theorem PointOk.mono {env : Env} {m M X : MachineState} {P N : Word} (h : PointOk env m M P N)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) : PointOk env m X P N :=
  h.imp id fun ⟨a, b, c, d⟩ => ⟨a, b, c, by omega⟩

/-- **After `reserve`** of `n` more on the point's header (`n` its capacity, `0` its length): the facts `S111`
    keeps of memory. -/
theorem rs_after {env : Env} {ret top : Word} {regs : Reg → Word} {m M4 m3 : MachineState} {n P : Word}
    {r r3 : Reg → Word} (hC : Ctx env top regs m) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 336 ≤ top.toNat)
    (hB : BaseM env ret top regs m M4) (hF : F1 top regs M4)
    (h78 : M4.getMem (top + 18446744073709551400#64) = regs .x13)
    (h88 : M4.getMem (top + 18446744073709551416#64) = regs .x14)
    (hc4 : M4.getMem (top + 18446744073709551424#64) = n) (hp4 : M4.getMem (top + 18446744073709551432#64) = P)
    (hl4 : M4.getMem (top + 18446744073709551440#64) = 0#64) (hPt : PointOk env m M4 P n)
    (hr10 : r .x10 = top + 18446744073709551424#64) (hr11 : r .x11 = n)
    (hf : env.Frame (top + 18446744073709551280#64) (GrowOut r M4) M4 m3) (hc : m3.code = M4.code)
    (hs : env.Static m3) (hpost : RsPost env r M4 r3 m3)
    (hk : ∀ a : Word, top + 18446744073709551280#64 ≤ a → ¬ GrowOut r M4 a → m3.getMem a = M4.getMem a) :
    BaseM env ret top regs m m3 ∧ F1 top regs m3 ∧
      m3.getMem (top + 18446744073709551400#64) = regs .x13 ∧
      m3.getMem (top + 18446744073709551416#64) = regs .x14 ∧
      m3.getMem (top + 18446744073709551440#64) = 0#64 ∧
      PointOk env m m3 (m3.getMem (top + 18446744073709551432#64)) n := by
  have e90 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := by tn
  have e98 : (top + 18446744073709551424#64 + 8#64).toNat = top.toNat - 184 := by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; tn
  have gin : ∀ a, GrowOut r M4 a → a.toNat = top.toNat - 192 ∨ a.toNat = top.toNat - 184 := by
    intro a ha
    simp only [GrowOut, Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, hr10] at ha
    rcases ha with h | h <;> rw [h]
    · exact .inl e90
    · exact .inr e98
  obtain ⟨hB3, rd3⟩ := base_callF hC hB hlim hf hc hs (fun a ha => by
    rcases gin a ha with h | h <;> exact .inl ⟨by omega, by omega⟩) hk hx2
  have rdw : ∀ c : Word, top.toNat - 336 ≤ (top + c).toNat → (top + c).toNat + 8 ≤ top.toNat - 192 →
      m3.getMem (top + c) = M4.getMem (top + c) := fun c h1 h2 =>
    rd3 _ h1 fun ha => by rcases gin _ ha with h | h <;> omega
  obtain ⟨f70, f58, f80⟩ := hF
  unfold RsPost at hpost
  obtain ⟨⟨hlen, hkeep, -⟩, -⟩ := hpost
  rw [hr10] at hlen hkeep
  rw [hr11] at hkeep
  have hl0 : vecLen M4 (top + 18446744073709551424#64) = 0#64 := by
    rw [Runtime.VecHdrT.vecLen_eq]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact hl4
  have hcn : vecCap M4 (top + 18446744073709551424#64) = n := by rw [Runtime.VecHdrT.vecCap_eq]; exact hc4
  obtain ⟨-, hpk⟩ := hkeep (by rw [hl0, hcn]; simp)
  simp only [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc, BitVec.reduceAdd] at hpk
  simp only [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc, BitVec.reduceAdd] at hlen
  refine ⟨hB3, ⟨(rdw _ (by tn) (by tn)).trans f70, (rdw _ (by tn) (by tn)).trans f58,
    (rdw _ (by tn) (by tn)).trans f80⟩, (rdw _ (by tn) (by tn)).trans h78, (rdw _ (by tn) (by tn)).trans h88,
    hlen.trans hl4, ?_⟩
  rw [hpk, hp4]
  exact hPt.mono hf.1

set_option hygiene false in
/-- A frame word read through the header's stores and the call before them (`rdw`), then `h`. -/
local macro "rd4" h:term : tactic => `(tactic| (
  simp (disch := decide) only [Transcript.getMem_setMem_off]
  rw [rdw _ (by tn)]
  simp (disch := decide) only [Transcript.getMem_setMem_off]
  exact $h))

set_option hygiene false in
/-- The point's buffer after `alloc` and the header's three stores. -/
local macro "alloc_pre" : tactic => `(tactic| (
    obtain ⟨hB1, rd1⟩ := base_callF hC b0 hlim hret1_14 hret1_19 hret1_15 (fun _ h => h.elim)
      (fun a ha _ => keep1_1 a ha) hx2
    have hb1 : BufT env m1 (M.getMem (top + 18446744073709551440#64)) (r1 .x10) 16 := by
      have := hW.next_ge
      rw [hsh] at hret1_18
      exact .inr ⟨by omega, by unfold Env.Live; omega, hret1_17⟩
    obtain ⟨b2, n2⟩ := base_slot (a := top + 18446744073709551424#64)
      (v := M.getMem (top + 18446744073709551440#64)) hC hB1 hlim (by tn) (by tn)
    obtain ⟨b3, n3⟩ := base_slot (a := top + 18446744073709551432#64) (v := r1 .x10) hC b2 hlim (by tn) (by tn)
    obtain ⟨b4, n4⟩ := base_slot (a := top + 18446744073709551440#64) (v := 0#64) hC b3 hlim (by tn) (by tn)))

set_option rv_sym.heap true in
/-- **The point's buffer and header** (instructions 65 to 110): to `reserve`'s return. -/
theorem pt1_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needR needH : Nat} (hnA : 336 + needA ≤ need) (hnR : 336 + needR ≤ need)
    (hnH : 336 + needH ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hx2 : regs .x2 = top)
    (hok : ∀ C n R M, S111 env ret top regs m C n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 222, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S65 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, h8, h21, hV, h78, h88, hB, hF⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have hal' : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hres' := rs_seal hres
  obtain ⟨hbuf, hlc, hcs⟩ := Layout.FormReprT.vecT_buf hV
  rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecPtr_eq] at hbuf
  rw [Runtime.VecHdrT.vecLen_eq] at hlc
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hbuf hlc
  have hn16 : 16 * (M.getMem (top + 18446744073709551440#64)).toNat < 2 ^ 63 := by omega
  have hCw : (M.getMem (top + 18446744073709551440#64)).toNat = 0 ∨
      InWin env (M.getMem (top + 18446744073709551432#64)) (16 * (M.getMem (top + 18446744073709551440#64)).toNat) ∧
        (M.getMem (top + 18446744073709551432#64)).toNat % 8 = 0 := by
    have := hB.1.1.2.1
    rcases hbuf with h0 | ⟨h1, h2, h3⟩
    · exact .inl h0
    · unfold Env.Live at h2; exact .inr ⟨.inl ⟨h1, by omega⟩, h3⟩
  have hsh : ((M.getMem (top + 18446744073709551440#64)) <<< 4).toNat =
      16 * (M.getMem (top + 18446744073709551440#64)).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have hR' := And.intro hR (And.intro h8 h21)
  clear hR h8 h21 hbuf hlc hcs hV
  rv_introT hR'
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro h78 h88)))
  clear hB hF h78 h88
  rv_symT hp stop [222] with [hL, hlim, hsh, hn16] using [hal', hres', hhe]
  all_goals
    obtain ⟨hB, hF, h78, h88⟩ := hX.down
    obtain ⟨b0, n0⟩ := base_slot (a := top + 18446744073709551288#64)
      (v := M.getMem (top + 18446744073709551448#64)) hC hB hlim (by tn) (by tn)
  · alloc_pre
    refine rspre_of (cap := M.getMem (top + 18446744073709551440#64)) (ptr := r1 .x10)
      (a := top + 18446744073709551424#64) (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) hlim hW.top_le (by tn) (by tn)
      (by tn) ?_ ?_ ?_ (hb1.mono (by rw [n4, n3, n2])) (by omega) <;>
    simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off,
      MachineState.getMem_setMem_eq]
  · alloc_pre
    obtain ⟨f70, f58, f80⟩ := hF
    have rdw : ∀ c : Word, top.toNat - 336 ≤ (top + c).toNat → m1.getMem (top + c) =
        (M.setMem (top + 18446744073709551288#64) (M.getMem (top + 18446744073709551448#64))).getMem (top + c) :=
      fun c h => rd1 _ h id
    have hnx4 := b4.1.1.2.1
    rw [n4, n3, n2] at hnx4
    rw [hsh] at hret1_18
    obtain ⟨B3, F3, a78, a88, a0, pt⟩ := rs_after (n := M.getMem (top + 18446744073709551440#64)) (P := r1 .x10)
      hC hx2 hlim b4 ⟨by rd4 f70, by rd4 f58, by rd4 f80⟩ (by rd4 h78) (by rd4 h88)
      (by simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq])
      (by simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq])
      (by simp only [MachineState.getMem_setMem_eq]) (.inr ⟨.inl ⟨by have := hW.next_ge; omega, by omega⟩, hret1_17,
        by omega, by rw [n4, n3, n2]; omega⟩)
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) hret3_14 hret3_17 hret3_15 hret3_16
      keep3_1
    exact hok _ _ _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, B3, F3, a78, a88, a0, pt, hCw,
      hn16⟩
  · refine rspre_of (cap := 0#64) (ptr := 8#64)
      (a := top + 18446744073709551424#64) (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) hlim hW.top_le (by tn) (by tn)
      (by tn) ?_ ?_ ?_ (.inl rfl) (by decide) <;>
    simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off,
      MachineState.getMem_setMem_eq]
  · have hz : M.getMem (top + 18446744073709551440#64) = 0#64 := by
      have e := congrArg BitVec.toNat hc
      rw [BitVec.toNat_add, hsh] at e
      exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)
    obtain ⟨f70, f58, f80⟩ := hF
    obtain ⟨c2, n2⟩ := base_slot (a := top + 18446744073709551424#64) (v := 0#64) hC b0 hlim (by tn) (by tn)
    obtain ⟨c3, n3⟩ := base_slot (a := top + 18446744073709551432#64) (v := 8#64) hC c2 hlim (by tn) (by tn)
    obtain ⟨c4, n4⟩ := base_slot (a := top + 18446744073709551440#64) (v := 0#64) hC c3 hlim (by tn) (by tn)
    obtain ⟨B3, F3, a78, a88, a0, pt⟩ := rs_after (n := M.getMem (top + 18446744073709551440#64)) (P := 8#64)
      hC hx2 hlim c4
      ⟨by simp (disch := decide) only [Transcript.getMem_setMem_off]; exact f70,
        by simp (disch := decide) only [Transcript.getMem_setMem_off]; exact f58,
        by simp (disch := decide) only [Transcript.getMem_setMem_off]; exact f80⟩
      (by simp (disch := decide) only [Transcript.getMem_setMem_off]; exact h78)
      (by simp (disch := decide) only [Transcript.getMem_setMem_off]; exact h88)
      (by simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]; exact hz.symm)
      (by simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq])
      (by simp only [MachineState.getMem_setMem_eq])
      (.inl (by rw [hz]; rfl))
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) hret4_14 hret4_17 hret4_15 hret4_16
      keep4_1
    exact hok _ _ _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, B3, F3, a78, a88, a0, pt, hCw,
      hn16⟩

/-- The count the code recomputes from `16 n`: `((16 n - 16) >> 4) + 1 = n`, for `1 ≤ n`, `16 n < 2^63`. -/
theorem count_eq {n : Word} (h1 : n.toNat ≠ 0) (h2 : 16 * n.toNat < 2 ^ 63) :
    0#64 + (n <<< 4 + 18446744073709551600#64) >>> 4 + 1#64 = n := by
  have hs : (n <<< 4).toNat = 16 * n.toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have e1 : (n <<< 4 + 18446744073709551600#64).toNat = 16 * n.toNat - 16 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hs]; omega
  have e2 : ((n <<< 4 + 18446744073709551600#64) >>> 4).toNat = n.toNat - 1 := by
    rw [BitVec.toNat_ushiftRight, e1, Nat.shiftRight_eq_div_pow]; omega
  have z0 : (0#64 : Word).toNat = 0 := rfl
  have z1 : (1#64 : Word).toNat = 1 := rfl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, e2, z0, z1]
  omega

/-- The ten stores of instructions 113 to 121 and 132 (or 141) into the frame. -/
abbrev spill (M : MachineState) (top : Word) (regs : Reg → Word) (P y N : Word) : MachineState :=
  (((((((((M.setMem (top + 18446744073709551352#64) (regs .x11)).setMem (top + 18446744073709551344#64) P).setMem
    (top + 18446744073709551336#64) (regs .x10)).setMem (top + 18446744073709551328#64) (regs .x28)).setMem
    (top + 18446744073709551304#64) (regs .x30)).setMem (top + 18446744073709551296#64) (regs .x29)).setMem
    (top + 18446744073709551320#64) (regs .x17)).setMem (top + 18446744073709551312#64) (regs .x15)).setMem
    (top + 18446744073709551280#64) y).setMem (top + 18446744073709551376#64) N

/-- **`BaseM` and `FW` after the spills.** -/
theorem spill_ok {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {P y N : Word}
    (hC : Ctx env top regs m) (hB : BaseM env ret top regs m M) (hF : F1 top regs M)
    (h78 : M.getMem (top + 18446744073709551400#64) = regs .x13)
    (h88 : M.getMem (top + 18446744073709551416#64) = regs .x14)
    (hlim : env.stackLimit.toNat + 336 ≤ top.toNat) :
    BaseM env ret top regs m (spill M top regs P y N) ∧ FW top regs P N (spill M top regs P y N) ∧
      env.next (spill M top regs P y N) = env.next M := by
  obtain ⟨b1, n1⟩ := base_slot (a := top + 18446744073709551352#64) (v := regs .x11) hC hB hlim (by tn) (by tn)
  obtain ⟨b2, n2⟩ := base_slot (a := top + 18446744073709551344#64) (v := P) hC b1 hlim (by tn) (by tn)
  obtain ⟨b3, n3⟩ := base_slot (a := top + 18446744073709551336#64) (v := regs .x10) hC b2 hlim (by tn) (by tn)
  obtain ⟨b4, n4⟩ := base_slot (a := top + 18446744073709551328#64) (v := regs .x28) hC b3 hlim (by tn) (by tn)
  obtain ⟨b5, n5⟩ := base_slot (a := top + 18446744073709551304#64) (v := regs .x30) hC b4 hlim (by tn) (by tn)
  obtain ⟨b6, n6⟩ := base_slot (a := top + 18446744073709551296#64) (v := regs .x29) hC b5 hlim (by tn) (by tn)
  obtain ⟨b7, n7⟩ := base_slot (a := top + 18446744073709551320#64) (v := regs .x17) hC b6 hlim (by tn) (by tn)
  obtain ⟨b8, n8⟩ := base_slot (a := top + 18446744073709551312#64) (v := regs .x15) hC b7 hlim (by tn) (by tn)
  obtain ⟨b9, n9⟩ := base_slot (a := top + 18446744073709551280#64) (v := y) hC b8 hlim (by tn) (by tn)
  obtain ⟨b10, n10⟩ := base_slot (a := top + 18446744073709551376#64) (v := N) hC b9 hlim (by tn) (by tn)
  obtain ⟨f70, f58, f80⟩ := hF
  refine ⟨b10, ?_, by rw [n10, n9, n8, n7, n6, n5, n4, n3, n2, n1]⟩
  simp (disch := decide) only [FW, spill, Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
  exact ⟨f70, f58, f80, h78, h88, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

set_option rv_sym.heap true in
/-- **The spills and the reversal's set-up** (instructions 111 to 132, or 141): to the loop's head (instruction
    133) or, with no challenges, to instruction 142. -/
theorem pt2_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) {C n : Word}
    (hloop : ∀ P R M, L2 env ret top regs m P n C 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 266, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ P R M, S142 env ret top regs m P n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 284, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S111 env ret top regs m C n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 222, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, hF, h78, h88, ha0, hPt, hCw, hn16⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  rv_introT hR
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro h78 (And.intro h88 hPt))))
  clear hB hF h78 h88 hPt
  rv_symT hp stop [266, 284] with [hlim]
  all_goals obtain ⟨hB, hF, h78, h88, hPt⟩ := hX.down
  · subst hc
    rw [ha0]
    obtain ⟨b, F, nx⟩ := spill_ok (P := M.getMem (top + 18446744073709551432#64)) (y := R .x18) (N := 0#64)
      hC hB hF h78 h88 hlim
    refine hok _ _ (spill M top regs (M.getMem (top + 18446744073709551432#64)) (R .x18) 0#64)
      ⟨⟨?_, ?_⟩, b, F, .inl (by decide)⟩ <;> simp only [Tactic.rf]
  · have hn1 : n.toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    rw [ha0, count_eq hn1 hn16]
    obtain ⟨b, F, nx⟩ := spill_ok (P := M.getMem (top + 18446744073709551432#64)) (y := R .x18) (N := n)
      hC hB hF h78 h88 hlim
    obtain h0 | ⟨hPw, hPa, hP1, hP2⟩ := hPt
    · exact absurd h0 hn1
    obtain h0 | ⟨hCw', hCa⟩ := hCw
    · exact absurd h0 hn1
    have hsh : (n <<< 4).toNat = 16 * n.toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
    have hlP := hPw.lt
    have hlC := hCw'.lt
    have hC8 : 8 ≤ C.toNat := by unfold InWin at hCw'; omega
    refine hloop _ _ (spill M top regs (M.getMem (top + 18446744073709551432#64)) (R .x18) n)
      ⟨⟨?_, ?_, ?_⟩, ?_, ?_, by omega, b, F, hPw, hPa, hP1, by rw [nx]; exact hP2, hCw', hCa⟩
    all_goals simp only [Tactic.rf]
    · have z : (0#64 : Word) <<< 4 = 0#64 := rfl
      rw [z, BitVec.zero_add, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · rw [BitVec.toNat_add, hsh, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

end Rv64mc.Proof.Bus.TableSumcheckT
