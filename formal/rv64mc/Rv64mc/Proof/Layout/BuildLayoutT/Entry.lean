/-
  Rv64mc.Proof.Layout.BuildLayoutT.Entry

  `build_layout` (function 45) from its entry to label 48: the prologue's thirteen stores (`ent`, `ent_ok`), the
  bytecode's length a power of two (its `ctz` read in the de Bruijn tables, `tables`), `log_memory - 1 ≤ 29`, and the
  loop over the rows (labels 42 to 47, `rows_loop`: every row at most `2^30`). Every failed check stores `Err` at
  `sret` (`err_mem`) and returns through label 87 (`ret_ok`, the thirteen saved words reloaded).

  `ER regs R`: the registers every part up to the heights' allocation keeps: the arguments `sret`, the bytecode,
  `log_memory` and the rows' length in their registers, the rows' pointer in `x20`, the other saved registers as at
  entry.

  ## Main definitions

  * `tables`, `ent`, `ER`, `LR`

  ## Main results

  * `Mem.sv`, `al8`, `byte_in`, `err_mem`, `ret_ok`, `ent_ok`, `rows_loop`
-/

import Rv64mc.Proof.Layout.BuildLayoutT.Base
import Rv64mc.Proof.Hash.KeccakFT
import Rv64mc.Gen.Tmpl.Verifier.Layout.BuildLayout

namespace Rv64mc.Proof.Layout.BuildLayoutT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

/-- The two constant tables of the bytecode length's `ctz` (the de Bruijn multiplier and its 64-byte index). -/
abbrev tables (L : Link) : List (DataRef × List Word) :=
  [(L.d_c8_14ca7de5, Gen.Verifier.Layout.BuildLayout.d_c8_14ca7de5_words),
    (L.d_c64_b1d69b10, Gen.Verifier.Layout.BuildLayout.d_c64_b1d69b10_words)]

/-- The thirteen saved words, read off `Mem`. -/
theorem Mem.sv {ret top : Word} {regs : Reg → Word} {m M : MachineState} (h : Mem env ret top regs m M) :
    M.getMem (top + 18446744073709551608#64) = ret ∧ M.getMem (top + 18446744073709551600#64) = regs .x8 ∧
    M.getMem (top + 18446744073709551592#64) = regs .x9 ∧ M.getMem (top + 18446744073709551584#64) = regs .x18 ∧
    M.getMem (top + 18446744073709551576#64) = regs .x19 ∧ M.getMem (top + 18446744073709551568#64) = regs .x20 ∧
    M.getMem (top + 18446744073709551560#64) = regs .x21 ∧ M.getMem (top + 18446744073709551552#64) = regs .x22 ∧
    M.getMem (top + 18446744073709551544#64) = regs .x23 ∧ M.getMem (top + 18446744073709551536#64) = regs .x24 ∧
    M.getMem (top + 18446744073709551528#64) = regs .x25 ∧ M.getMem (top + 18446744073709551520#64) = regs .x26 ∧
    M.getMem (top + 18446744073709551512#64) = regs .x27 := by
  obtain ⟨-, -, -, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-- A sum of multiples of 8 is one. -/
theorem al8 {a c : Word} (ha : a.toNat % 8 = 0) (hc : c.toNat % 8 = 0) : (a + c).toNat % 8 = 0 := by
  rw [BitVec.toNat_add]; omega

/-- A byte of a 64-byte table in a window, at an offset `z >>> 58`, is in a window. -/
theorem byte_in {B : Word} (hB : inWindow B 64 = true) (z : Word) : inWindow (B + z >>> 58) 1 = true := by
  have hz : (z >>> 58).toNat < 64 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := z.isLt; omega
  rw [inWindow_iff] at hB ⊢
  rw [BitVec.toNat_add]; omega

/-- **`Err` stored at `sret`** (its two words): `Mem` kept, and the postcondition, `Err`'s niche in the first word. -/
theorem err_mem {ret top : Word} {regs : Reg → Word} {m M : MachineState} {v : Word}
    (h2 : regs .x2 = top) (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (hpre : PreT env regs m)
    (hM : Mem env ret top regs m M) :
    Mem env ret top regs m ((M.setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) v) ∧
      ∀ r', PostT env regs m r' ((M.setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) v) := by
  obtain ⟨⟨hs1, hs2⟩, -⟩ := hpre
  rw [h2] at hs1
  have hlay := env.layout
  have hx := hM.1.2.1
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have hn1 : regs .x10 ≠ env.nextAddr := Tactic.ne_of_toNat (by omega)
  have hn2 : regs .x10 + 8#64 ≠ env.nextAddr := Tactic.ne_of_toNat (by omega)
  obtain ⟨hF, hc, hS, hsv⟩ := hM
  refine ⟨⟨Tactic.frame_out (Tactic.frame_out hF ⟨by omega, by omega⟩ hn1)
    (show InRange (regs .x10) 192 (regs .x10 + 8#64) from ⟨by omega, by omega⟩) hn2, by simp [hc],
    Tactic.static_store (Tactic.static_store hS (.inr (by omega))) (.inr (by omega)),
    Runtime.SavedT.Saved.keep (K := 104) (by omega) (fun a h1 h2 => ?_) Runtime.SavedT.slots_le hsv⟩,
    fun _ h => absurd ?_ h⟩
  · rw [get_ne (by omega), get_ne (by omega)]
  · rw [get_ne (by omega), MachineState.getMem_setMem_eq]

set_option rv_sym.heap true in
/-- **The return**, from label 87 (pc 174): the thirteen saved words reloaded, the frame popped. -/
theorem ret_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (_hL : L.WF p)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (h16 : top.toNat % 16 = 0) :
    ∀ R M, R .x2 = top + 18446744073709551072#64 → Mem env ret top regs m M →
      (∀ r', PostT env regs m r' M) → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 174, ret, top⟩ :: rest, R, M⟩ := by
  intro R M r2 hM hP
  have hS := fun _ : True => hM.sv
  rv_introT r2
  rv_symT hp with [_hL]
  all_goals first
    | exact hM.1
    | exact hM.2.2.1
    | exact hM.2.1
    | exact hP R
    | (obtain ⟨-, -, -, -, -, -, s21, s22, s23, s24, s25, s26, s27⟩ := hS trivial
       simp only [s21, s22, s23, s24, s25, s26, s27])

/-- The prologue's thirteen stores. -/
def ent (m : MachineState) (top ret : Word) (regs : Reg → Word) : MachineState :=
  ((((((((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64) (regs .x8)).setMem
    (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64) (regs .x18)).setMem
    (top + 18446744073709551576#64) (regs .x19)).setMem (top + 18446744073709551568#64) (regs .x20)).setMem
    (top + 18446744073709551560#64) (regs .x21)).setMem (top + 18446744073709551552#64) (regs .x22)).setMem
    (top + 18446744073709551544#64) (regs .x23)).setMem (top + 18446744073709551536#64) (regs .x24)).setMem
    (top + 18446744073709551528#64) (regs .x25)).setMem (top + 18446744073709551520#64) (regs .x26)).setMem
    (top + 18446744073709551512#64) (regs .x27)

/-- The saved slots' addresses as numbers. -/
theorem qs {top : Word} (h : 104 ≤ top.toNat) :
    (top + 18446744073709551608#64).toNat = top.toNat - 8 ∧ (top + 18446744073709551600#64).toNat = top.toNat - 16 ∧
    (top + 18446744073709551592#64).toNat = top.toNat - 24 ∧ (top + 18446744073709551584#64).toNat = top.toNat - 32 ∧
    (top + 18446744073709551576#64).toNat = top.toNat - 40 ∧ (top + 18446744073709551568#64).toNat = top.toNat - 48 ∧
    (top + 18446744073709551560#64).toNat = top.toNat - 56 ∧ (top + 18446744073709551552#64).toNat = top.toNat - 64 ∧
    (top + 18446744073709551544#64).toNat = top.toNat - 72 ∧ (top + 18446744073709551536#64).toNat = top.toNat - 80 ∧
    (top + 18446744073709551528#64).toNat = top.toNat - 88 ∧ (top + 18446744073709551520#64).toNat = top.toNat - 96 ∧
    (top + 18446744073709551512#64).toNat = top.toNat - 104 :=
  ⟨top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega),
    top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega),
    top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega), top_sub rfl (by omega),
    top_sub rfl (by omega)⟩

/-- **The prologue** gives `Mem`. -/
theorem ent_ok {m : MachineState} {top ret : Word} {regs : Reg → Word} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (hS : env.Static m) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) :
    Mem env ret top regs m (ent m top ret regs) := by
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13⟩ := qs (top := top) (by omega)
  refine ⟨?_, by unfold ent; simp only [MachineState.code_setMem], ?_, ?_⟩
  · unfold ent
    repeat refine Tactic.frame_slot ?_ (by omega) (by omega)
    exact Env.Frame.refl hnx
  · unfold ent
    repeat (first | exact hS | refine Env.static_setMem_stack ?_ (by omega))
  · unfold ent
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;>
      (repeat rw [get_ne (by omega)]) <;> rw [MachineState.getMem_setMem_eq]

/-- **The registers kept to the heights' allocation**: `sret`, the bytecode, `log_memory` and the rows' length as at
    entry, the rows' pointer in `x20`, the other saved registers as at entry. -/
def ER (regs R : Reg → Word) : Prop :=
  R .x10 = regs .x10 ∧ R .x11 = regs .x11 ∧ R .x12 = regs .x12 ∧ R .x14 = regs .x14 ∧ R .x20 = regs .x13 ∧
    R .x8 = regs .x8 ∧ R .x9 = regs .x9 ∧ R .x18 = regs .x18 ∧ R .x19 = regs .x19 ∧ R .x21 = regs .x21 ∧
    R .x22 = regs .x22 ∧ R .x23 = regs .x23 ∧ R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧
    R .x27 = regs .x27

/-- **The rows loop's head** (label 42) with `k` rows left: `ER`, `Mem`, the byte count `x16 = 8 k`, the cursor `x5`
    at row `n - k`, the bound `x17 = 2^30 + 1`. -/
def LR (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551072#64 ∧ ER regs R ∧ Mem env ret top regs m M ∧ k ≤ (regs .x14).toNat ∧
    R .x16 = BitVec.ofNat 64 (8 * k) ∧ R .x5 = regs .x13 + BitVec.ofNat 64 (8 * ((regs .x14).toNat - k)) ∧
    R .x17 = 1073741825#64

set_option rv_sym.heap true in
/-- **The rows loop**, from its head (pc 84) to label 48 (pc 96), or a row past `2^30` and the return with `Err`. -/
theorem rows_loop {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (h2 : regs .x2 = top) (hpre : PreT env regs m)
    (h48 : ∀ R M, R .x2 = top + 18446744073709551072#64 → ER regs R → Mem env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 96, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LR env top ret regs m k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 84, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LR env top ret regs m) fun k R M hI ih => ?_
  obtain ⟨r2, hE, hM, hkn, r16, r5, r17⟩ := hI
  have hlay := env.layout
  have htl := hW.top_le
  have hrows := hpre.2.2.2.2
  have hs := hpre.1
  have hal := hpre.2.1
  rw [h2] at hs
  unfold PlacementNextT.StackObj at hs
  have r10 := hE.1
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hsw : InWin env (regs .x10) 192 := .inr ⟨by omega, hs.2⟩
  replace hM : True → Mem env ret top regs m M := fun _ => hM
  replace hE : True → ER regs R := fun _ => hE
  rv_introT r2
  rv_symT hp stop [84, 96, 174] with [hL]
  · exact h48 _ _ (by rw [Tactic.rf_get_x2]) (hE trivial) (hM trivial)
  all_goals
    have hk0 : k ≠ 0 := fun h0 => absurd (show R .x16 = 0#64 by rw [r16, h0]) (by assumption)
    have hn0 : (regs .x14).toNat ≠ 0 := by omega
    obtain ⟨hwr, har⟩ := hrows.resolve_left hn0
    have hlt := hwr.lt
    have e5 : (R .x5).toNat = (regs .x13).toNat + 8 * ((regs .x14).toNat - k) := by
      rw [r5, toNat_add_ofNat (by omega)]
    obtain ⟨w5, a5⟩ := hwr.dword hWM har e5 (by omega) (by omega)
  · exact w5
  · exact a5
  · refine ih (k - 1) _ _ (by omega) ⟨by rw [Tactic.rf_get_x2], ?_, hM trivial, by omega, ?_, ?_, ?_⟩
    · obtain ⟨e10, e11, e12, e14, e20, e8, e9, e18, e19, e21, e22, e23, e24, e25, e26, e27⟩ := hE trivial
      exact ⟨e10, e11, e12, e14, e20, e8, e9, e18, e19, e21, e22, e23, e24, e25, e26, e27⟩
    · rw [Tactic.rf_get_x16, r16, show 8 * k = 8 * (k - 1) + 8 by omega, ← BitVec.ofNat_add_ofNat, BitVec.add_assoc,
        show (8#64 + 18446744073709551608#64 : Word) = 0#64 from rfl, BitVec.add_zero]
    · rw [Tactic.rf_get_x5, r5, BitVec.add_assoc, BitVec.ofNat_add_ofNat]; congr 2; omega
    · rw [Tactic.rf_get_x17]; exact r17
  · obtain ⟨hM', hP⟩ := err_mem (v := 15#64) h2 hlim hpre (hM trivial)
    rw [← r10] at hM' hP
    exact ret_ok hp hL hk hW hlim h16 _ _ (by rw [Tactic.rf_get_x2]) hM' hP

end Rv64mc.Proof.Layout.BuildLayoutT
