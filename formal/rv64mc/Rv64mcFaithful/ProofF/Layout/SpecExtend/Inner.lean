/-
  Rv64mcFaithful.ProofF.Layout.SpecExtend.Inner

  **One term of a form cloned** (labels 92 to 115, 79 to 91): from the inner loop's head with `j` terms cloned
  (`Cl k j`, pc 184), the source term `j`'s monomial cloned (`mono_clone`: the inlined allocation, `halt` without
  `Room`, then `memcpy`; for an empty monomial the dangling pointer 8), the term stored (`term_store`), to the head
  with `j + 1` (`Cl k (j + 1)`) or, the form done, to the store (`Sf k`, pc 76).

  ## Main results

  * `inner_ok`
-/

import Rv64mcFaithful.ProofF.Layout.SpecExtend.Next
import Rv64mcFaithful.ProofF.Layout.SpecExtend.SrcTerm

namespace Rv64mc.ProofF.Layout.SpecExtend

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT AffW AffPost)
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.GenF.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend (Link tmpl)

open Lean Elab Tactic in
/-- Run `t` only on a goal whose head (or, for an equation, whose left side's head) is named `n`. -/
local elab "on_head " n:ident " => " t:tactic : tactic => do
  let tgt := (← instantiateMVars (← getMainTarget)).consumeMData
  let hd (e : Expr) : Name := e.consumeMData.getAppFn.constName?.getD .anonymous
  let h := if tgt.isAppOfArity ``Eq 3 then hd (tgt.getArg! 1) else hd tgt
  if h.toString.endsWith n.getId.toString then evalTactic t else throwError "on_head: {h} {tgt.getAppFn}"

open Lean Elab Tactic in
/-- `assumption`, matching types up to reducible unfolding only (no literal arithmetic). -/
local elab "assumption_syn" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ← Meta.withReducible (Meta.isDefEq (← instantiateMVars d.type) tgt) then
      closeMainGoal `assumption_syn d.toExpr
      return
  throwError "assumption_syn: none"

/-- **`Cl` from `TS`** and the inner loop's registers. -/
theorem cl_of_ts {env : EnvH} {top ret : Word} {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole}
    {τ res : Nat} {fs src : List Form} {ebsL : List (List Hole)} {sbs : List Hole} {k Cp : Nat} {Pd : Word}
    {bufB : List Hole} {C : List (List Hole)} {g : LHeap} {lv : List Hole} {Mk : MachineState}
    (hOM : OuMem env top ret m0 R0 live own τ res fs src ebsL sbs k Cp Pd bufB C g lv Mk) {f : Form}
    (hf : src[k]? = some f) {fp q : Word} (hfp : Mk.getMem (R0 .x11 + BitVec.ofNat 64 (24 * k) + 8#64) = fp)
    {qB : List Hole} {j : Nat} {M : MachineState} {g' : LHeap} {lv' : List Hole} {T : List (List Hole)}
    (hTS : TS env top m0 R0 live own τ (spent res src (k + 1)) lv Mk f q qB j (spent res src k) M g' lv' T)
    (hqB : BufH q (40 * f.terms.length) qB) (hqn : q.toNat + 40 * f.terms.length < 2 ^ 64)
    (hj : j < f.terms.length) {R : Reg → Word} (h2 : R .x2 = top + 18446744073709551440#64)
    (h19 : R .x19 = BitVec.ofNat 64 (fs.length + k)) (h25 : R .x25 = BitVec.ofNat 64 k)
    (h27 : R .x27 = 0xa0002008#64) (h20 : R .x20 = BitVec.ofNat 64 f.terms.length)
    (h21 : R .x21 = BitVec.ofNat 64 (40 * (f.terms.length - j)))
    (h8 : R .x8 = BitVec.ofNat 64 (f.terms.length - j)) (h18 : R .x18 = fp + BitVec.ofNat 64 (40 * j))
    (h9 : R .x9 = q + BitVec.ofNat 64 (40 * j + 16)) :
    Cl env top ret m0 R0 live own τ res fs src ebsL sbs k j R M := by
  obtain ⟨hfr, hS, hcode, hsq, hTl, harr, hA, hperm, hhi, hnew⟩ := hTS
  exact ⟨Cp, Pd, bufB, C, g, lv, Mk, f, fp, q, qB, T, g', lv', hOM, hf, hfr, hS, hcode, hfp, h2, h19, h25, h27, h20,
    h21, h8, h18, h9, hsq, hj, hqB, hqn, by omega, hTl, harr, hA, hperm, hhi, hnew⟩

/-- **`Sf` from `TS`** with every term cloned. -/
theorem sf_of_ts {env : EnvH} {top ret : Word} {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole}
    {τ res : Nat} {fs src : List Form} {ebsL : List (List Hole)} {sbs : List Hole} {k Cp : Nat} {Pd : Word}
    {bufB : List Hole} {C : List (List Hole)} {g : LHeap} {lv : List Hole} {Mk : MachineState}
    (hOM : OuMem env top ret m0 R0 live own τ res fs src ebsL sbs k Cp Pd bufB C g lv Mk) {f : Form}
    (hf : src[k]? = some f) {q : Word} {qB : List Hole} {M : MachineState} {g' : LHeap} {lv' : List Hole}
    {T : List (List Hole)}
    (hTS : TS env top m0 R0 live own τ (spent res src (k + 1)) lv Mk f q qB f.terms.length (spent res src k) M g'
      lv' T)
    (hqB : BufH q (40 * f.terms.length) qB) (hqn : q.toNat + 40 * f.terms.length < 2 ^ 64) {R : Reg → Word}
    (h2 : R .x2 = top + 18446744073709551440#64) (h19 : R .x19 = BitVec.ofNat 64 (fs.length + k))
    (h25 : R .x25 = BitVec.ofNat 64 k) (h27 : R .x27 = 0xa0002008#64)
    (h20 : R .x20 = BitVec.ofNat 64 f.terms.length) (h12 : R .x12 = q) :
    Sf env top ret m0 R0 live own τ res fs src ebsL sbs k R M := by
  obtain ⟨hfr, hS, hcode, -, hTl, harr, hA, hperm, hhi, hnew⟩ := hTS
  rw [List.take_of_length_le (le_refl _)] at harr hhi
  refine ⟨Cp, Pd, bufB, C, g, lv, Mk, f, q, qB, T, g', lv', hOM, hf, hfr, hS, hcode, h2, h19, h25, h27, h20, h12,
    hqB, hqn, hTl, harr, hA, hperm, ?_, hnew⟩
  rw [spent_succ hf]
  simp only [cloneCost, monoCost, mcost, GenF.Layouts.VecUsizeE.byteSize] at hhi ⊢
  omega

/-- **The inner loop's exit** (pc 76): the terms done, to the store. -/
theorem sf_exit {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {top ret : Word} {m0 : MachineState}
    {R0 : Reg → Word} {live own : List Hole} {τ res : Nat} {fs src : List Form} {ebsL : List (List Hole)}
    {sbs : List Hole} {k Cp : Nat} {Pd : Word} {bufB : List Hole} {C : List (List Hole)} {g : LHeap}
    {lv : List Hole} {Mk : MachineState} {Q : State rvIsa → Prop} {rest : List Frame}
    (hsf : ∀ R M, Sf env top ret m0 R0 live own τ res fs src ebsL sbs k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 76, ret, top⟩ :: rest, R, M⟩)
    (hOM : OuMem env top ret m0 R0 live own τ res fs src ebsL sbs k Cp Pd bufB C g lv Mk) {f : Form}
    (hf : src[k]? = some f) {q : Word} {qB : List Hole} {j : Nat} {M : MachineState} {g' : LHeap}
    {lv' : List Hole} {T : List (List Hole)}
    (hT : TS env top m0 R0 live own τ (spent res src (k + 1)) lv Mk f q qB (j + 1) (spent res src k) M g' lv' T)
    (hj : j < f.terms.length) (hx : BitVec.ofNat 64 (f.terms.length - j) + 18446744073709551615#64 = 0#64)
    (hqB : BufH q (40 * f.terms.length) qB) (hqn : q.toNat + 40 * f.terms.length < 2 ^ 64) {R : Reg → Word}
    (h2 : R .x2 = top + 18446744073709551440#64) (h19 : R .x19 = BitVec.ofNat 64 (fs.length + k))
    (h25 : R .x25 = BitVec.ofNat 64 k) (h27 : R .x27 = 0xa0002008#64)
    (h20 : R .x20 = BitVec.ofNat 64 f.terms.length) (h12 : R .x12 = M.getMem (top + 18446744073709551480#64)) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 76, ret, top⟩ :: rest, R, M⟩ := by
  have hj1 : j + 1 = f.terms.length := by
    have := congrArg BitVec.toNat hx
    rw [toNat_neg (k := 1) rfl (by rw [toNat_ofNat_lt' (by omega)]; omega), toNat_ofNat_lt' (by omega)] at this
    have : (0#64 : Word).toNat = 0 := rfl
    omega
  rw [hj1] at hT
  exact hsf _ _ (sf_of_ts hOM hf hT hqB hqn h2 h19 h25 h27 h20 (h12.trans hT.2.2.2.1))

/-- **The inner loop's next turn** (pc 184): a term left, to the head with `j + 1` terms. -/
theorem cl_exit {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {top ret : Word} {m0 : MachineState}
    {R0 : Reg → Word} {live own : List Hole} {τ res : Nat} {fs src : List Form} {ebsL : List (List Hole)}
    {sbs : List Hole} {k Cp : Nat} {Pd : Word} {bufB : List Hole} {C : List (List Hole)} {g : LHeap}
    {lv : List Hole} {Mk : MachineState} {Q : State rvIsa → Prop} {rest : List Frame} {j : Nat}
    (hcl : ∀ R M, Cl env top ret m0 R0 live own τ res fs src ebsL sbs k (j + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 184, ret, top⟩ :: rest, R, M⟩)
    (hOM : OuMem env top ret m0 R0 live own τ res fs src ebsL sbs k Cp Pd bufB C g lv Mk) {f : Form}
    (hf : src[k]? = some f) {fp q : Word} (hfp : Mk.getMem (R0 .x11 + BitVec.ofNat 64 (24 * k) + 8#64) = fp)
    {qB : List Hole} {M : MachineState} {g' : LHeap} {lv' : List Hole} {T : List (List Hole)}
    (hT : TS env top m0 R0 live own τ (spent res src (k + 1)) lv Mk f q qB (j + 1) (spent res src k) M g' lv' T)
    (hj : j < f.terms.length) (hx : ¬BitVec.ofNat 64 (f.terms.length - j) + 18446744073709551615#64 = 0#64)
    (hqB : BufH q (40 * f.terms.length) qB) (hqn : q.toNat + 40 * f.terms.length < 2 ^ 64) {R : Reg → Word}
    (h2 : R .x2 = top + 18446744073709551440#64) (h19 : R .x19 = BitVec.ofNat 64 (fs.length + k))
    (h25 : R .x25 = BitVec.ofNat 64 k) (h27 : R .x27 = 0xa0002008#64)
    (h20 : R .x20 = BitVec.ofNat 64 f.terms.length)
    (h21 : R .x21 = BitVec.ofNat 64 (40 * (f.terms.length - j)) + 18446744073709551576#64)
    (h8 : R .x8 = BitVec.ofNat 64 (f.terms.length - j) + 18446744073709551615#64)
    (h18 : R .x18 = fp + BitVec.ofNat 64 (40 * j) + 40#64)
    (h9 : R .x9 = q + BitVec.ofNat 64 (40 * j + 16) + 40#64) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 184, ret, top⟩ :: rest, R, M⟩ := by
  have hj1 : j + 1 < f.terms.length := by
    refine Nat.lt_of_le_of_ne (by omega) fun e => hx ?_
    apply BitVec.eq_of_toNat_eq
    rw [toNat_neg (k := 1) rfl (by rw [toNat_ofNat_lt' (by omega)]; omega), toNat_ofNat_lt' (by omega)]
    show _ = 0
    omega
  refine hcl _ _ (cl_of_ts hOM hf hfp hT hqB hqn hj1 h2 h19 h25 h27 h20 ?_ ?_ ?_ ?_)
  · rw [h21]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_neg (k := 40) rfl (by rw [toNat_ofNat_lt' (by omega)]; omega), toNat_ofNat_lt' (by omega),
      toNat_ofNat_lt' (by omega)]
    omega
  · rw [h8]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_neg (k := 1) rfl (by rw [toNat_ofNat_lt' (by omega)]; omega), toNat_ofNat_lt' (by omega),
      toNat_ofNat_lt' (by omega)]
    omega
  · rw [h18, addN, show 40 * j + 40 = 40 * (j + 1) by ring]
  · rw [h9, addN, show 40 * j + 16 + 40 = 40 * (j + 1) + 16 by ring]


set_option hygiene false in
/-- An address's number by its equation, then `omega`. -/
local macro "ad" : tactic => `(tactic| (first
  | (rw [eS8]; omega) | (rw [eS16]; omega) | (rw [eS24]; omega) | (rw [eS32]; omega)
  | (rw [ea0]; omega) | (rw [ea1]; omega) | (rw [hx9]; omega) | (rw [ea3]; omega) | (rw [ea4]; omega)
  | (rw [es136]; omega) | (rw [es128]; omega) | (rw [es120]; omega) | (rw [es112]; omega) | omega))


/-- A register of an `rf` register file, by its read lemma (the kernel never unfolds a memory read). -/
local macro "rfr" : tactic => `(tactic| first
  | with_reducible exact Tactic.rf_get_x2 .. | with_reducible exact Tactic.rf_get_x8 ..
  | with_reducible exact Tactic.rf_get_x9 .. | with_reducible exact Tactic.rf_get_x12 ..
  | with_reducible exact Tactic.rf_get_x18 .. | with_reducible exact Tactic.rf_get_x19 ..
  | with_reducible exact Tactic.rf_get_x20 .. | with_reducible exact Tactic.rf_get_x21 ..
  | with_reducible exact Tactic.rf_get_x25 .. | with_reducible exact Tactic.rf_get_x27 ..)

set_option maxHeartbeats 580000 in -- one executor run: 3 calls (the allocation, halt, memcpy), 69 side goals
set_option rv_sym.heap true in
theorem inner_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needM needR : Nat} {top ret : Word}
    {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {fs src : List Form}
    {ebsL : List (List Hole)} {sbs : List Hole}
    (F : Fx env p i L needM needR top m0 R0 live own τ fs src ebsL sbs) {Q : State rvIsa → Prop}
    {rest : List Frame} {k j : Nat}
    (hstop : ∀ fr st r' m', HeapStop env.alloc τ (specExtendP fs src (memNat m0 (R0 .x10).toNat)) R0 m0 r' m' →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hsf : ∀ R M, Sf env top ret m0 R0 live own τ (reserveP (memNat m0 (R0 .x10).toNat) fs.length src.length) fs src
      ebsL sbs k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 76, ret, top⟩ :: rest, R, M⟩)
    (hcl : ∀ R M, Cl env top ret m0 R0 live own τ (reserveP (memNat m0 (R0 .x10).toNat) fs.length src.length) fs src
      ebsL sbs k (j + 1) R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 184, ret, top⟩ :: rest, R, M⟩)
    (R : Reg → Word) (M : MachineState)
    (hC : Cl env top ret m0 R0 live own τ (reserveP (memNat m0 (R0 .x10).toNat) fs.length src.length) fs src ebsL
      sbs k j R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 184, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨Cp, Pd, bufB, C, g, lv, Mk, f, fp, q, qB, T, g', lv', hOM, hf, hfr, hS, hcode, hfp, h2, h19, h25, h27,
    h20, h21, h8, h18, h9, hsq, hj, hqB, hqn, hpos, hTl, harrT, hA', hperm', hhi', hnew⟩ := hC
  have hp := F.hp
  have hL := F.hL
  have ha := F.haff g'.list.holes
  have hh := F.hhalt
  have hcpy := F.hcpy
  obtain ⟨qb, rfl, hqa, hqs⟩ : ∃ qb, qB = [qb] ∧ qb.addr = q.toNat ∧
      qb.size = alignSize (40 * f.terms.length) := by
    rcases hqB with ⟨h0, -⟩ | ⟨-, b, h1, h2, h3⟩
    · omega
    · exact ⟨b, h1, h2, h3⟩
  have hw := F.win
  have hK : True → _ := fun _ => by
    have hstk := F.stk
    have htp := hw.top_le
    have hsl' : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
    obtain ⟨hfp8, hfpb, hfpt, hlenW, hl64, hcoef, hmono, hwords⟩ := src_term F hOM hf hfp hj hfr
    have hcan' := hA'.1.2.2.1
    obtain ⟨-, hqb8, -, hqbb, hqbt⟩ := hcan'.block qb (hperm'.mem_iff.2 (by simp))
    have e1' := hA'.1.1
    have e2' := hA'.1.2.1
    have halq := le_alignSize' (40 * f.terms.length)
    simp only [Hole.stop] at hqbt
    have hq8 : q.toNat % 8 = 0 := by rw [← hqa]; exact Nat.mod_eq_zero_of_dvd hqb8
    have hj40 : 40 * j + 40 ≤ 40 * f.terms.length := by omega
    have hlay := env.layout
    have htl := env.staticLo.isLt
    have eS8 : (fp + BitVec.ofNat 64 (40 * j) + 8#64).toNat = fp.toNat + 40 * j + 8 := by
      rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
    have eS16 : (fp + BitVec.ofNat 64 (40 * j) + 16#64).toNat = fp.toNat + 40 * j + 16 := by
      rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
    have eS24 : (fp + BitVec.ofNat 64 (40 * j) + 24#64).toNat = fp.toNat + 40 * j + 24 := by
      rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
    have eS32 : (fp + BitVec.ofNat 64 (40 * j) + 32#64).toNat = fp.toNat + 40 * j + 32 := by
      rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
    have hx9 : (q + BitVec.ofNat 64 (40 * j + 16)).toNat = q.toNat + 40 * j + 16 := toNat_add_ofNat (by omega)
    have ea0 : (q + BitVec.ofNat 64 (40 * j + 16) + 18446744073709551600#64).toNat = q.toNat + 40 * j := by
      rw [toNat_neg (k := 16) rfl (by omega), hx9]; omega
    have ea1 : (q + BitVec.ofNat 64 (40 * j + 16) + 18446744073709551608#64).toNat = q.toNat + 40 * j + 8 := by
      rw [toNat_neg (k := 8) rfl (by omega), hx9]; omega
    have ea3 : (q + BitVec.ofNat 64 (40 * j + 16) + 8#64).toNat = q.toNat + 40 * j + 24 := by
      rw [toNat_add_ofNat (by omega), hx9]
    have ea4 : (q + BitVec.ofNat 64 (40 * j + 16) + 16#64).toNat = q.toNat + 40 * j + 32 := by
      rw [toNat_add_ofNat (by omega), hx9]
    have es136 : (top + 18446744073709551480#64).toNat = top.toNat - 136 := toNat_neg rfl (by omega)
    have es128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
    have es120 : (top + 18446744073709551496#64).toNat = top.toNat - 120 := toNat_neg rfl (by omega)
    have es112 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := toNat_neg rfl (by omega)
    exact And.intro hfp8 (And.intro hfpb (And.intro hfpt (And.intro hlenW (And.intro hl64 (And.intro hcoef (And.intro
      hmono (And.intro hwords (And.intro hq8 (And.intro hqbb (And.intro hqbt (And.intro eS8 (And.intro eS16
      (And.intro eS24 (And.intro eS32 (And.intro hx9 (And.intro ea0 (And.intro ea1 (And.intro ea3 (And.intro ea4
      (And.intro es136 (And.intro es128 (And.intro es120 (And.intro es112 (And.intro hsl'
      htl))))))))))))))))))))))))
  have hR := And.intro h2 (And.intro h19 (And.intro h25 (And.intro h27 (And.intro h20 (And.intro h21
    (And.intro h8 (And.intro h18 h9)))))))
  rv_introT hR
  rv_symTH hp stop [184, 76] through [158, 160, 74] with [hL] using [ha, hh, hcpy]
  all_goals obtain ⟨hfp8, hfpb, hfpt, hlenW, hl64, hcoef, hmono, hwords, hq8, hqbb, hqbt, eS8, eS16, eS24,
    eS32, hx9, ea0, ea1, ea3, ea4, es136, es128, es120, es112, hsl', htl⟩ := hK trivial
  all_goals have hlay := env.layout
  all_goals have htp := hw.top_le
  all_goals have halq := le_alignSize' (40 * f.terms.length)
  all_goals have e1' := hA'.1.1
  all_goals have e2' := hA'.1.2.1
  all_goals try on_head inWindow => first
    | (exact hw.heap (by ad) (by ad))
  all_goals try on_head HMod.hMod => ad
  all_goals try on_head noCodeAt => (refine (hw.after ?_).noCodeAt (hw.heap ?_ ?_) (by decide) <;>
        first
        | (simp only [MachineState.code_setMem, hret3_18, hret1_17, hcode])
        | (simp only [MachineState.code_setMem, hcode])
        | ad)
  -- `allocate_first_fit`'s arguments and the static data
  all_goals obtain ⟨i1, i2, i3, i4, -, i6, -, -, -, -, -, -⟩ := imgFacts F.hae
  all_goals try (have hH := hA'.2.2.2.2.2.2; rw [i3, i4, i1, i6] at hH; exact hH)
  all_goals try (have := (holesOk_of_canon hA'.1.2.2.1).1; rw [e1', e2'] at this; exact this)
  all_goals try exact (holesOk_of_canon hA'.1.2.2.1).2
  all_goals try (rw [i1]; decide)
  all_goals try (rw [i1, i2]; decide)
  all_goals try exact ⟨1, rfl⟩
  all_goals try (have h5 := env.alloc_ok.2.2.2.2; rw [i1, i2] at h5; show 2684362760 < _ ∨ _ ≤ 2684362760; omega)
  all_goals have hlvl' : ∀ b ∈ lv, b ∈ lv' := fun b hb => hperm'.mem_iff.2 (List.mem_append_right _ hb)
  all_goals have hwf := hw.winFacts
  all_goals unfold WinFacts at hwf
  -- the nonempty monomial's path: its words in a block in use, its size
  all_goals try
      (have hnz : ¬M.getMem (fp + BitVec.ofNat 64 (40 * j) + 16#64) = 0#64 := by assumption_syn
       have hpos1 : 0 < f.terms[j].1.length := by
         rcases Nat.eq_zero_or_pos f.terms[j].1.length with h | h
         · exact absurd (show M.getMem (fp + BitVec.ofNat 64 (40 * j) + 16#64) = 0#64 by rw [hlenW, h]) hnz
         · exact h
       obtain ⟨hpt8, c, hc, hc1, hc2⟩ := hmono hpos1
       have hck := hA'.1.2.2.1.block c (hlvl' c hc)
       simp only [Hole.stop] at hck hc2
       have hsz : (M.getMem (fp + BitVec.ofNat 64 (40 * j) + 16#64) <<< 3).toNat = 8 * f.terms[j].1.length := by
         rw [hlenW, BitVec.toNat_shiftLeft, toNat_ofNat_lt' hl64, Nat.shiftLeft_eq]
         omega
       clear hnz)
  -- the allocation's size
  all_goals try (rw [hsz]; show _ + 8 ≤ _; omega)
  -- `memcpy`'s source: readable
  all_goals try (rw [hsz]; refine .inr ⟨hw.heap ?_ ?_, .inl ?_⟩ <;> (try rw [toNat_ofNat_lt' (by omega)]) <;> omega)
  -- `memcpy`'s destination: the new block, apart from the source
  all_goals try (
    have hok0 : ¬MachineState.getMem m1 (top + 18446744073709551496#64) = 0#64 := by assumption_syn
    obtain ⟨qn, g2, -, hqn, hA2, -, -, ⟨hqb', hqt', hq8'⟩, -⟩ :=
      site_ok (r' := r1) (lvk := lv') F.hae hA' hret1_14 hret1_16
      (le_refl _) (fun b hb => hb) hsl' htp rfl (by rw [i1]; rfl) rfl hsz hok0
    have hal8 := le_alignSize' (8 * f.terms[j].1.length)
    have hd : Disj ⟨qn, alignSize (8 * f.terms[j].1.length)⟩ c :=
      (List.pairwise_cons.1 (List.pairwise_append.1 hA2.1.2.2.1.disj).2.1).1 c (hlvl' c hc)
    simp only [Disj, Hole.stop] at hd
    first
    | (rw [hsz, hqn]; exact .inr (.inr ⟨by omega, by omega⟩))
    | (rw [hsz, hqn]; omega))
  -- `halt`: no `Room` for the monomial, hence none for the peak
  all_goals try (
    have hz0 : MachineState.getMem m1 (top + 18446744073709551496#64) = 0#64 := by assumption_syn
    have hnr := site_err (r' := r1) (sz := 8 * f.terms[j].1.length) hA' hret1_14 hret1_16 hhi' htp (by omega) rfl
      rfl hsz hz0
    intro hr
    apply hnr
    have h1 := mcost_succ hj
    have h2 := mcost_take_le (ts := f.terms) (j := j + 1)
    have h3 : spent (reserveP (memNat m0 (R0 .x10).toNat) fs.length src.length) src (k + 1) =
        spent (reserveP (memNat m0 (R0 .x10).toNat) fs.length src.length) src k + bufCost 40 f.terms.length +
          mcost f.terms := by rw [spent_succ hf, Nat.add_assoc]; rfl
    have h4 := spent_mono (res := reserveP (memNat m0 (R0 .x10).toNat) fs.length src.length) (src := src)
      (show k + 1 ≤ src.length from (List.getElem?_eq_some_iff.1 hf).1)
    have hb8 : bufCost 8 f.terms[j].1.length = alignSize (8 * f.terms[j].1.length) := by
      simp only [bufCost, show f.terms[j].1.length ≠ 0 by omega, ite_false]
    rw [specExtendP_eq] at hr
    unfold Room at hr ⊢
    omega)
  -- the continuations
  all_goals obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hpermO, -⟩ := id hOM
  all_goals
    have hlvL : ∀ b ∈ live, b ∉ own → b ∈ lv := fun b hb hbo =>
      hpermO.mem_iff.2 (List.mem_append_right _ ((F.nodup.mem_sdiff_iff).2 ⟨hb, hbo⟩))
  all_goals
    have hhdr : top.toNat ≤ (R0 .x10).toNat ∨
        ∃ b ∈ lv, b.addr ≤ (R0 .x10).toNat ∧ (R0 .x10).toNat + 24 ≤ b.stop := by
      rcases F.self_where.2 with ⟨h1, -⟩ | ⟨-, -, b, hb, hbo, h1, h2⟩
      · exact .inl h1
      · exact .inr ⟨b, hlvL b hb hbo, h1, h2⟩
  all_goals
    have hs : spent (reserveP (memNat m0 (R0 .x10).toNat) fs.length src.length) src k +
        bufCost 40 f.terms.length + mcost f.terms ≤
        spent (reserveP (memNat m0 (R0 .x10).toNat) fs.length src.length) src (k + 1) := by
      rw [spent_succ hf, Nat.add_assoc]; exact le_refl _
  all_goals
    have hTS0 : TS env top m0 R0 live own τ
        (spent (reserveP (memNat m0 (R0 .x10).toNat) fs.length src.length) src (k + 1)) lv Mk f q [qb] j
        (spent (reserveP (memNat m0 (R0 .x10).toNat) fs.length src.length) src k) M g' lv' T :=
      ⟨hfr, hS, hcode, hsq, hTl, harrT, hA', hperm', hhi', hnew⟩
  all_goals have hqB' : BufH q (40 * f.terms.length) [qb] := .inr ⟨by omega, qb, rfl, hqa, hqs⟩
  all_goals try rw [hlenW]
  -- `x21 = 0`: impossible, a term is left
  all_goals try (
    have hz : BitVec.ofNat 64 (40 * (f.terms.length - j)) = 0#64 := by assumption_syn
    have := congrArg BitVec.toNat hz
    rw [toNat_ofNat_lt' (by omega)] at this
    exfalso
    have : (0#64 : Word).toNat = 0 := rfl
    omega)
  -- an empty monomial: the dangling pointer 8
  all_goals try
      (have hz : M.getMem (fp + BitVec.ofNat 64 (40 * j) + 16#64) = 0#64 := by assumption_syn
       have h0 : f.terms[j].1.length = 0 := by
         rw [hlenW] at hz; have := congrArg BitVec.toNat hz; rwa [toNat_ofNat_lt' hl64] at this
       have hT1 := term_next (Mc := M) (nb := []) (pm := 8#64) hTS0 hsl' hj hqB' hlvL hhdr hs (FrameW.refl _ _) rfl
         hS hcode hA' (List.Perm.refl lv') (fun b hb => by simp at hb) (Nat.le_add_right _ _)
         (by rw [h0]; exact BufH.nil _) (by rw [h0]; decide) (fun i hi => absurd hi (by omega)) hl64 hcoef
       first
       | (have hx : BitVec.ofNat 64 (f.terms.length - j) + 18446744073709551615#64 = 0#64 := by assumption_syn
          refine sf_exit hsf hOM hf hT1 hj hx hqB' hqn ?_ ?_ ?_ ?_ ?_ ?_ <;> rfr)
       | (have hx : ¬BitVec.ofNat 64 (f.terms.length - j) + 18446744073709551615#64 = 0#64 := by assumption_syn
          refine cl_exit hcl hOM hf hfp hT1 hj hx hqB' hqn ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfr))
  -- a monomial cloned: `mono_clone`, then one term further
  all_goals
    have hok0 : ¬MachineState.getMem m1 (top + 18446744073709551496#64) = 0#64 := by assumption_syn
    obtain ⟨qn, g2, -, hqn2, hA3, hfr3, hhi3, -, hqt3, -, hfrM, hslot, hwd⟩ :=
      mono_clone (n := f.terms[j].1.length) (r' := r1) F.hae hA' hret1_14 hret1_16 (le_refl _) hsl' htp rfl
        (by rw [i1]; rfl) rfl hsz hok0 hpt8 ⟨c, hlvl' c hc, hc1, hc2⟩
        (fun a ha => hret3_14 a (by rw [hsz]; exact ha)) (fun k hk => hret3_16 k (by rw [hsz]; exact hk))
    have hfrK : FrameW (Wf env top lv) Mk m3 := hfr.trans (hfrM.mono fun y hy => wf_mono hlvl' hy) fun _ h => h
    have hcoef3 := (src_term F hOM hf hfp hj hfrK).2.2.2.2.2.1
    have hb8 : bufCost 8 f.terms[j].1.length = alignSize (8 * f.terms[j].1.length) := by
      simp only [bufCost, show f.terms[j].1.length ≠ 0 by omega, ite_false]
    have hal8 := le_alignSize' (8 * f.terms[j].1.length)
    have hT1 := term_next (Mc := m3) (nb := [⟨qn, alignSize (8 * f.terms[j].1.length)⟩])
      (pm := MachineState.getMem m1 (top + 18446744073709551488#64)) hTS0 hsl' hj hqB' hlvL hhdr hs hfrM hslot
      hret3_15 (by simp only [MachineState.code_setMem, hret3_18, hret1_17, hcode]) hA3 (List.Perm.refl _)
      (fun b hb => by rw [List.mem_singleton] at hb; subst hb; exact hfr3) (by rw [hb8]; exact hhi3)
      (.inr ⟨by omega, _, rfl, hqn2.symm, rfl⟩) (by omega)
      (fun i hi => ⟨(hwords i hi).1, (hwd i hi).trans (hwords i hi).2⟩) hl64 hcoef3
    first
    | (have hx : BitVec.ofNat 64 (f.terms.length - j) + 18446744073709551615#64 = 0#64 := by assumption_syn
       refine sf_exit hsf hOM hf hT1 hj hx hqB' hqn ?_ ?_ ?_ ?_ ?_ ?_ <;> rfr)
    | (have hx : ¬BitVec.ofNat 64 (f.terms.length - j) + 18446744073709551615#64 = 0#64 := by assumption_syn
       refine cl_exit hcl hOM hf hfp hT1 hj hx hqB' hqn ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfr)

end Rv64mc.ProofF.Layout.SpecExtend
