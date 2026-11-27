/-
  Rv64mc.Proof.Layout.SumMapT

  `<Form>::sum` over `iter().map(|&(a, b, k)| prod(T0[a], T1[b], k))` (function 207) is total: from `Form::zero()` at
  `sp` it adds, for each 24-byte triple of the slice `[begin, end)`, the `Form` `prod(T0[a], T1[b], k)` built at
  `sp + 0x30` (`ProdAlT`; `T0`, `T1` two-word tables in the static data, each index checked, `panic_bounds_check`
  beyond) to the running sum (`<Form as Add>::add`, `FormAddT`, the sum's header copied to `sp + 0x18` as `self`), and
  moves the sum to `sret`: a `Form` (`FormReprT.FormT`) whose whole terms' block, unless of capacity `0`, was
  allocated by the call (`MemoryIfT.Fresh40`), `SumArr3T.PostT`. A safety-only contract (class D).

  The precondition: `sret` (`a0`) a caller's frame object, 8-byte aligned; the slice (`a1`, `a2`) whole triples, in a
  window and 8-byte aligned (each caller passes a table of the static data). The loop runs `(end - begin) / 24` times
  (`mulhu` by the reciprocal of `24`, `count`), its measure the passes left (`loop`, `Total.loop`); each pass is one
  executor run with `prod`'s and `add`'s contracts, `add`'s pre and post sealed (`MemoryIfT.APre`, `APost`), its
  precondition from `MemoryIfT.add_pre` (the sum's block before `NEXT` at `prod`'s entry, `prod`'s after) and its
  result's freshness from `MemoryIfT.add_res`. The exit is its own part (`fin`, from instruction 60).

  ## Main definitions

  * `PreT`, `SpecT`, `Slots`, `Inv`, `LInv`

  ## Main results

  * `count`, `fin`, `loop`, `total`
-/

import Rv64mc.Proof.Layout.SumArr3T
import Rv64mc.Proof.Layout.ProdAlT
import Rv64mc.Proof.Hash.KeccakHashT
import Rv64mc.Gen.Tmpl.Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64

namespace Rv64mc.Proof.Layout.SumMapT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.MemoryIfT (APre APost Fresh40)
open Rv64mc.Proof.Layout.SumArr3T (PostT OutT)
open Rv64mc.Gen.Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64 (Link tmpl d_c16_493630ab_words
  d_c16_1f281a4e_words)

variable {env : Env}

/-- The total precondition: `sret` (`a0`) a caller's frame object, 8-byte aligned; the slice `[a1, a2)` whole
    24-byte triples, in a window and 8-byte aligned. -/
def PreT (_env : Env) (regs : Reg → Word) (_m : MachineState) : Prop :=
  StackObj (regs .x2) (regs .x10) 24 ∧ (regs .x10).toNat % 8 = 0 ∧ (regs .x11).toNat ≤ (regs .x12).toNat ∧
    ((regs .x12).toNat - (regs .x11).toNat) % 24 = 0 ∧ (regs .x11).toNat % 8 = 0 ∧
    inWindow (regs .x11) ((regs .x12).toNat - (regs .x11).toNat) = true

/-- **The total contract of the sum over the mapped triples**, or the guest's abort. -/
def SpecT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreT env) (PostT env) OutT AbortStop

/-- The precondition, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def PreS (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := PreT env regs m

theorem preS_eq : PreS env = PreT env := by unfold PreS; rfl

/-- The nine saved words, from `top - 8` down to `top - 72`. -/
def Slots (M : MachineState) (top ret : Word) (regs : Reg → Word) : Prop :=
  M.getMem (top + 18446744073709551608#64) = ret ∧ M.getMem (top + 18446744073709551600#64) = regs .x8 ∧
    M.getMem (top + 18446744073709551592#64) = regs .x9 ∧ M.getMem (top + 18446744073709551584#64) = regs .x18 ∧
    M.getMem (top + 18446744073709551576#64) = regs .x19 ∧ M.getMem (top + 18446744073709551568#64) = regs .x20 ∧
    M.getMem (top + 18446744073709551560#64) = regs .x21 ∧ M.getMem (top + 18446744073709551552#64) = regs .x22 ∧
    M.getMem (top + 18446744073709551544#64) = regs .x23

/-- **The memory between the calls**: the frame, the saved words, the static data and the code, the running sum at
    `top - 144` a `Form` whose whole block is fresh since the entry (or empty). -/
def Inv (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (M : MachineState) : Prop :=
  env.Frame top Tactic.F m M ∧ Slots M top ret regs ∧ env.Static M ∧ M.code = m.code ∧
    FormT env M (top + 18446744073709551472#64) ∧
    Fresh40 M (top + 18446744073709551472#64) (env.next m).toNat (env.next M).toNat

/-- The registers kept throughout: the stack pointer, `sret` in `s0`, the entry's `s8` to `s11`. -/
def Kept (top : Word) (regs R : Reg → Word) : Prop :=
  R .x2 = top + 18446744073709551472#64 ∧ R .x8 = regs .x10 ∧ R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧
    R .x26 = regs .x26 ∧ R .x27 = regs .x27

/-- The sum's three words stored at `sret`, sealed so that no unification unfolds the stores. -/
@[irreducible] def fst (M : MachineState) (top a : Word) : MachineState :=
  ((M.setMem a (M.getMem (top + 18446744073709551472#64))).setMem (a + 8#64)
    (M.getMem (top + 18446744073709551480#64))).setMem (a + 16#64) (M.getMem (top + 18446744073709551488#64))

theorem fst_eq {M : MachineState} {top a : Word} : fst M top a =
    ((M.setMem a (M.getMem (top + 18446744073709551472#64))).setMem (a + 8#64)
      (M.getMem (top + 18446744073709551480#64))).setMem (a + 16#64) (M.getMem (top + 18446744073709551488#64)) := by
  unfold fst; rfl

/-- **The return**: the sum moved to `sret`; the postcondition, the frame, the static data and the saved words. -/
theorem fin_ok {m M : MachineState} {top ret : Word} {regs : Reg → Word}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 144 ≤ top.toNat) (hpre : PreT env regs m)
    (h2 : regs .x2 = top) (hI : Inv env m top ret regs M) :
    (∀ r', PostT env regs m r' (fst M top (regs .x10))) ∧ env.Static (fst M top (regs .x10)) ∧
    env.Frame top (OutT regs m) m (fst M top (regs .x10)) ∧ Slots (fst M top (regs .x10)) top ret regs := by
  rw [fst_eq]
  obtain ⟨⟨ha1, ha2⟩, hal, -⟩ := hpre
  obtain ⟨hF, hS, hst, -, G, B⟩ := hI
  rw [h2] at ha1
  have hlay := env.layout
  have htl := hW.top_le
  have t144 := top_sub (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
  have a8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have a16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have hx := hF.2.1
  have gM : ∀ x : Word, (x.toNat < (regs .x10).toNat ∨ (regs .x10).toNat + 24 ≤ x.toNat) →
      (((M.setMem (regs .x10) (M.getMem (top + 18446744073709551472#64))).setMem
      (regs .x10 + 8#64) (M.getMem (top + 18446744073709551480#64))).setMem (regs .x10 + 16#64)
      (M.getMem (top + 18446744073709551488#64))).getMem x = M.getMem x := fun x hx' => by
    rw [get_ne (by omega), get_ne (by omega), get_ne (by omega)]
  have nM := gM env.nextAddr (.inl (by omega))
  have hfoot := G.foot
  obtain ⟨G', ep, -⟩ := StateDerivedT.FormT.move (d := regs .x10) G (by unfold Env.next; rw [nM])
    (.inr ⟨by omega, by omega⟩) hal
    (by rw [get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq])
    (by rw [StateDerivedT.add_add (d := 18446744073709551480#64) rfl, get_ne (by omega),
      MachineState.getMem_setMem_eq])
    (by rw [StateDerivedT.add_add (d := 18446744073709551488#64) rfl, MachineState.getMem_setMem_eq])
    fun x l1 l2 => gM x (.inl (by rcases hfoot with h | ⟨-, h, -⟩ <;> omega))
  have ec : vecCap (((M.setMem (regs .x10) (M.getMem (top + 18446744073709551472#64))).setMem
      (regs .x10 + 8#64) (M.getMem (top + 18446744073709551480#64))).setMem (regs .x10 + 16#64)
      (M.getMem (top + 18446744073709551488#64))) (regs .x10) = vecCap M (top + 18446744073709551472#64) := by
    rw [vecCap_eq, vecCap_eq, get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq]
  have n1 := hF.1
  have hs0 : env.stackLimit.toNat ≤ (regs .x10).toNat := by omega
  have es : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → 0 < k → k ≤ 72 → (top + c).toNat = top.toNat - k :=
    fun c k hc h0 hk => top_sub hc (by omega)
  have sl : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → 0 < k → k ≤ 72 →
      (((M.setMem (regs .x10) (M.getMem (top + 18446744073709551472#64))).setMem
      (regs .x10 + 8#64) (M.getMem (top + 18446744073709551480#64))).setMem (regs .x10 + 16#64)
      (M.getMem (top + 18446744073709551488#64))).getMem (top + c) = M.getMem (top + c) := fun c k hc h0 hk => by
    have := es c k hc h0 hk
    exact gM _ (.inl (by omega))
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := hS
  refine ⟨fun _ => ⟨G', ?_⟩, Env.static_setMem_stack (Env.static_setMem_stack (Env.static_setMem_stack hst hs0)
    (by omega)) (by omega), ⟨by unfold Env.next at n1 ⊢; rw [nM]; exact n1,
    by unfold Env.next at hx ⊢; rw [nM]; exact hx,
    fun x hx' => ?_⟩, ?_⟩
  · unfold Fresh40 at B ⊢
    rw [ep, ec]
    unfold Env.next at B ⊢
    rw [nM]
    exact B
  · by_cases hin : (regs .x10).toNat ≤ x.toNat ∧ x.toNat < (regs .x10).toNat + 24
    · exact absurd (.inr (.inr (.inr hin))) hx'
    · rw [gM x (by omega)]
      exact hF.2.2 x fun hw => hx' (by
        rcases hw with hw | hw | hw | hw
        · exact .inl hw
        · exact .inr (.inl (by unfold Env.next at hw ⊢; rw [nM]; exact hw))
        · exact .inr (.inr (.inl hw))
        · exact hw.elim)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sl _ 8 rfl (by omega) (by omega), s1]
    · rw [sl _ 16 rfl (by omega) (by omega), s2]
    · rw [sl _ 24 rfl (by omega) (by omega), s3]
    · rw [sl _ 32 rfl (by omega) (by omega), s4]
    · rw [sl _ 40 rfl (by omega) (by omega), s5]
    · rw [sl _ 48 rfl (by omega) (by omega), s6]
    · rw [sl _ 56 rfl (by omega) (by omega), s7]
    · rw [sl _ 64 rfl (by omega) (by omega), s8]
    · rw [sl _ 72 rfl (by omega) (by omega), s9]

set_option rv_sym.heap true in
/-- **From the loop's exit** (instruction 60): the sum moved to `sret`, the saved registers restored, the return. -/
theorem fin {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (_hL : L.WF p)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 144 ≤ top.toNat)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ R M, Kept top regs R → Inv env m top ret regs M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 120, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR hI
  have hWM : Windows env top M := hW.after hI.2.2.2.1 hI.1.1
  have es : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → 0 < k → k ≤ 144 → (top + c).toNat = top.toNat - k :=
    fun c k hc h0 hk => top_sub hc (by omega)
  have := es 18446744073709551472#64 144 rfl (by omega) (by omega)
  have := es 18446744073709551480#64 136 rfl (by omega) (by omega)
  have := es 18446744073709551488#64 128 rfl (by omega) (by omega)
  have := es 18446744073709551608#64 8 rfl (by omega) (by omega)
  have := es 18446744073709551600#64 16 rfl (by omega) (by omega)
  have := es 18446744073709551592#64 24 rfl (by omega) (by omega)
  have := es 18446744073709551584#64 32 rfl (by omega) (by omega)
  have := es 18446744073709551576#64 40 rfl (by omega) (by omega)
  have := es 18446744073709551568#64 48 rfl (by omega) (by omega)
  have := es 18446744073709551560#64 56 rfl (by omega) (by omega)
  have := es 18446744073709551552#64 64 rfl (by omega) (by omega)
  have := es 18446744073709551544#64 72 rfl (by omega) (by omega)
  have hs := hpre.1
  have hal := hpre.2.1
  rw [h2] at hs
  unfold StackObj at hs
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨hPost, hSt, F, s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := fin_ok hW hlim hpre h2 hI
  have hc : (fst M top (regs .x10)).code = m.code := by
    rw [fst_eq]; simp only [MachineState.code_setMem]; exact hI.2.2.2.1
  rw [fst_eq] at hPost hSt F s1 s2 s3 s4 s5 s6 s7 s8 s9 hc
  replace hI : True → Inv env m top ret regs M := fun _ => hI
  rv_introT hR
  rv_symT hp with [_hL]
  all_goals obtain ⟨-, ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩, -⟩ := hI trivial
  · rw [Tactic.rf_get_x1]; exact t1
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, F, hSt, hPost _⟩
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]; exact t2
    · rw [Tactic.rf_get_x9]; exact t3
    · rw [Tactic.rf_get_x18]; exact t4
    · rw [Tactic.rf_get_x19]; exact t5
    · rw [Tactic.rf_get_x20]; exact t6
    · rw [Tactic.rf_get_x21]; exact t7
    · rw [Tactic.rf_get_x22]; exact t8
    · rw [Tactic.rf_get_x23]; exact t9
    · rw [Tactic.rf_get_x24]
    · rw [Tactic.rf_get_x25]
    · rw [Tactic.rf_get_x26]
    · rw [Tactic.rf_get_x27]
  · exact hc

/-! ## The count, the tables, the first pass's state -/

/-- **The passes**: `mulhu` by the reciprocal of `24`, shifted by `4`, is the slice's triples. -/
theorem count {b e : Word} (h1 : b.toNat ≤ e.toNat) (h2 : (e.toNat - b.toNat) % 24 = 0) :
    (BinOp.mulhu.eval (e - b) 12297829382473034411#64 >>> 4).toNat = (e.toNat - b.toNat) / 24 := by
  have hs : (e - b).toNat = e.toNat - b.toNat := by rw [BitVec.toNat_sub]; omega
  have he := e.isLt
  rw [BitVec.toNat_ushiftRight, Proof.Hash.KeccakHashT.mulhu_eval', BitVec.toNat_ofNat, hs,
    Nat.shiftRight_eq_div_pow]
  obtain ⟨n, hn⟩ : ∃ n, e.toNat - b.toNat = 24 * n := ⟨(e.toNat - b.toNat) / 24, by omega⟩
  rw [hn]
  have : (12297829382473034411#64 : Word).toNat = 12297829382473034411 := rfl
  rw [this]
  have hq : 24 * n * 12297829382473034411 / 2 ^ 64 = 16 * n :=
    Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [hq, Nat.mod_eq_of_lt (by omega), show (2 : Nat) ^ 4 = 16 from rfl]
  omega

/-- **A two-word table's word at an index below `2`**: in a window and 8-byte aligned. -/
theorem tab_ok {top : Word} {m : MachineState} {D : DataRef} {ws : List Word} (hl : ws.length = 2)
    (hdata : DataRef.InData env [(D, ws)]) (hW : Windows env top m) {e : Word} (he : e.toNat < 2) :
    inWindow (D.hi + D.lo + e <<< 3) 8 = true ∧ (D.hi + D.lo + e <<< 3).toNat % 8 = 0 := by
  have e' : e <<< 3 = BitVec.ofNat 64 (8 * e.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega
  rw [e']
  exact hW.data_ok _ (hdata _ (List.mem_singleton_self _) e.toNat (by rw [hl]; omega))

/-- The prologue's nine stores and `Form::zero()` at `top - 144`. -/
def entry (m : MachineState) (top ret : Word) (regs : Reg → Word) : MachineState :=
  (((((((((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64)
    (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64)
    (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19)).setMem (top + 18446744073709551568#64)
    (regs .x20)).setMem (top + 18446744073709551560#64) (regs .x21)).setMem (top + 18446744073709551552#64)
    (regs .x22)).setMem (top + 18446744073709551544#64) (regs .x23)).setMem (top + 18446744073709551472#64)
    0#64).setMem (top + 18446744073709551480#64) 8#64).setMem (top + 18446744073709551488#64) 0#64

/-- **The state after the prologue**: `Inv`, the sum `Form::zero()`. -/
theorem entry_ok {m : MachineState} {top ret : Word} {regs : Reg → Word} (hW : Windows env top m)
    (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 144 ≤ top.toNat)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) (hS : env.Static m) :
    Inv env m top ret regs (entry m top ret regs) := by
  have hlay := env.layout
  have htl := hW.top_le
  have es : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → 0 < k → k ≤ 144 → (top + c).toNat = top.toNat - k :=
    fun c k hc h0 hk => top_sub hc (by omega)
  have := es 18446744073709551472#64 144 rfl (by omega) (by omega)
  have := es 18446744073709551480#64 136 rfl (by omega) (by omega)
  have := es 18446744073709551488#64 128 rfl (by omega) (by omega)
  have := es 18446744073709551608#64 8 rfl (by omega) (by omega)
  have := es 18446744073709551600#64 16 rfl (by omega) (by omega)
  have := es 18446744073709551592#64 24 rfl (by omega) (by omega)
  have := es 18446744073709551584#64 32 rfl (by omega) (by omega)
  have := es 18446744073709551576#64 40 rfl (by omega) (by omega)
  have := es 18446744073709551568#64 48 rfl (by omega) (by omega)
  have := es 18446744073709551560#64 56 rfl (by omega) (by omega)
  have := es 18446744073709551552#64 64 rfl (by omega) (by omega)
  have := es 18446744073709551544#64 72 rfl (by omega) (by omega)
  have e8 : (top + 18446744073709551472#64 + 8#64) = top + 18446744073709551480#64 :=
    StateDerivedT.add_add rfl
  have e16 : (top + 18446744073709551472#64 + 16#64) = top + 18446744073709551488#64 :=
    StateDerivedT.add_add rfl
  have hc : vecCap (entry m top ret regs) (top + 18446744073709551472#64) = 0#64 := by
    rw [vecCap_eq]; unfold entry; rw [get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq]
  have hl : vecLen (entry m top ret regs) (top + 18446744073709551472#64) = 0#64 := by
    rw [vecLen_eq, e16]; unfold entry; rw [MachineState.getMem_setMem_eq]
  have hw : InWin env (top + 18446744073709551472#64) 24 := .inr ⟨by omega, by omega⟩
  refine ⟨?_, ?_, ?_, ?_, ⟨⟨hw, Runtime.VecReprT.RawVecT.of_empty
    (Runtime.MemsetT.InWin.sub hw (Nat.le_refl _) (by omega)) (by omega) (by rw [Runtime.GrowOne.rvCapAt_eq,
      ← vecCap_eq, hc]), by rw [hc, hl]⟩, fun t ht => by rw [hl] at ht; simp at ht⟩, .inl (by rw [hc]; rfl)⟩
  · unfold entry
    repeat refine Tactic.frame_store ?_ (by omega) (by omega)
    exact Tactic.frame_refl hnx
  · unfold entry Slots
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals repeat (first | rw [MachineState.getMem_setMem_eq] | rw [get_ne (by omega)])
  · unfold entry
    repeat (first | exact hS | refine Env.static_setMem_stack ?_ (by omega))
  · unfold entry; simp only [MachineState.code_setMem]

/-! ## One pass: `prod`, the sum's header copied, `add` -/

/-- The sum's header, as `S` holds it at `top - 144`, copied into `M` at `top - 120`: `self` of `add`. -/
def cpS (M S : MachineState) (top : Word) : MachineState :=
  ((M.setMem (top + 18446744073709551496#64) (S.getMem (top + 18446744073709551472#64))).setMem
    (top + 18446744073709551504#64) (S.getMem (top + 18446744073709551480#64))).setMem
    (top + 18446744073709551512#64) (S.getMem (top + 18446744073709551488#64))

theorem cpS_get {M S : MachineState} {top x : Word} (h : 144 ≤ top.toNat)
    (hx : x.toNat < top.toNat - 120 ∨ top.toNat - 96 ≤ x.toNat) : (cpS M S top).getMem x = M.getMem x := by
  have t120 := top_sub (top := top) (c := 18446744073709551496#64) (k := 120) rfl (by omega)
  have t112 := top_sub (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t104 := top_sub (top := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
  unfold cpS
  rw [get_ne (by omega), get_ne (by omega), get_ne (by omega)]

/-- **The state at `add`'s call**: `prod`'s result at `top - 96` and the sum moved to `top - 120`, both `Form`s, the
    sum's block before `NEXT` at `prod`'s entry and `prod`'s after; `add`'s precondition. -/
theorem pre_add {m M M1 : MachineState} {top ret : Word} {regs R1 : Reg → Word}
    {f : LeanVM.Protocol.Verifier.Form} (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hlim : env.stackLimit.toNat + 144 ≤ top.toNat) (hI : Inv env m top ret regs M)
    (d1 : env.Frame (top + 18446744073709551472#64) (Spec.Layout.Term.Out R1 M) M M1)
    (e1 : FormIn (env.next M) (env.next M1) M1 (top + 18446744073709551520#64) f)
    (a1 : TermAlT.FormAl M1 (top + 18446744073709551520#64)) (r1 : R1 .x10 = top + 18446744073709551520#64) :
    ∀ R : Reg → Word, R .x2 = top + 18446744073709551472#64 → R .x10 = top + 18446744073709551472#64 →
      R .x11 = top + 18446744073709551496#64 → R .x12 = M1.getMem (top + 18446744073709551528#64) →
      R .x13 = M1.getMem (top + 18446744073709551536#64) → FormAddT.PreT env R (cpS M1 M top) := by
  intro R s2 s10 s11 s12 s13
  obtain ⟨hF, -, -, -, G, B⟩ := hI
  have hlay := env.layout
  have htl := hW.top_le
  have hE := hW.heapEnd_le
  have hge := hW.next_ge
  have t96 := top_sub (top := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  have t120 := top_sub (top := top) (c := 18446744073709551496#64) (k := 120) rfl (by omega)
  have t144 := top_sub (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
  have t136 := top_sub (top := top) (c := 18446744073709551480#64) (k := 136) rfl (by omega)
  have t128 := top_sub (top := top) (c := 18446744073709551488#64) (k := 128) rfl (by omega)
  have t112 := top_sub (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t104 := top_sub (top := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
  have o1 : ∀ x : Word, Spec.Layout.Term.Out R1 M x → top.toNat - 96 ≤ x.toNat ∧ x.toNat < top.toNat - 72 :=
    fun x hx => by
      unfold Spec.Layout.Term.Out InRange at hx; rw [r1] at hx; simp only [Layouts.Form.byteSize] at hx; omega
  have nM := hF.1
  have n1 := d1.1
  have x1 := d1.2.1
  have P1 : FormT env M1 (top + 18446744073709551520#64) :=
    TermAlT.formT_of e1 a1 (by omega) (Nat.le_refl _) x1 hE (.inr ⟨by omega, by omega⟩) (by omega)
  have nC : env.next (cpS M1 M top) = env.next M1 := cpS_get (by omega) (.inl (by omega))
  have hpf := P1.foot
  have hgf := G.foot
  have kG : ∀ x : Word, (vecPtr M (top + 18446744073709551472#64)).toNat ≤ x.toNat →
      x.toNat < (vecPtr M (top + 18446744073709551472#64)).toNat +
        40 * (vecLen M (top + 18446744073709551472#64)).toNat →
      (cpS M1 M top).getMem x = M.getMem x := fun x l1 l2 => by
    have hx : x.toNat < (env.next M).toNat := by rcases hgf with h | ⟨-, h, -⟩ <;> omega
    rw [cpS_get (by omega) (.inl (by omega))]
    exact fkeep d1 (.inl (by omega)) (.inl hx) (fun e => by rw [e] at hx; omega) fun h => by have := o1 x h; omega
  obtain ⟨G2, p2, -⟩ := StateDerivedT.FormT.move (d := top + 18446744073709551496#64) G (by rw [nC]; omega)
    (.inr ⟨by omega, by omega⟩) (by omega)
    (by unfold cpS; rw [get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq])
    (by rw [StateDerivedT.add_add (d := 18446744073709551504#64) rfl,
        StateDerivedT.add_add (d := 18446744073709551480#64) rfl]; unfold cpS
        rw [get_ne (by omega), MachineState.getMem_setMem_eq])
    (by rw [StateDerivedT.add_add (d := 18446744073709551512#64) rfl,
        StateDerivedT.add_add (d := 18446744073709551488#64) rfl]; unfold cpS
        rw [MachineState.getMem_setMem_eq])
    kG
  have cC : vecCap (cpS M1 M top) (top + 18446744073709551496#64) = vecCap M (top + 18446744073709551472#64) := by
    rw [vecCap_eq, vecCap_eq]; unfold cpS; rw [get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq]
  have P2 : FormT env (cpS M1 M top) (top + 18446744073709551520#64) := FormReprT.FormT.keep P1 (by rw [nC])
    (fun x l1 l2 => cpS_get (by omega) (.inr (by omega)))
    fun x l1 l2 => cpS_get (by omega) (.inl (by rcases hpf with h | ⟨-, h, -⟩ <;> omega))
  have k8 : (cpS M1 M top).getMem (top + 18446744073709551520#64 + 8#64) = M1.getMem (top + 18446744073709551528#64) :=
    by rw [StateDerivedT.add_add (d := 18446744073709551528#64) rfl]; exact cpS_get (by omega) (.inr (by
      have := top_sub (top := top) (c := 18446744073709551528#64) (k := 88) rfl (by omega); omega))
  have k16 : (cpS M1 M top).getMem (top + 18446744073709551520#64 + 16#64) =
      M1.getMem (top + 18446744073709551536#64) :=
    by rw [StateDerivedT.add_add (d := 18446744073709551536#64) rfl]; exact cpS_get (by omega) (.inr (by
      have := top_sub (top := top) (c := 18446744073709551536#64) (k := 80) rfl (by omega); omega))
  have pP : vecPtr (cpS M1 M top) (top + 18446744073709551520#64) = vecPtr M1 (top + 18446744073709551520#64) := by
    rw [vecPtr_eq, vecPtr_eq, k8, StateDerivedT.add_add (d := 18446744073709551528#64) rfl]
  have lP : vecLen (cpS M1 M top) (top + 18446744073709551520#64) = vecLen M1 (top + 18446744073709551520#64) := by
    rw [vecLen_eq, vecLen_eq, k16, StateDerivedT.add_add (d := 18446744073709551536#64) rfl]
  refine MemoryIfT.add_pre (N := (env.next M).toNat) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega⟩
    (.inl (by omega)) G2 P2 ?_ ?_ s2 s10 s11 (by rw [s12, k8]) (by rw [s13, k16])
  · rw [p2, cC]
    unfold Fresh40 at B
    rcases B with h | ⟨-, h⟩
    · exact .inl h
    · exact .inr h
  · rw [pP, lP]
    exact (StateDerivedT.FormIn.terms e1).imp id (·.1)

/-- **After `add`**: the sum at `top - 144` again, a `Form` whose block is fresh since the entry; `Inv`. -/
theorem post_add {m M M1 M2 : MachineState} {top ret : Word} {regs R1 R2 r2 : Reg → Word} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 144 ≤ top.toNat) (hI : Inv env m top ret regs M)
    (d1 : env.Frame (top + 18446744073709551472#64) (Spec.Layout.Term.Out R1 M) M M1)
    (r1 : R1 .x10 = top + 18446744073709551520#64)
    (d2 : env.Frame (top + 18446744073709551472#64) (FormAddT.OutT R2 (cpS M1 M top)) (cpS M1 M top) M2)
    (p2 : APost env R2 (cpS M1 M top) r2 M2) (q2 : R2 .x2 = top + 18446744073709551472#64)
    (q10 : R2 .x10 = top + 18446744073709551472#64) (q11 : R2 .x11 = top + 18446744073709551496#64)
    (hS2 : env.Static M2) (hc2 : M2.code = m.code) : Inv env m top ret regs M2 := by
  obtain ⟨hF, hsl, -, -, G, B⟩ := hI
  have hlay := env.layout
  have htl := hW.top_le
  have hge := hW.next_ge
  have t96 := top_sub (top := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  have t120 := top_sub (top := top) (c := 18446744073709551496#64) (k := 120) rfl (by omega)
  have t144 := top_sub (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
  have t112 := top_sub (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t104 := top_sub (top := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
  have o1 : ∀ x : Word, Spec.Layout.Term.Out R1 M x → top.toNat - 96 ≤ x.toNat ∧ x.toNat < top.toNat - 72 :=
    fun x hx => by
      unfold Spec.Layout.Term.Out InRange at hx; rw [r1] at hx; simp only [Layouts.Form.byteSize] at hx; omega
  have nM := hF.1
  have n1 := d1.1
  have n2 := d2.1
  have x2 := d2.2.1
  have x1 := d1.2.1
  have nC : env.next (cpS M1 M top) = env.next M1 := cpS_get (by omega) (.inl (by have := hW.nextAddr_ge; omega))
  have cC : vecCap (cpS M1 M top) (top + 18446744073709551496#64) = vecCap M (top + 18446744073709551472#64) := by
    rw [vecCap_eq, vecCap_eq]; unfold cpS
    rw [get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq]
  have pC : vecPtr (cpS M1 M top) (top + 18446744073709551496#64) = vecPtr M (top + 18446744073709551472#64) := by
    rw [vecPtr_eq, vecPtr_eq, StateDerivedT.add_add (d := 18446744073709551504#64) rfl,
      StateDerivedT.add_add (d := 18446744073709551480#64) rfl]; unfold cpS
    rw [get_ne (by omega), MachineState.getMem_setMem_eq]
  have hb : Fresh40 (cpS M1 M top) (top + 18446744073709551496#64) (env.next m).toNat
      (env.next (cpS M1 M top)).toNat := by
    unfold Fresh40 at B ⊢
    rw [cC, pC, nC]
    rcases B with h | ⟨h1, h2⟩
    · exact .inl h
    · exact .inr ⟨h1, by omega⟩
  have o2 : ∀ x : Word, FormAddT.OutT R2 (cpS M1 M top) x →
      (top.toNat - 144 ≤ x.toNat ∧ x.toNat < top.toNat - 96) ∨
      ((env.next m).toNat ≤ x.toNat ∧ x.toNat < (env.next M2).toNat) := fun x hx => by
    unfold FormAddT.OutT InRange at hx
    rw [q10, q11] at hx
    rcases hx with hx | hx | hx
    · exact .inl (by omega)
    · exact .inl (by omega)
    · unfold Fresh40 at hb
      rcases hb with h0 | ⟨h1, h2⟩
      · rw [h0] at hx; omega
      · exact .inr (by omega)
  have F1 : env.Frame top Tactic.F m M1 := hF.trans d1 (by omega) fun x hx => .inl (by have := o1 x hx; omega)
  have FC : env.Frame top Tactic.F m (cpS M1 M top) := by
    unfold cpS
    exact Tactic.frame_store (Tactic.frame_store (Tactic.frame_store F1 (by omega) (by omega)) (by omega) (by omega))
      (by omega) (by omega)
  have F2 : env.Frame top Tactic.F m M2 := FC.trans d2 (by omega) fun x hx => by
    rcases o2 x hx with h | h
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr (.inl ⟨h.1, h.2⟩)
  obtain ⟨G2, B2⟩ := MemoryIfT.add_res (lo := (env.next m).toNat) p2 (by rw [q2]; exact d2) (by rw [q11]; exact hb)
    (by rw [nC]; omega) q10
  have kS : ∀ x : Word, top.toNat - 72 ≤ x.toNat → x.toNat < top.toNat → M2.getMem x = M.getMem x := fun x l1 l2 => by
    have hna : x ≠ env.nextAddr := fun e => by rw [e] at l1; omega
    rw [fkeep d2 (.inr (by omega)) (.inr (by omega)) hna (fun h => by rcases o2 x h with h | h <;> omega),
      cpS_get (by omega) (.inr (by omega)),
      fkeep d1 (.inr (by omega)) (.inr (by omega)) hna (fun h => by have := o1 x h; omega)]
  have es : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → 0 < k → k ≤ 72 → M2.getMem (top + c) = M.getMem (top + c) :=
    fun c k hc h0 hk => by have := top_sub (top := top) hc (by omega); exact kS _ (by omega) (by omega)
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := hsl
  exact ⟨F2, ⟨by rw [es _ 8 rfl (by omega) (by omega), s1], by rw [es _ 16 rfl (by omega) (by omega), s2],
    by rw [es _ 24 rfl (by omega) (by omega), s3], by rw [es _ 32 rfl (by omega) (by omega), s4],
    by rw [es _ 40 rfl (by omega) (by omega), s5], by rw [es _ 48 rfl (by omega) (by omega), s6],
    by rw [es _ 56 rfl (by omega) (by omega), s7], by rw [es _ 64 rfl (by omega) (by omega), s8],
    by rw [es _ 72 rfl (by omega) (by omega), s9]⟩, hS2, hc2, G2, B2⟩

/-! ## The loop -/

/-- The registers at the loop's head (instruction 31): the stack pointer, `sret` in `s0`, `prod`'s slot in `s1`, the
    cursor `P` in `s2`, the bounds `1` and `2`, the passes left `N`, the two tables, the entry's `s8` to `s11`. -/
def Regs (top : Word) (regs R : Reg → Word) (T0 T1 P N : Word) : Prop :=
  R .x2 = top + 18446744073709551472#64 ∧ R .x8 = regs .x10 ∧ R .x9 = top + 18446744073709551520#64 ∧
    R .x18 = P ∧ R .x19 = 1#64 ∧ R .x20 = 2#64 ∧ R .x21 = N ∧ R .x22 = T0 ∧ R .x23 = T1 ∧
    R .x24 = regs .x24 ∧ R .x25 = regs .x25 ∧ R .x26 = regs .x26 ∧ R .x27 = regs .x27

/-- **The loop's invariant** with `k + 1` passes left: the cursor `16` bytes into the `j`-th triple, `j + k + 1`
    triples in all, `Inv`. -/
def LInv (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (T0 T1 : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ P N j, Regs top regs R T0 T1 P N ∧ P.toNat = (regs .x11).toNat + 24 * j + 16 ∧ N.toNat = k + 1 ∧
    24 * (j + k + 1) = (regs .x12).toNat - (regs .x11).toNat ∧ Inv env m top ret regs M

set_option rv_sym.heap true in
/-- **The loop**, a pass for each triple, from its head to the return. -/
theorem loop {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hd0 : DataRef.InData env [(L.d_c16_493630ab, d_c16_493630ab_words)])
    (hd1 : DataRef.InData env [(L.d_c16_1f281a4e, d_c16_1f281a4e_words)])
    {need needA needP needB : Nat} (hnA : 144 + needA ≤ need) (hnP : 144 + needP ≤ need)
    (hnB : 144 + needB ≤ need)
    (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    (hadd : HoldsT env p L.add.idx needA (APre env) (APost env) FormAddT.OutT AbortStop)
    (hpb : Aborts env p L.panicBoundsCheck.idx needB)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostT env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ k R M, LInv env m top ret regs (L.d_c16_493630ab.hi + L.d_c16_493630ab.lo)
      (L.d_c16_1f281a4e.hi + L.d_c16_1f281a4e.lo) k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 62, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  have hfin := fin hp hL hk hW h16 hlim hpre h2
  refine Total.loop (I := rvIsa) (LInv env m top ret regs (L.d_c16_493630ab.hi + L.d_c16_493630ab.lo)
    (L.d_c16_1f281a4e.hi + L.d_c16_1f281a4e.lo)) fun k R M hI ih => ?_
  obtain ⟨P, N, j, hR, hP, hN, hj, hI⟩ := hI
  have hWM : Windows env top M := hW.after hI.2.2.2.1 hI.1.1
  have hSM : env.Static M := hI.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hI.1.2.1
  obtain ⟨-, -, hbe, -, hba, hbw⟩ := hpre
  rw [inWindow_iff] at hbw
  have hlay := env.layout
  have htl := hW.top_le
  replace hI : True → Inv env m top ret regs M := fun _ => hI
  rv_introT hR
  rv_symT hp stop [120] with [hL, hnA, hnP, hnB] using [hprod, hadd, hpb]
  · exact (tab_ok rfl hd0 hWM (by have := BitVec.le_def.1 hc_1; simp at this; omega)).1
  · exact (tab_ok rfl hd0 hWM (by have := BitVec.le_def.1 hc_1; simp at this; omega)).2
  · exact (tab_ok rfl hd1 hWM (by have := BitVec.lt_def.1 hc; simp at this; omega)).1
  · exact (tab_ok rfl hd1 hWM (by have := BitVec.lt_def.1 hc; simp at this; omega)).2
  · unfold APre
    refine pre_add hW h16 hlim (hI trivial) hret3_14 hret3_16 ⟨hret3_17, hret3_18⟩ ?_ _ ?_ ?_ ?_ ?_ ?_
    all_goals rfl
  all_goals
    have hc4 : m4.code = m.code := by
      rw [hret4_17]; simp only [MachineState.code_setMem]; rw [hret3_19]; exact (hI trivial).2.2.2.1
    have I4 : Inv env m top ret regs m4 := by
      refine post_add hW hlim (hI trivial) hret3_14 ?_ hret4_14 hret4_16 ?_ ?_ ?_ hret4_15 hc4
      all_goals rfl
  · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, hN, h0]; simp))
    have hb1 : (regs .x12).toNat < 2 ^ 64 := (regs .x12).isLt
    refine ih (k - 1) _ _ (by omega) ⟨P + 24#64, N + 18446744073709551615#64, j + 1,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, by omega, I4⟩
    · rw [toNat_add_ofNat (by omega), hP]; omega
    · rw [BitVec.toNat_add, hN]; simp; omega
  · exact hfin _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ I4

set_option rv_sym.heap true in
/-- **The sum over the mapped triples is total**, with 144 bytes of stack beyond its callees', given the two tables
    in the static data. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hd0 : DataRef.InData env [(L.d_c16_493630ab, d_c16_493630ab_words)])
    (hd1 : DataRef.InData env [(L.d_c16_1f281a4e, d_c16_1f281a4e_words)])
    {need needA needP needB : Nat} (hnA : 144 + needA ≤ need) (hnP : 144 + needP ≤ need)
    (hnB : 144 + needB ≤ need) (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    (hadd : FormAddT.SpecT env p L.add.idx needA) (hpb : Aborts env p L.panicBoundsCheck.idx needB) :
    SpecT env p i need := by
  have hadd' : HoldsT env p L.add.idx needA (APre env) (APost env) FormAddT.OutT AbortStop := by
    unfold APre APost; exact hadd
  suffices h : HoldsT env p i need (PreS env) (PostT env) OutT AbortStop by rwa [preS_eq] at h
  rv_autoT hp stop [62, 120] with [hL] using []
  all_goals
    have hP : PreT env regs m := by rw [← preS_eq]; exact hpre_6
    have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
    have hI := entry_ok (ret := ret) (regs := regs) hpre_8 hpre_7 hlim hpre_5 hpre_4
  · exact fin hp hL hk hpre_8 hpre_7 hlim hP hpre_2 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hI
  · obtain ⟨-, -, hbe, hdv, -, hbw⟩ := id hP
    rw [inWindow_iff] at hbw
    have hne : (regs .x11).toNat ≠ (regs .x12).toNat := fun h => hc (BitVec.eq_of_toNat_eq h)
    have hcnt := count hbe hdv
    refine loop hp hL hd0 hd1 hnA hnP hnB hprod hadd' hpb hk hstop hpre_3 hpre_8 hpre_7 hP hpre_2
      (((regs .x12).toNat - (regs .x11).toNat) / 24 - 1) _ _
      ⟨regs .x11 + 16#64, BinOp.mulhu.eval (regs .x12 - regs .x11) 12297829382473034411#64 >>> 4, 0,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, by omega, hI⟩
    · rw [toNat_add_ofNat (by omega)]
    · rw [hcnt]; omega

end Rv64mc.Proof.Layout.SumMapT

/-- info: 'Rv64mc.Proof.Layout.SumMapT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.SumMapT.total
