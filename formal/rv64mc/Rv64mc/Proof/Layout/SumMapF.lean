/-
  Rv64mc.Proof.Layout.SumMapF

  The sum over `iter().map(|&(a, b, k)| prod(T0[a], T1[b], k))` (function 207) computes `Model.formSumRust` of the
  mapped triples: `SumMapT`'s loop again over `prod`'s total contract and `add`'s functional contract with its
  ghosts chosen by the state (`FormAddG`), the running sum at `top - 144` a `self` value (`AddScaledVals.SelfV`) in
  `[NEXT at entry, NEXT)` holding the sum of the first `j` mapped triples (`LInvF`). The slice is the caller's static
  table (`SliceV`: its words wherever the static data hold), the two-word tables `T0`, `T1` the template's. Each
  `prod`'s result, fresh since its entry, is `other` for `add` (`ex_at`); the sum is moved to `sret` (`fst_v`).

  ## Main definitions

  * `SliceV`, `mapF`, `PreF`, `PostF`, `SpecF`, `specW`, `LInvF`

  ## Main results

  * `fst_v`, `finF`, `ex_at`, `loopF`, `totalF`
-/

import Rv64mc.Proof.Layout.SumMapT
import Rv64mc.Proof.Layout.SumArr3F

namespace Rv64mc.Proof.Layout.SumMapF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.MemoryIfT (APre APost Fresh40)
open Rv64mc.Proof.Layout.SumArr3T (PostT OutT)
open Rv64mc.Proof.Layout.SumMapT (PreT Slots Inv Kept fst fst_eq fin_ok count tab_ok entry entry_ok cpS cpS_get
  pre_add post_add Regs)
open Rv64mc.Proof.Layout.AddScaledVals (SelfV)
open Rv64mc.Proof.Layout.AddScaledF (OthV Hide hide_iff)
open Rv64mc.Proof.Layout.FormAddG (Extra)
open Rv64mc.Gen.Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64 (Link tmpl d_c16_493630ab_words
  d_c16_1f281a4e_words)
open LeanVM.Protocol.Verifier (Form)

variable {env : Env}

/-- **The slice `[a1, a2)` holds the triples `lane`** wherever the static data hold, each number below `2^64`. -/
def SliceV (env : Env) (lane : List (Nat × Nat × Nat)) (regs : Reg → Word) : Prop :=
  24 * lane.length = (regs .x12).toNat - (regs .x11).toNat ∧
    (∀ t ∈ lane, t.1 < 2 ^ 64 ∧ t.2.1 < 2 ^ 64 ∧ t.2.2 < 2 ^ 64) ∧
    ∀ M, env.Static M → ∀ n (h : n < lane.length),
      M.getMem (regs .x11 + BitVec.ofNat 64 (24 * n)) = BitVec.ofNat 64 lane[n].1 ∧
      M.getMem (regs .x11 + BitVec.ofNat 64 (24 * n + 8)) = BitVec.ofNat 64 lane[n].2.1 ∧
      M.getMem (regs .x11 + BitVec.ofNat 64 (24 * n + 16)) = BitVec.ofNat 64 lane[n].2.2

/-- The mapped triples: `prod(T0[a], T1[b], k)`, the tables' words as numbers. -/
def mapF (lane : List (Nat × Nat × Nat)) : List Form :=
  lane.map fun t => Model.prodRust ((d_c16_493630ab_words.map BitVec.toNat).getD t.1 0)
    ((d_c16_1f281a4e_words.map BitVec.toNat).getD t.2.1 0) t.2.2

/-- **The functional precondition**: `SumMapT.PreT` and the slice's triples. -/
def PreF (env : Env) (lane : List (Nat × Nat × Nat)) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ SliceV env lane regs

/-- **The functional postcondition**: `SumArr3T.PostT`, `sret` holding the sum of the mapped triples as a `self`
    value whose buffers were allocated by the call. -/
def PostF (env : Env) (lane : List (Nat × Nat × Nat)) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ SelfV env (env.next m) (regs .x10) m' (Model.formSumRust (mapF lane)).terms

/-- **The functional total contract of the sum over the mapped triples.** -/
def SpecF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ lane, HoldsT env p i need (PreF env lane) (PostF env lane) OutT AbortStop

/-- **The windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ lane, HoldsW env p i need (PreF env lane) (PostF env lane) OutT

theorem ofF {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecF env p i need) : specW env p i need :=
  fun lane => (h lane).holds_abort_code

/-- **The sum moved to `sret`** by the return's stores. -/
theorem fst_v {M : MachineState} {top a lo : Word} {acc : List (List Nat × E)}
    (htl : top.toNat ≤ 0xc0000000) (hlim : env.stackLimit.toNat + 144 ≤ top.toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (ha : top.toNat ≤ a.toNat) (ha2 : a.toNat + 24 ≤ 0xc0000000)
    (G : SelfV env lo (top + 18446744073709551472#64) M acc) : SelfV env lo a (fst M top a) acc := by
  have hlay := env.layout
  have t144 := top_sub (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
  have a8 : (a + 8#64).toNat = a.toNat + 8 := toNat_add_ofNat (by omega)
  have a16 : (a + 16#64).toNat = a.toNat + 16 := toNat_add_ofNat (by omega)
  have gM : ∀ x : Word, x.toNat < a.toNat → (fst M top a).getMem x = M.getMem x := fun x hx => by
    rw [fst_eq, get_ne (by omega), get_ne (by omega), get_ne (by omega)]
  have nM : env.next (fst M top a) = env.next M := gM _ (by omega)
  refine FormAddF.selfV_move G (fun j hj => ?_) (fun b hb => gM b (by omega)) (by rw [nM]) (by omega)
  rw [fst_eq]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · simp only [Nat.mul_zero, BitVec.add_zero]
    rw [get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq]
  · simp only [Nat.mul_one, BitVec.add_assoc]
    rw [get_ne (by omega), MachineState.getMem_setMem_eq]; rfl
  · simp only [BitVec.add_assoc]
    rw [MachineState.getMem_setMem_eq]; rfl

/-! ## One pass's values -/

/-- A table word at an index below `2`, as the code addresses it. -/
theorem tab_word {D : DataRef} {ws : List Word} {M : MachineState} (hl : ws.length = 2)
    (hdata : DataRef.InData env [(D, ws)]) (hS : env.Static M) {a : Nat} (ha : a < 2) :
    (M.getMem (D.hi + D.lo + BitVec.ofNat 64 a <<< 3)).toNat = (ws.map BitVec.toNat).getD a 0 := by
  have e' : BitVec.ofNat 64 a <<< 3 = BitVec.ofNat 64 (8 * a) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  rw [e', (hdata.words (List.mem_singleton_self _)).get hS a (by omega)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show a < ws.length by omega)]

/-- **The `prod` a pass builds is the `j`-th mapped triple**: the triple read at the cursor `P`, `16` bytes into it. -/
theorem form_eq {lane : List (Nat × Nat × Nat)} {regs : Reg → Word} {M : MachineState} {P : Word} {j : Nat}
    {L : Link} (hd0 : DataRef.InData env [(L.d_c16_493630ab, d_c16_493630ab_words)])
    (hd1 : DataRef.InData env [(L.d_c16_1f281a4e, d_c16_1f281a4e_words)]) (hS : env.Static M)
    (hsl : SliceV env lane regs) (hj : j < lane.length) (hP : P.toNat = (regs .x11).toNat + 24 * j + 16)
    (hb : (regs .x12).toNat < 2 ^ 64)
    (hc1 : M.getMem (P + 18446744073709551600#64) ≤ 1#64) (hc : M.getMem (P + 18446744073709551608#64) < 2#64) :
    Model.prodRust
      (M.getMem (L.d_c16_493630ab.hi + L.d_c16_493630ab.lo + M.getMem (P + 18446744073709551600#64) <<< 3)).toNat
      (M.getMem (L.d_c16_1f281a4e.hi + L.d_c16_1f281a4e.lo + M.getMem (P + 18446744073709551608#64) <<< 3)).toNat
      (M.getMem P).toNat = (mapF lane)[j]'(by simpa [mapF] using hj) := by
  obtain ⟨hlen, hlt, hw⟩ := hsl
  obtain ⟨w0, w1, w2⟩ := hw M hS j hj
  have hb24 : 24 * lane.length ≤ (regs .x12).toNat := by omega
  have hj24 : (regs .x11).toNat + 24 * j + 16 < 2 ^ 64 := by omega
  have e0 : P + 18446744073709551600#64 = regs .x11 + BitVec.ofNat 64 (24 * j) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hP, toNat_add_ofNat (by omega)]; simp; omega
  have e1 : P + 18446744073709551608#64 = regs .x11 + BitVec.ofNat 64 (24 * j + 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hP, toNat_add_ofNat (by omega)]; simp; omega
  have e2 : P = regs .x11 + BitVec.ofNat 64 (24 * j + 16) := by
    apply BitVec.eq_of_toNat_eq
    rw [hP, toNat_add_ofNat (by omega)]; omega
  obtain ⟨l0, l1, l2⟩ := hlt _ (List.getElem_mem hj)
  rw [e0, w0] at hc1 ⊢
  rw [e1, w1] at hc ⊢
  rw [e2, w2]
  have a0 : lane[j].1 < 2 := by
    have := BitVec.le_def.1 hc1; simp at this; omega
  have a1 : lane[j].2.1 < 2 := by
    have := BitVec.lt_def.1 hc; simp at this; omega
  rw [tab_word rfl hd0 hS a0, tab_word rfl hd1 hS a1]
  have l2' : lane[j].2.2 < 18446744073709551616 := l2
  simp [mapF, Nat.mod_eq_of_lt l2']

/-- `prod`'s monomial's indices are below `2^64`. -/
theorem prod_idx {a b e : Word} :
    ∀ t ∈ (Model.prodRust a.toNat b.toNat e.toNat).terms, ∀ i ∈ t.1, i < 2 ^ 64 := by
  have := a.isLt; have := b.isLt
  intro t ht i hi
  simp only [Model.prodRust, List.mem_singleton] at ht
  subst ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl <;> omega

/-- One more term of the fold. -/
theorem sum_take_succ {Fs : List Form} {j : Nat} (hj : j < Fs.length) :
    Model.formSumRust (Fs.take (j + 1)) = Model.addRust (Model.formSumRust (Fs.take j)) Fs[j] := by
  unfold Model.formSumRust
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.foldl_append]
  rfl

/-- **A pass's `prod` result is `other` for `add`**, the running sum moved to `top - 120` as `self`. -/
theorem ex_at {m M m3 : MachineState} {top ret : Word} {regs R1 R : Reg → Word} {F : Form} {acc : Form}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 144 ≤ top.toNat) (hI : Inv env m top ret regs M)
    (hV : SelfV env (env.next m) (top + 18446744073709551472#64) M acc.terms)
    (d1 : env.Frame (top + 18446744073709551472#64) (Spec.Layout.Term.Out R1 M) M m3)
    (r1 : R1 .x10 = top + 18446744073709551520#64)
    (e1 : FormIn (env.next M) (env.next m3) m3 (top + 18446744073709551520#64) F)
    (hidx : ∀ t ∈ F.terms, ∀ i ∈ t.1, i < 2 ^ 64)
    (s11 : R .x11 = top + 18446744073709551496#64) (s12 : R .x12 = m3.getMem (top + 18446744073709551528#64))
    (s13 : R .x13 = m3.getMem (top + 18446744073709551536#64)) :
    Extra env acc F.terms (env.next m) (env.next M) (env.next m3) R (cpS m3 M top) := by
  obtain ⟨hF, -, -, -, -, B⟩ := hI
  have hlay := env.layout
  have htl := hW.top_le
  have hge := hW.nextAddr_ge
  have t96 := top_sub (top := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  have t120 := top_sub (top := top) (c := 18446744073709551496#64) (k := 120) rfl (by omega)
  have t144 := top_sub (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
  have t112 := top_sub (top := top) (c := 18446744073709551504#64) (k := 112) rfl (by omega)
  have t104 := top_sub (top := top) (c := 18446744073709551512#64) (k := 104) rfl (by omega)
  have t88 := top_sub (top := top) (c := 18446744073709551528#64) (k := 88) rfl (by omega)
  have t80 := top_sub (top := top) (c := 18446744073709551536#64) (k := 80) rfl (by omega)
  have o1 : ∀ x : Word, Spec.Layout.Term.Out R1 M x → top.toNat - 96 ≤ x.toNat ∧ x.toNat < top.toNat - 72 :=
    fun x hx => by
      unfold Spec.Layout.Term.Out InRange at hx; rw [r1] at hx; simp only [Layouts.Form.byteSize] at hx; omega
  have nM := hF.1
  have n1 := d1.1
  have x1 := d1.2.1
  have nC : env.next (cpS m3 M top) = env.next m3 := cpS_get (by omega) (.inl (by omega))
  have kC : ∀ b : Word, b.toNat < (env.next M).toNat → (cpS m3 M top).getMem b = M.getMem b := fun b hb => by
    rw [cpS_get (by omega) (.inl (by omega))]
    exact fkeep d1 (.inl (by omega)) (.inl hb) (fun e => by rw [e] at hb; omega) fun h => by have := o1 b h; omega
  have cC : vecCap (cpS m3 M top) (top + 18446744073709551496#64) = vecCap M (top + 18446744073709551472#64) := by
    rw [vecCap_eq, vecCap_eq]; unfold cpS; rw [get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq]
  have pC : vecPtr (cpS m3 M top) (top + 18446744073709551496#64) = vecPtr M (top + 18446744073709551472#64) := by
    rw [vecPtr_eq, vecPtr_eq, StateDerivedT.add_add (d := 18446744073709551504#64) rfl,
      StateDerivedT.add_add (d := 18446744073709551480#64) rfl]; unfold cpS
    rw [get_ne (by omega), MachineState.getMem_setMem_eq]
  have hS : SelfV env (env.next m) (top + 18446744073709551496#64) (cpS m3 M top) acc.terms := by
    refine FormAddF.selfV_move hV (fun j hj => ?_) kC (by rw [nC]; omega) (by omega)
    unfold cpS
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.mul_zero, BitVec.add_zero]
      rw [get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq]
    · simp only [Nat.mul_one]
      rw [StateDerivedT.add_add (d := 18446744073709551504#64) rfl,
        StateDerivedT.add_add (d := 18446744073709551480#64) rfl, get_ne (by omega), MachineState.getMem_setMem_eq]
    · rw [show 8 * 2 = 16 from rfl, StateDerivedT.add_add (d := 18446744073709551512#64) rfl,
        StateDerivedT.add_add (d := 18446744073709551488#64) rfl, MachineState.getMem_setMem_eq]
  have e1C : FormIn (env.next M) (env.next m3) (cpS m3 M top) (top + 18446744073709551520#64) F :=
    FormInKeep.formIn_keep e1 (fun j hj => cpS_get (by omega) (.inr (by
      rw [toNat_add_ofNat (by omega)]; omega))) fun b _ h2 => cpS_get (by omega) (.inl (by omega))
  obtain ⟨q, cap, hv, -⟩ := e1C
  have v8 : vecPtr (cpS m3 M top) (top + 18446744073709551520#64) = m3.getMem (top + 18446744073709551528#64) := by
    rw [vecPtr_eq, StateDerivedT.add_add (d := 18446744073709551528#64) rfl]
    exact cpS_get (by omega) (.inr (by omega))
  have v16 : vecLen (cpS m3 M top) (top + 18446744073709551520#64) = m3.getMem (top + 18446744073709551536#64) := by
    rw [vecLen_eq, StateDerivedT.add_add (d := 18446744073709551536#64) rfl]
    exact cpS_get (by omega) (.inr (by omega))
  have q12 : R .x12 = q := by rw [s12, ← v8]; exact hv.ptr_eq
  have q13 : R .x13 = BitVec.ofNat 64 F.terms.length := by rw [s13, ← v16]; exact hv.len_eq
  refine ⟨by rw [s11]; exact hS, by rw [nC]; omega, ⟨by rw [q12]; exact hv.elems, by rw [nC], hidx, ?_, ?_⟩, ?_⟩
  · rw [s11]; exact .inl (by omega)
  · rw [s11, cC, pC]
    unfold Fresh40 at B
    rcases B with h0 | ⟨-, h1⟩
    · exact .inl h0
    · exact .inr (.inr h1)
  · rw [q13]; have := hv.len_le; have := hv.cap_lt
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)

set_option rv_sym.heap true in
/-- **From the loop's exit** (instruction 60): `SumMapT.fin` with the sum's value moved to `sret`. -/
theorem finF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (_hL : L.WF p)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {lane : List (Nat × Nat × Nat)}
    (hk : ∀ r' m', HoldsT.post env (PostF env lane) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (hlim : env.stackLimit.toNat + 144 ≤ top.toNat)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) :
    ∀ R M, Kept top regs R → Inv env m top ret regs M →
      SelfV env (env.next m) (top + 18446744073709551472#64) M (Model.formSumRust (mapF lane)).terms →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 120, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR hI hV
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
  have V := fst_v (a := regs .x10) htl hlim hI.1.2.1 (by omega) (by omega) hV
  have hc : (fst M top (regs .x10)).code = m.code := by
    rw [fst_eq]; simp only [MachineState.code_setMem]; exact hI.2.2.2.1
  rw [fst_eq] at hPost hSt F s1 s2 s3 s4 s5 s6 s7 s8 s9 hc V
  replace hI : True → Inv env m top ret regs M := fun _ => hI
  rv_introT hR
  rv_symT hp with [_hL]
  all_goals obtain ⟨-, ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩, -⟩ := hI trivial
  · rw [Tactic.rf_get_x1]; exact t1
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, F, hSt, hPost _, V⟩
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

/-- **The loop's invariant** with `k + 1` passes left: `SumMapT.LInv`'s, the running sum at `top - 144` the sum of
    the first `j` of `Fs`. -/
def LInvF (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (T0 T1 : Word) (Fs : List Form)
    (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  ∃ P N j, Regs top regs R T0 T1 P N ∧ P.toNat = (regs .x11).toNat + 24 * j + 16 ∧ N.toNat = k + 1 ∧
    24 * (j + k + 1) = (regs .x12).toNat - (regs .x11).toNat ∧ Inv env m top ret regs M ∧
    SelfV env (env.next m) (top + 18446744073709551472#64) M (Model.formSumRust (Fs.take j)).terms

set_option rv_sym.heap true in
/-- **The loop**, a pass for each triple, from its head to the return. -/
theorem loopF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hd0 : DataRef.InData env [(L.d_c16_493630ab, d_c16_493630ab_words)])
    (hd1 : DataRef.InData env [(L.d_c16_1f281a4e, d_c16_1f281a4e_words)])
    {need needA needP needB : Nat} (hnA : 144 + needA ≤ need) (hnP : 144 + needP ≤ need)
    (hnB : 144 + needB ≤ need)
    (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    (hadd : FormAddG.SpecG env p L.add.idx needA)
    (hpb : Aborts env p L.panicBoundsCheck.idx needB) {lane : List (Nat × Nat × Nat)}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF env lane) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (hsl : SliceV env lane regs) (h2 : regs .x2 = top) :
    ∀ k R M, LInvF env m top ret regs (L.d_c16_493630ab.hi + L.d_c16_493630ab.lo)
      (L.d_c16_1f281a4e.hi + L.d_c16_1f281a4e.lo) (mapF lane) k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 62, ret, top⟩ :: rest, R, M⟩ := by
  have hadd' : HoldsT env p L.add.idx needA
      (fun regs M => APre env regs M ∧ Hide (∃ f os lo2 hi2, Extra env f os (env.next m) lo2 hi2 regs M))
      (fun regs M r' m' => APost env regs M r' m' ∧ Hide (∀ f os lo2 hi2, Extra env f os (env.next m) lo2 hi2 regs M →
        SelfV env (env.next m) (regs .x10) m' (Model.addRust f ⟨os⟩).terms)) FormAddT.OutT AbortStop :=
    hadd (env.next m)
  have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
  have hfin := finF hp hL hk hW h16 hlim hpre h2
  refine Total.loop (I := rvIsa) (LInvF env m top ret regs (L.d_c16_493630ab.hi + L.d_c16_493630ab.lo)
    (L.d_c16_1f281a4e.hi + L.d_c16_1f281a4e.lo) (mapF lane)) fun k R M hI ih => ?_
  obtain ⟨P, N, j, hR, hP, hN, hj, hI, hV⟩ := hI
  have hWM : Windows env top M := hW.after hI.2.2.2.1 hI.1.1
  have hSM : env.Static M := hI.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hI.1.2.1
  obtain ⟨-, -, hbe, -, hba, hbw⟩ := hpre
  rw [inWindow_iff] at hbw
  have hlay := env.layout
  have htl := hW.top_le
  replace hI : True → Inv env m top ret regs M := fun _ => hI
  replace hV : True → SelfV env (env.next m) (top + 18446744073709551472#64) M
      (Model.formSumRust ((mapF lane).take j)).terms := fun _ => hV
  rv_introT hR
  rv_symT hp stop [120] with [hL, hnA, hnP, hnB] using [hprod, hadd', hpb]
  · exact (tab_ok rfl hd0 hWM (by have := BitVec.le_def.1 hc_1; simp at this; omega)).1
  · exact (tab_ok rfl hd0 hWM (by have := BitVec.le_def.1 hc_1; simp at this; omega)).2
  · exact (tab_ok rfl hd1 hWM (by have := BitVec.lt_def.1 hc; simp at this; omega)).1
  · exact (tab_ok rfl hd1 hWM (by have := BitVec.lt_def.1 hc; simp at this; omega)).2
  · unfold APre
    refine pre_add hW h16 hlim (hI trivial) hret3_14 hret3_16 ⟨hret3_17, hret3_18⟩ ?_ _ ?_ ?_ ?_ ?_ ?_
    all_goals rfl
  · have hjl : j < lane.length := by have := hsl.1; omega
    refine hide_iff.2 ⟨_, _, _, _, ex_at hW hlim (hI trivial) (hV trivial) hret3_14 ?_ hret3_16 prod_idx ?_ ?_ ?_⟩
    all_goals rfl
  all_goals
    have hjl : j < lane.length := by have := hsl.1; omega
    have hFe := form_eq hd0 hd1 hSM hsl hjl hP (regs .x12).isLt hc_1 hc_2
    have hc4 : m4.code = m.code := by
      rw [hret4_18]; simp only [MachineState.code_setMem]; rw [hret3_19]; exact (hI trivial).2.2.2.1
    have I4 : Inv env m top ret regs m4 := by
      refine post_add hW hlim (hI trivial) hret3_14 ?_ hret4_14 hret4_16 ?_ ?_ ?_ hret4_15 hc4
      all_goals rfl
    have W4 : SelfV env (env.next m) (top + 18446744073709551472#64) m4
        (Model.formSumRust ((mapF lane).take (j + 1))).terms := by
      rw [sum_take_succ (by simpa [mapF] using hjl), ← hFe]
      exact (hide_iff.1 hret4_17) _ _ _ _
        (ex_at hW hlim (hI trivial) (hV trivial) hret3_14 rfl hret3_16 prod_idx rfl rfl rfl)
  · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, hN, h0]; simp))
    have hb1 : (regs .x12).toNat < 2 ^ 64 := (regs .x12).isLt
    refine ih (k - 1) _ _ (by omega) ⟨P + 24#64, N + 18446744073709551615#64, j + 1,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, by omega, I4, W4⟩
    · rw [toNat_add_ofNat (by omega), hP]; omega
    · rw [BitVec.toNat_add, hN]; simp; omega
  · have hk0 : k = 0 := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_add, hN] at this; simp at this; omega
    have hl : lane.length = j + 1 := by have := hsl.1; omega
    rw [List.take_of_length_le (by simp [mapF]; omega)] at W4
    exact hfin _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ I4 W4

/-- **`Form::zero()` at `top - 144`** after the prologue, a `self` value. -/
theorem entry_v {m : MachineState} {top ret lo : Word} {regs : Reg → Word} (htl : top.toNat ≤ 0xc0000000)
    (hlim : env.stackLimit.toNat + 144 ≤ top.toNat) :
    SelfV env lo (top + 18446744073709551472#64) (entry m top ret regs) ({} : Form).terms := by
  have hlay := env.layout
  have t144 := top_sub (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
  have t136 := top_sub (top := top) (c := 18446744073709551480#64) (k := 136) rfl (by omega)
  have t128 := top_sub (top := top) (c := 18446744073709551488#64) (k := 128) rfl (by omega)
  refine SumArr3F.zero_v ?_ ?_ ?_
  · unfold entry; rw [get_ne (by omega), get_ne (by omega), MachineState.getMem_setMem_eq]
  · rw [StateDerivedT.add_add (d := 18446744073709551480#64) rfl]
    unfold entry; rw [get_ne (by omega), MachineState.getMem_setMem_eq]
  · rw [StateDerivedT.add_add (d := 18446744073709551488#64) rfl]
    unfold entry; rw [MachineState.getMem_setMem_eq]

@[irreducible] def PreFS (env : Env) (lane : List (Nat × Nat × Nat)) (regs : Reg → Word) (m : MachineState) :
    Prop :=
  PreF env lane regs m

set_option rv_sym.heap true in
/-- **The sum over the mapped triples computes `Model.formSumRust`**, with 144 bytes of stack beyond its callees',
    given the two tables in the static data. -/
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hd0 : DataRef.InData env [(L.d_c16_493630ab, d_c16_493630ab_words)])
    (hd1 : DataRef.InData env [(L.d_c16_1f281a4e, d_c16_1f281a4e_words)])
    {need needA needP needB : Nat} (hnA : 144 + needA ≤ need) (hnP : 144 + needP ≤ need)
    (hnB : 144 + needB ≤ need) (hprod : ProdAlT.prodSpecT env p L.prod.idx needP)
    (hadd : FormAddF.SpecF env p L.add.idx needA) (hpb : Aborts env p L.panicBoundsCheck.idx needB) :
    SpecF env p i need := by
  intro lane
  suffices h : HoldsT env p i need (PreFS env lane) (PostF env lane) OutT AbortStop from
    Isa.TContract.mono h
      (fun _ _ _ _ ⟨⟨he, hs, hst, hn, hP, hal⟩, hw⟩ => ⟨⟨he, hs, hst, hn, by unfold PreFS; exact hP, hal⟩, hw⟩)
      (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h
  rv_autoT hp stop [62, 120] with [hL] using []
  all_goals
    have hPF : PreF env lane regs m := by unfold PreFS at hpre_6; exact hpre_6
    have hP : PreT env regs m := hPF.1
    have hsl := hPF.2
    have hlim : env.stackLimit.toNat + 144 ≤ top.toNat := by omega
    have hI := entry_ok (ret := ret) (regs := regs) hpre_8 hpre_7 hlim hpre_5 hpre_4
    have hV0 := entry_v (m := m) (ret := ret) (regs := regs) (lo := env.next m) hpre_8.top_le hlim
  · have hl : lane = [] := by
      have := hsl.1; rw [hc] at this; exact List.eq_nil_of_length_eq_zero (by omega)
    subst hl
    exact finF hp hL hk hpre_8 hpre_7 hlim hP hpre_2 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hI hV0
  · obtain ⟨-, -, hbe, hdv, -, hbw⟩ := id hP
    rw [inWindow_iff] at hbw
    have hne : (regs .x11).toNat ≠ (regs .x12).toNat := fun h => hc (BitVec.eq_of_toNat_eq h)
    have hcnt := count hbe hdv
    refine loopF hp hL hd0 hd1 hnA hnP hnB hprod (FormAddG.specG_of hadd) hpb hk hstop hpre_3 hpre_8 hpre_7 hP hsl
      hpre_2 (((regs .x12).toNat - (regs .x11).toNat) / 24 - 1) _ _
      ⟨regs .x11 + 16#64, BinOp.mulhu.eval (regs .x12 - regs .x11) 12297829382473034411#64 >>> 4, 0,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, by omega, hI, hV0⟩
    · rw [toNat_add_ofNat (by omega)]
    · rw [hcnt]; omega

end Rv64mc.Proof.Layout.SumMapF

/-- info: 'Rv64mc.Proof.Layout.SumMapF.totalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.SumMapF.totalF
