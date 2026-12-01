/-
  Rv64mc.Proof.Layout.BuildLayoutT.LoopStore

  What `build_layout` (function 45)'s placements loop (labels 401 to 427) needs besides the executor: `next`'s
  iterator kept by a memory agreeing on its words but the cursor and the count, the cursor kept or advanced by a word
  (`iterT_upd`); `next`'s contract at this call site, sealed (`NxPre`, `NxPost`, `NxOut`, `nx_sealed`); and the
  store of one placement into the placements' buffer (labels 401 to 410, `st_ok`), from `PS` (room in the buffer)
  back to the loop's head `PR`.

  ## Main definitions

  * `NxPre`, `NxPost`, `NxOut`, `PS`

  ## Main results

  * `iterT_upd`, `nx_sealed`, `st_ok`
-/

import Rv64mc.Proof.Layout.BuildLayoutT.LoopHead

namespace Rv64mc.Proof.Layout.BuildLayoutT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.PlacementNextT (IterT StackObj)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

/-- **`next`'s iterator kept** by a memory agreeing on the words from `sp` to its end but its cursor and count, its
    cursor kept or advanced by a word from below the slice's end, `NEXT` no lower. -/
theorem iterT_upd {M M' : MachineState} {sp s it : Word} (h : IterT env M sp s it)
    (hk : ∀ a : Word, sp.toNat ≤ a.toNat → a.toNat < it.toNat + 40 → a.toNat % 8 = 0 → a.toNat ≠ it.toNat →
      a.toNat ≠ it.toNat + 16 → M'.getMem a = M.getMem a)
    (hc : M'.getMem it = M.getMem it ∨
      ((M.getMem it).toNat < (M.getMem (it + 8#64)).toNat ∧ M'.getMem it = M.getMem it + 8#64))
    (hn : (env.next M).toNat ≤ (env.next M').toNat) : IterT env M' sp s it := by
  obtain ⟨⟨o1, o2⟩, hal, hs, hle, hm, hw, e1, e2, e3, v1, v2, hv, ⟨r1, r2⟩, r3, r4⟩ := h
  have t8 : (it + 8#64).toNat = it.toNat + 8 := toNat_add_ofNat (by omega)
  have t24 : (it + 24#64).toNat = it.toNat + 24 := toNat_add_ofNat (by omega)
  have t32 : (it + 32#64).toNat = it.toNat + 32 := toNat_add_ofNat (by omega)
  have k8 : M'.getMem (it + 8#64) = M.getMem (it + 8#64) :=
    hk _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have k24 : M'.getMem (it + 24#64) = M.getMem (it + 24#64) :=
    hk _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have k32 : M'.getMem (it + 32#64) = M.getMem (it + 32#64) :=
    hk _ (by omega) (by omega) (by omega) (by omega) (by omega)
  set E := M.getMem (it + 24#64) with hE
  have kE : M'.getMem E = M.getMem E :=
    hk _ (by omega) (by omega) (by omega) (by omega) (by omega)
  set V := M.getMem E with hV
  have hvw := hv.1
  have hva := hv.2.1.2.1
  have hlt : V.toNat + 24 < 2 ^ 64 := by omega
  have q8 : (V + 8#64).toNat = V.toNat + 8 := toNat_add_ofNat (by omega)
  have q16 : (V + 16#64).toNat = V.toNat + 16 := toNat_add_ofNat (by omega)
  have hv' : VecT env M' V 16 := CloneFormsT.vecT_copy hv hvw hva hn
    (hk _ (by omega) (by omega) (by omega) (by omega) (by omega))
    (hk _ (by omega) (by omega) (by omega) (by omega) (by omega))
    (hk _ (by omega) (by omega) (by omega) (by omega) (by omega))
  unfold IterT
  rw [k8, k24, k32, kE]
  refine ⟨⟨o1, o2⟩, hal, hs, ?_, ?_, ?_, e1, e2, e3, v1, v2, hv', ⟨r1, r2⟩, r3, r4⟩
  all_goals rcases hc with hc | ⟨hlt', hc⟩ <;> rw [hc]
  · exact hle
  · have : (M.getMem it + 8#64).toNat = (M.getMem it).toNat + 8 := toNat_add_ofNat (by omega)
    omega
  · exact hm
  · have : (M.getMem it + 8#64).toNat = (M.getMem it).toNat + 8 := toNat_add_ofNat (by omega)
    omega
  · exact hw
  · have e8 : (M.getMem it + 8#64).toNat = (M.getMem it).toNat + 8 := toNat_add_ofNat (by omega)
    rcases hw with h0 | ⟨hw, ha⟩
    · rw [h0] at hlt'; omega
    · rcases Nat.lt_or_ge ((M.getMem it).toNat + 8) (M.getMem (it + 8#64)).toNat with h1 | h1
      · right
        rw [e8]
        exact ⟨hw.sub (by omega) (by omega), by omega⟩
      · left; apply BitVec.eq_of_toNat_eq; rw [e8]; omega

/-- `next`'s arguments at label 414, sealed: the stack pointer, the result `sp + 0x1a0`, the shunt `sp + 0xd8`
    `IterT`, its residual pointer `sp + 0x138`. -/
@[irreducible] def NxPre (env : Env) (top : Word) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = top + 18446744073709551072#64 ∧ r .x10 = top + 18446744073709551488#64 ∧
    r .x11 = top + 18446744073709551288#64 ∧
    M.getMem (top + 18446744073709551320#64) = top + 18446744073709551384#64 ∧
    IterT env M (top + 18446744073709551072#64) (top + 18446744073709551488#64) (top + 18446744073709551288#64)

/-- After `next`, sealed: the end, or the cursor advanced by a word from below the slice's end. -/
@[irreducible] def NxPost (top : Word) (_r : Reg → Word) (M : MachineState) (_r' : Reg → Word) (M' : MachineState) :
    Prop :=
  M'.getMem (top + 18446744073709551488#64) = 2#64 ∨
    ((M.getMem (top + 18446744073709551288#64)).toNat < (M.getMem (top + 18446744073709551296#64)).toNat ∧
      M'.getMem (top + 18446744073709551288#64) = M.getMem (top + 18446744073709551288#64) + 8#64)

/-- What `next` writes here: the result, the shunt's cursor and count, the residual. -/
def NxOut (top : Word) (_r : Reg → Word) (_M : MachineState) (b : Word) : Prop :=
  InRange (top + 18446744073709551488#64) 24 b ∨ InRange (top + 18446744073709551288#64) 8 b ∨
    InRange (top + 18446744073709551304#64) 8 b ∨ InRange (top + 18446744073709551384#64) 8 b

/-- **`next`'s contract at label 414**, from `NxPre` to `NxPost`, writing at most `NxOut`. -/
theorem nx_sealed {p : Lprog (Op Reg) Reg} {j needN : Nat} {top : Word} (hnx : PlacementNextT.SpecT env p j needN)
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (h16 : top.toNat % 16 = 0) :
    HoldsT env p j needN (NxPre env top) (NxPost top) (NxOut top) (Stop := AbortStop) := by
  have q1 : (top + 18446744073709551072#64).toNat = top.toNat - 544 := top_sub rfl (by omega)
  have q2 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := top_sub rfl (by omega)
  have e8 : top + 18446744073709551288#64 + 8#64 = top + 18446744073709551296#64 := by rw [BitVec.add_assoc]; rfl
  have e16 : top + 18446744073709551288#64 + 16#64 = top + 18446744073709551304#64 := by rw [BitVec.add_assoc]; rfl
  have e32 : top + 18446744073709551288#64 + 32#64 = top + 18446744073709551320#64 := by rw [BitVec.add_assoc]; rfl
  refine Isa.TContract.mono hnx (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold NxPre at hcp
    obtain ⟨r2, r10, r11, -, hI⟩ := hcp
    unfold PlacementNextT.PreT StackObj
    rw [r2, r10, r11, q1, q2]
    exact ⟨⟨by omega, by omega⟩, by omega, hI⟩
  · have hcp := hpre.1.2.2.2.2.1
    unfold NxPre at hcp
    obtain ⟨-, r10, r11, w32, -⟩ := hcp
    refine ⟨⟨ha, ⟨hf.1, hf.2.1, fun a hna => hf.2.2 a fun hw => hna ?_⟩, hst, ?_⟩, hc⟩
    · rcases hw with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · refine .inr (.inr (.inr ?_))
        unfold PlacementNextT.OutT at h
        rw [r10, r11, e16, e32, w32] at h
        exact h
    · unfold NxPost
      unfold PlacementNextT.PostT at hP
      rw [r10, r11, e8] at hP
      exact hP

/-- `H`: the placements' header, `sp + 0x170`. -/
abbrev hPl (top : Word) : Word := top + 18446744073709551440#64

/-- **At the placement's store** (label 401) with `n` bytes of kappas left: as `PR`, the buffer allocated since the
    outer loop's exit with room for one more (`x21 < cap`). -/
def PS (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (n : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ M0 MT B hc hp hl, R .x2 = top + 18446744073709551072#64 ∧ R .x19 = hp ∧ R .x24 = hl ∧ R .x9 = 2#64 ∧
    SF env top ret regs m MT B hc hp hl M0 ∧ Fr env ret top regs m M0 M ∧ VecT env M (hPl top) 24 ∧
    (env.next M0).toNat ≤ (vecPtr M (hPl top)).toNat ∧
    R .x22 = vecPtr M (hPl top) ∧ R .x21 = vecLen M (hPl top) ∧ (R .x21).toNat < (vecCap M (hPl top)).toNat ∧
    R .x8 = BitVec.ofNat 64 (24 * (R .x21).toNat) ∧
    M.getMem (top + 18446744073709551320#64) = top + 18446744073709551384#64 ∧
    IterT env M (top + 18446744073709551072#64) (top + 18446744073709551488#64) (top + 18446744073709551288#64) ∧
    (M.getMem (top + 18446744073709551296#64)).toNat - (M.getMem (top + 18446744073709551288#64)).toNat = n

set_option rv_sym.heap true in
/-- **The placement's store** (labels 401 to 410, pc 802 to 822): its three words into the buffer at its length,
    the length incremented. -/
theorem st_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (_hL : L.WF p)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0) (n : Nat)
    (h822 : ∀ R M, PR env top ret regs m n R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 822, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PS env top ret regs m n R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 802, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨M0, MT, B, hc, hp', hl, r2, r19, r24, r9, hSF, hFr, hV, hP0, r22, r21, hlt, r8, hw, hIt, hn⟩
  have htl := hW.top_le
  have hM := hFr.mem
  have hnM := hM.1.2.1
  have hlay := env.layout
  obtain ⟨-, -, hcap⟩ := FormReprT.vecT_buf hV
  have hb := PairFormT.vecT_bufCap hV
  have hc0 : (vecCap M (hPl top)).toNat ≠ 0 := by omega
  obtain ⟨g1, g2, g3⟩ := hb.resolve_left hc0
  unfold Env.Live at g2
  have hx8 : (R .x8).toNat = 24 * (R .x21).toNat := by rw [r8, BitVec.toNat_ofNat]; omega
  have hA : (R .x22 + R .x8).toNat = (vecPtr M (hPl top)).toNat + 24 * (R .x21).toNat := by
    rw [BitVec.toNat_add, hx8, r22]; omega
  have hroom : (vecPtr M (hPl top)).toNat + 24 * (R .x21).toNat + 24 ≤ (env.next M).toNat := by
    have := Nat.mul_le_mul_left 24 (show (R .x21).toNat + 1 ≤ (vecCap M (hPl top)).toNat by omega)
    omega
  have hal : (R .x22 + R .x8).toNat % 8 = 0 := by rw [hA]; omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  replace hSF := fun _ : True => hSF
  replace hFr := fun _ : True => hFr
  replace hV := fun _ : True => hV
  replace hIt := fun _ : True => hIt
  rv_introT r2
  rv_symT hp stop [822] with [_hL]
  have a8 : (R .x22 + R .x8 + 8#64).toNat = (R .x22 + R .x8).toNat + 8 := toNat_add_ofNat (by omega)
  have a16 : (R .x22 + R .x8 + 16#64).toNat = (R .x22 + R .x8).toNat + 16 := toNat_add_ofNat (by omega)
  have q456 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := top_sub rfl (by omega)
  obtain ⟨F1, n1⟩ := Fr.fresh hlim (a := R .x22 + R .x8 + 16#64) (v := M.getMem (top + 18446744073709551504#64))
    (by omega) (by omega) (hFr trivial)
  obtain ⟨F2, n2⟩ := Fr.fresh hlim (a := R .x22 + R .x8 + 8#64) (v := M.getMem (top + 18446744073709551496#64))
    (by omega) (by rw [n1]; omega) F1
  obtain ⟨F3, n3⟩ := Fr.fresh hlim (a := R .x22 + R .x8) (v := M.getMem (top + 18446744073709551488#64))
    (by omega) (by rw [n2, n1]; omega) F2
  have F4 := Fr.slot hlim (c := 18446744073709551456#64) (v := R .x21 + 1#64) (by decide) (by decide) F3
  generalize hM1 : (((M.setMem (R .x22 + R .x8 + 16#64) (M.getMem (top + 18446744073709551504#64))).setMem
      (R .x22 + R .x8 + 8#64) (M.getMem (top + 18446744073709551496#64))).setMem
      (R .x22 + R .x8) (M.getMem (top + 18446744073709551488#64))).setMem
      (top + 18446744073709551456#64) (R .x21 + 1#64) = M1 at F4
  have nM1 : env.next M1 = env.next M := by rw [← hM1, next_slot hlim (by decide), n3, n2, n1]
  have rd : ∀ a : Word, top.toNat - 544 ≤ a.toNat → a.toNat ≠ top.toNat - 160 → M1.getMem a = M.getMem a := by
    intro a h1 h2
    rw [← hM1, get_ne (by omega), get_ne (by omega), get_ne (by omega), get_ne (by omega)]
  have rdc : ∀ c : Word, 18446744073709551072 ≤ c.toNat → c.toNat ≠ 18446744073709551456 →
      M1.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => by
    have := c.isLt
    have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by rw [BitVec.toNat_add]; omega
    exact rd _ (by omega) (by omega)
  have l16 : M1.getMem (top + 18446744073709551456#64) = R .x21 + 1#64 := by
    rw [← hM1, MachineState.getMem_setMem_eq]
  have hl1 : (R .x21 + 1#64).toNat = (R .x21).toNat + 1 := toNat_add_ofNat (by omega)
  have eH8 : hPl top + 8#64 = top + 18446744073709551448#64 := by rw [BitVec.add_assoc]; rfl
  have eH16 : hPl top + 16#64 = top + 18446744073709551456#64 := by rw [BitVec.add_assoc]; rfl
  have c0 : M1.getMem (hPl top) = vecCap M (hPl top) := by rw [vecCap_eq, rdc _ (by decide) (by decide)]
  have p8 : M1.getMem (hPl top + 8#64) = vecPtr M (hPl top) := by
    rw [vecPtr_eq, eH8, rdc _ (by decide) (by decide)]
  have v16 : M1.getMem (hPl top + 16#64) = R .x21 + 1#64 := by rw [eH16, l16]
  have ec : vecCap M1 (hPl top) = vecCap M (hPl top) := by rw [vecCap_eq, c0]
  have ep : vecPtr M1 (hPl top) = vecPtr M (hPl top) := by rw [vecPtr_eq, p8]
  have el : vecLen M1 (hPl top) = R .x21 + 1#64 := by rw [vecLen_eq, v16]
  have hq1 : (top + 18446744073709551288#64).toNat = top.toNat - 328 := top_sub rfl (by omega)
  have hq2 : (top + 18446744073709551072#64).toNat = top.toNat - 544 := top_sub rfl (by omega)
  refine h822 _ _ ⟨⟨M0, MT, B, hc, hp', hl, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x19, r19],
    by rw [Tactic.rf_get_x24, r24], by rw [Tactic.rf_get_x9, r9], hSF trivial, F4, ?vt, ?dj, ?g22, ?g21, ?g8, ?it,
    ?gn⟩, ?gw⟩
  case vt =>
    have hH : (hPl top).toNat = top.toNat - 176 := top_sub rfl (by omega)
    have hH' : (top + 18446744073709551440#64).toNat = top.toNat - 176 := hH
    have hw24 : InWin env (hPl top) 24 := .inr ⟨by omega, by omega⟩
    exact vecT_of hw24 (by omega) c0 p8 v16 (hb.mono (by rw [nM1])) (by omega) hcap
  case dj => right; rw [ep]; exact hP0
  case g22 => rw [Tactic.rf_get_x22, ep, r22]
  case g21 => rw [Tactic.rf_get_x21, el]
  case g8 =>
    rw [Tactic.rf_get_x8, Tactic.rf_get_x21, hl1]
    apply BitVec.eq_of_toNat_eq
    have := Nat.mul_le_mul_left 24 (show (R .x21).toNat + 1 ≤ (vecCap M (hPl top)).toNat by omega)
    rw [BitVec.toNat_add, hx8, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  case it =>
    refine iterT_upd (hIt trivial) (fun a h1 h2 _ _ _ => rd a (by omega) (by omega)) (.inl ?_) (by rw [nM1])
    exact rdc _ (by decide) (by decide)
  case gn => rw [rdc _ (by decide) (by decide), rdc _ (by decide) (by decide)]; exact hn
  case gw => rw [rdc _ (by decide) (by decide)]; exact hw

end Rv64mc.Proof.Layout.BuildLayoutT
