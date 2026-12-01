/-
  Rv64mc.Proof.Whir.SubspaceAtW

  `Subspace::at` computes `Model.SubspaceRust.at` (`specW`): the windowed partial contract with `SubspaceAtT.PreT` and
  `Subspace.AtPre`, from a functional total contract (`FnT`, `total`): `SubspaceAtT`'s steps and cut points, with the
  basis in `s1` from `x` (`a2`), the result's buffer filled one word per element (`SubspaceAtW/Loop`), and `roots`
  and `inverses` kept from the entry (`MInvW`); the vector is fresh (`post_of`).

  ## Main definitions

  * `PreF`, `FnT`, `specW`, `MInvW`

  ## Main results

  * `mid_okW`, `total_raw`, `post_of`, `total`, `ofT`
-/

import Rv64mc.Proof.Whir.SubspaceAtW.Fin
import Rv64mc.Proof.Whir.Mem
import Rv64mc.Core.HoldsOfHoldsTStop

namespace Rv64mc.Proof.Whir.SubspaceAtW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir LeanVM.Parameters
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Whir.SubspaceAtT (PreT PostT MInv LInv FinInv Src min_pos src_of)
open Rv64mc.Proof.Whir.VecWordT (shl3)
open Rv64mc.Gen.Verifier.Whir.Subspace.At (Link tmpl)

/-- After the allocation with values: `MInv`, `x` in `s1`, `roots` and `inverses` (at the pointers the `Subspace`
    holds at the entry) kept. -/
def MInvW (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (s : Model.SubspaceRust)
    (R : Reg → Word) (M : MachineState) : Prop :=
  MInv env ret top regs m R M ∧ R .x9 = regs .x12 ∧
    WordsAt M (m.getMem (regs .x11 + 8#64)) (kWords s.roots) ∧
    WordsAt M (m.getMem (regs .x11 + 32#64)) (kWords s.inverses)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- The frame across the header's three stores. -/
local macro "hdr_frame" : tactic => `(tactic| exact Tactic.frame_slot (Tactic.frame_slot (Tactic.frame_slot hF
  (by tn) (by tn)) (by tn) (by tn)) (by tn) (by tn))

/-- A buffer below the heap's end, across the header's three stores into the frame. -/
theorem words_hdr {env : Env} {M : MachineState} {top a v1 v2 v3 : Word} {ws : List Word}
    (hlim : env.stackLimit.toNat + 128 ≤ top.toNat) (h : WordsAt M a ws)
    (hb : a.toNat + 8 * ws.length ≤ env.heapEnd.toNat) :
    WordsAt (((M.setMem (top + 18446744073709551496#64) v1).setMem (top + 18446744073709551504#64) v2).setMem
      (top + 18446744073709551512#64) v3) a ws := by
  have hlay := env.layout
  refine h.keep fun b hbr => ?_
  unfold InRange at hbr
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]

/-- No words, when the zip is empty. -/
theorem words_nil {M : MachineState} {a : Word} {rs is : List K} {x : K} {j : Nat}
    (h : j = 0 ∨ min rs.length is.length = 0) : WordsAt M a (kWords ((Model.subspaceAtLoop rs is x).take j)) := by
  have : (Model.subspaceAtLoop rs is x).take j = [] := by
    rw [List.take_eq_nil_iff, ← List.length_eq_zero_iff, length_at]; omega
  rw [this]; exact Runtime.WBufW.nil (BitVec.isLt _)

/-- No words, when the zip is empty. -/
theorem words_nil0 {M : MachineState} {a : Word} {rs is : List K} {x : K} (h : min rs.length is.length = 0) :
    WordsAt M a (kWords (Model.subspaceAtLoop rs is x)) := by
  rw [← List.take_length (l := Model.subspaceAtLoop rs is x)]; exact words_nil (.inr h)

set_option rv_sym.heap true in
/-- **From the allocation, with values**: the header stored, the zip's length, then the loop or the exit. -/
theorem mid_okW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (s : Model.SubspaceRust) (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 128 ≤ need)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hw11 : InWin env (regs .x11) 48)
    (ha11 : (regs .x11).toNat % 8 = 0) (ho11 : env.Owned m top (regs .x11) 48)
    (hr60 : (m.getMem (regs .x11 + 16#64)).toNat < 2 ^ 60) (hi60 : (m.getMem (regs .x11 + 40#64)).toNat < 2 ^ 60)
    (hlr : (m.getMem (regs .x11 + 16#64)).toNat = s.roots.length)
    (hli : (m.getMem (regs .x11 + 40#64)).toNat = s.inverses.length)
    (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hrl : (m.getMem (regs .x11 + 8#64)).toNat + 8 * s.roots.length ≤ (env.next m).toNat)
    (hil : (m.getMem (regs .x11 + 32#64)).toNat + 8 * s.inverses.length ≤ (env.next m).toNat)
    (hsrc : 0 < min (m.getMem (regs .x11 + 16#64)).toNat (m.getMem (regs .x11 + 40#64)).toNat →
      Src env m (min (m.getMem (regs .x11 + 16#64)).toNat (m.getMem (regs .x11 + 40#64)).toNat)
        (m.getMem (regs .x11 + 8#64)) (m.getMem (regs .x11 + 32#64)))
    (hfin : ∀ R M, FinInvW env ret top regs m
        (min (m.getMem (regs .x11 + 16#64)).toNat (m.getMem (regs .x11 + 40#64)).toNat) s.roots s.inverses
        (BF64.ofBitVec (regs .x12)) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 152, ret, top⟩ :: rest, R, M⟩)
    (hloop : ∀ k R M, LInvW env ret top regs m
        (min (m.getMem (regs .x11 + 16#64)).toNat (m.getMem (regs .x11 + 40#64)).toNat)
        (m.getMem (regs .x11 + 8#64)) (m.getMem (regs .x11 + 32#64)) s.roots s.inverses
        (BF64.ofBitVec (regs .x12)) k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 122, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, MInvW env ret top regs m s R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 62, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hinv, h9, hWr, hWi⟩
  obtain ⟨-, -, -, -, -, hb, hcap, hrc, hfr, hF, -, -, -, h8, h32, h40⟩ := id hinv
  have hl11 := hw11.lt
  have e8 : (regs .x11 + 8#64).toNat = (regs .x11).toNat + 8 := toNat_add_ofNat (by omega)
  have e32 : (regs .x11 + 32#64).toNat = (regs .x11).toNat + 32 := toNat_add_ofNat (by omega)
  have e40 : (regs .x11 + 40#64).toNat = (regs .x11).toNat + 40 := toNat_add_ofNat (by omega)
  have hX : True → _ := fun _ => And.intro hWr hWi
  clear hWr hWi
  rv_introT hinv
  clear hinv_6 hinv_9
  rv_symT hp stop [122, 152] with [(by omega : env.stackLimit.toNat + 128 ≤ top.toNat)]
  all_goals (try rw [h40] at hc); rw [h40] at hc_1
  all_goals
    have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
    obtain ⟨hWr, hWi⟩ := hX trivial
  · refine hfin _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals rv_closeT
    · rw [hc]; simp
    · exact words_nil0 (by rw [← hlr, ← hli, hc]; simp)
  · refine hloop (min (m.getMem (regs .x11 + 16#64)).toNat (m.getMem (regs .x11 + 40#64)).toNat) _ _
      ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsrc (min_pos (.inl ⟨hc, hc_1⟩))⟩, ?_, ?_, ?_, ?_⟩
    all_goals try rv_closeT
    · rw [shl3 (by omega), Nat.min_eq_left (Nat.le_of_lt (BitVec.lt_def.1 hc_1))]
    · exact min_pos (.inl ⟨hc, hc_1⟩)
    · rw [h9]; simp [bas, BF64.toBitVec_ofBitVec]
    · exact words_nil (.inl (by simp))
    · exact words_hdr hlim hWr (by simp [kWords]; omega)
    · exact words_hdr hlim hWi (by simp [kWords]; omega)
  · refine hfin _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals rv_closeT
    · rw [hc]; simp
    · exact words_nil0 (by rw [← hlr, ← hli, hc]; simp)
  · refine hloop (min (m.getMem (regs .x11 + 16#64)).toNat (m.getMem (regs .x11 + 40#64)).toNat) _ _
      ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsrc (min_pos (.inr ⟨hc, hc_1⟩))⟩, ?_, ?_, ?_, ?_⟩
    all_goals try rv_closeT
    · rw [h40, shl3 (by omega), Nat.min_eq_right (BitVec.le_def.1 hc_1)]
    · exact min_pos (.inr ⟨hc, hc_1⟩)
    · rw [h9]; simp [bas, BF64.toBitVec_ofBitVec]
    · exact words_nil (.inl (by simp))
    · exact words_hdr hlim hWr (by simp [kWords]; omega)
    · exact words_hdr hlim hWi (by simp [kWords]; omega)

/-- **A buffer below the heap's end across the prologue's twelve stores**, and `NEXT` kept. -/
theorem words_pro {env : Env} {m : MachineState} {top v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 a : Word}
    {ws : List Word} (hlim : env.stackLimit.toNat + 128 ≤ top.toNat) (h : WordsAt m a ws)
    (hb : a.toNat + 8 * ws.length ≤ env.heapEnd.toNat) :
    WordsAt ((((((((((((m.setMem (top + 18446744073709551608#64) v1).setMem (top + 18446744073709551600#64) v2).setMem
      (top + 18446744073709551592#64) v3).setMem (top + 18446744073709551584#64) v4).setMem
      (top + 18446744073709551576#64) v5).setMem (top + 18446744073709551568#64) v6).setMem
      (top + 18446744073709551560#64) v7).setMem (top + 18446744073709551552#64) v8).setMem
      (top + 18446744073709551544#64) v9).setMem (top + 18446744073709551536#64) v10).setMem
      (top + 18446744073709551528#64) v11).setMem (top + 18446744073709551520#64) v12) a ws ∧
    env.next ((((((((((((m.setMem (top + 18446744073709551608#64) v1).setMem (top + 18446744073709551600#64) v2).setMem
      (top + 18446744073709551592#64) v3).setMem (top + 18446744073709551584#64) v4).setMem
      (top + 18446744073709551576#64) v5).setMem (top + 18446744073709551568#64) v6).setMem
      (top + 18446744073709551560#64) v7).setMem (top + 18446744073709551552#64) v8).setMem
      (top + 18446744073709551544#64) v9).setMem (top + 18446744073709551536#64) v10).setMem
      (top + 18446744073709551528#64) v11).setMem (top + 18446744073709551520#64) v12) = env.next m := by
  have hlay := env.layout
  refine ⟨h.keep fun b hbr => ?_, ?_⟩
  · unfold InRange at hbr
    repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]
  · repeat rw [Tactic.next_setMem (Tactic.ne_of_toNat (by tn))]

/-- A buffer below `NEXT` across a call that keeps every word below it. -/
theorem words_call {env : Env} {P m1 : MachineState} {t a : Word} {ws : List Word} (h : WordsAt P a ws)
    (hk : ∀ b : Word, b.toNat < (env.next P).toNat ∨ t.toNat ≤ b.toNat → m1.getMem b = P.getMem b)
    (hb : a.toNat + 8 * ws.length ≤ (env.next P).toNat) : WordsAt m1 a ws :=
  h.keep fun b hbr => hk b (.inl (by unfold InRange at hbr; omega))

/-- `Subspace::at`'s partial precondition, sealed for the executor. -/
@[irreducible] def ExtraS (env : Env) (s : Model.SubspaceRust) (regs : Reg → Word) (m : MachineState) : Prop :=
  Spec.Whir.Subspace.AtPre env s regs m

theorem extraS {env : Env} {s : Model.SubspaceRust} {regs : Reg → Word} {m : MachineState} :
    ExtraS env s regs m ↔ Spec.Whir.Subspace.AtPre env s regs m := by
  unfold ExtraS; rfl

set_option rv_sym.heap true in
/-- The steps, over `PreT` and `ExtraS`. -/
theorem total_raw (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB needS needR needA needH : Nat} (hnB : 128 + needB ≤ need) (hnS : 128 + needS ≤ need)
    (hnR : 128 + needR ≤ need) (hnA : 128 + needA ≤ need) (hnH : 128 + needH ≤ need)
    (hbm : Field.BaseMulT.specT env p L.baseMul.idx needB) (hsp : Field.SpreadT.specT env p L.spread.idx needS)
    (hrd : Field.ReduceT.specT env p L.reduce.idx needR) (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Aborts env p L.handleError.idx needH) (s : Model.SubspaceRust) :
    HoldsT env p i need (fun regs m => PreT env regs m ∧ ExtraS env s regs m) (PostF env s)
      (SretOut Layouts.Vec.byteSize) (Stop := AbortStop) := by
  have hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  rv_autoT hp stop [2] with [hL, (by omega : env.stackLimit.toNat + 128 ≤ top.toNat)]
  have hv1 : Runtime.VecReprT.VecT env m (regs .x11) 8 := ⟨hpre_14, ⟨hpre_15, hpre_16, hpre_17, hpre_18⟩, hpre_19⟩
  have hv2 : Runtime.VecReprT.VecT env m (regs .x11 + 24#64) 8 :=
    ⟨hpre_20, ⟨hpre_21, hpre_22, hpre_23, hpre_24⟩, hpre_25⟩
  clear hpre_14 hpre_15 hpre_16 hpre_17 hpre_18 hpre_19 hpre_20 hpre_21 hpre_22 hpre_23 hpre_24 hpre_25
  obtain ⟨hr60, hi60, hsrc⟩ := src_of hv1 hv2
  obtain ⟨-, ⟨rp, rc, hvr, hlr⟩, ⟨ip, ic, hvi, hli⟩⟩ := extraS.mp hpre_26
  have fr := vec_fields hvr
  have fi := vec_fields hvi
  simp only [Layouts.Subspace.roots, Layouts.Subspace.inverses, Layouts.Vec.ptr, Layouts.Vec.len, Nat.reduceAdd]
    at fr fi
  have hrw := hvr.elems
  have hiw := hvi.elems
  have hrn : (m.getMem (regs .x11 + 16#64)).toNat = s.roots.length := by
    rw [fr.2.1]; have := hrw.1; simp only [kWords, List.length_map] at this ⊢; rw [BitVec.toNat_ofNat]; omega
  have hin : (m.getMem (regs .x11 + 40#64)).toNat = s.inverses.length := by
    rw [fi.2.1]; have := hiw.1; simp only [kWords, List.length_map] at this ⊢; rw [BitVec.toNat_ofNat]; omega
  have hrl : (m.getMem (regs .x11 + 8#64)).toNat + 8 * s.roots.length ≤ (env.next m).toNat := by
    rw [fr.1]; unfold Env.Live at hlr; simpa [kWords, Layouts.K.byteSize] using hlr
  have hil : (m.getMem (regs .x11 + 32#64)).toNat + 8 * s.inverses.length ≤ (env.next m).toNat := by
    rw [fi.1]; unfold Env.Live at hli; simpa [kWords, Layouts.K.byteSize] using hli
  rw [← fr.1] at hrw
  rw [← fi.1] at hiw
  have hfin := fin_okW env p i L hp s hk hpre_3 (by omega) hpre_27 hpre_28 hpre_6 hpre_7 (hpre_2 ▸ ⟨hpre_8, hpre_9⟩)
    rfl (by rw [length_at, hrn, hin])
  have hmid := mid_okW env p i L hp s hpre_3 (by omega) hpre_27 hpre_28 hpre_10 hpre_11
    (hpre_2 ▸ ⟨hpre_12, hpre_13⟩) hr60 hi60 hrn hin hpre_5 hrl hil hsrc hfin
    (loopW env p i L hp hL hnB hnS hnR hbm hsp hrd hpre_3 hpre_27 hpre_28 (by omega) (by rw [hrn, hin]) hrl hil hfin)
  have hX : True → _ := fun _ => And.intro hrw (And.intro hiw (And.intro hrl hil))
  clear hfin hrw hiw hvr hvi hrl hil fr fi hlr hli hpre_26
  rv_symT hp stop [62] with [hL, (by omega : env.stackLimit.toNat + 128 ≤ top.toNat)] using [hac, hhe]
  all_goals
    have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
    obtain ⟨hrw, hiw, hrl, hil⟩ := hX trivial
    have hpr := words_pro (v1 := ret) (v2 := regs .x8) (v3 := regs .x9) (v4 := regs .x18) (v5 := regs .x19)
      (v6 := regs .x20) (v7 := regs .x21) (v8 := regs .x22) (v9 := regs .x23) (v10 := regs .x24) (v11 := regs .x25)
      (v12 := regs .x26) hlim hrw (by simp only [kWords, List.length_map]; omega)
    have hpi := words_pro (v1 := ret) (v2 := regs .x8) (v3 := regs .x9) (v4 := regs .x18) (v5 := regs .x19)
      (v6 := regs .x20) (v7 := regs .x21) (v8 := regs .x22) (v9 := regs .x23) (v10 := regs .x24) (v11 := regs .x25)
      (v12 := regs .x26) hlim hiw (by simp only [kWords, List.length_map]; omega)
  · refine hmid _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, hpr.1, hpi.1⟩
    all_goals rv_closeT
    exact .inl rfl
  · rw [shl3 (by omega)]; omega
  · refine hmid _ _ ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_,
      words_call hpr.1 keep1_2 (by rw [hpr.2]; simp only [kWords, List.length_map]; omega),
      words_call hpi.1 keep1_2 (by rw [hpi.2]; simp only [kWords, List.length_map]; omega)⟩
    all_goals rv_closeT
    · refine .inr ⟨by have := hpre_28.next_ge; omega, ?_, hret1_17⟩
      unfold Env.Live
      rw [shl3 (by omega)] at hret1_18; omega
    · exact .inr hret1_16

/-- **`PostF` gives `AtPost`**: the vector fresh, its words `s.at x`'s, as long as the shorter of the two vectors
    the `Subspace` holds at the entry. -/
theorem post_of {env : Env} {s : Model.SubspaceRust} {regs : Reg → Word} {m : MachineState} {r' : Reg → Word}
    {m' : MachineState} (hpre : Spec.Whir.Subspace.AtPre env s regs m) (h : PostF env s regs m r' m') :
    Spec.Whir.Subspace.AtPost env s regs m r' m' := by
  obtain ⟨⟨⟨-, ⟨-, -, hb, hc⟩, hlc⟩, hlen, hfr⟩, hw⟩ := h
  obtain ⟨-, ⟨rp, rc, hvr, -⟩, ⟨ip, ic, hvi, -⟩⟩ := hpre
  have fr := (vec_fields hvr).2.1
  have fi := (vec_fields hvi).2.1
  simp only [Layouts.Subspace.roots, Layouts.Subspace.inverses, Layouts.Vec.len, Nat.reduceAdd] at fr fi
  have hrn : (m.getMem (regs .x11 + 16#64)).toNat = s.roots.length := by
    rw [fr]; have := hvr.elems.1; simp only [kWords, List.length_map] at this ⊢; rw [BitVec.toNat_ofNat]; omega
  have hin : (m.getMem (regs .x11 + 40#64)).toNat = s.inverses.length := by
    rw [fi]; have := hvi.elems.1; simp only [kWords, List.length_map] at this ⊢; rw [BitVec.toNat_ofNat]; omega
  have hwl : (kWords (s.at (BF64.ofBitVec (regs .x12)))).length = (vecLen m' (regs .x10)).toNat := by
    rw [hlen, hrn, hin]; simp [kWords, Model.SubspaceRust.at, length_at]
  simp only [rvCapAt, rvPtrAt, vecCap, vecPtr, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr, Layouts.Vec.cap,
    Layouts.Vec.ptr] at hb hc hlc hfr hw
  refine ⟨_, (m'.getMem (regs .x10 + 0#64)).toNat, ⟨rfl, by simp [vecCap], ?_, ?_, by omega, hw⟩, ?_⟩
  · rw [hwl]; simp
  · rw [hwl]; exact hlc
  · by_cases h0 : (m'.getMem (regs .x10 + 0#64)).toNat = 0
    · exact .inl h0
    · obtain ⟨-, hl, -⟩ := hb.resolve_left h0
      have h1 := hfr.resolve_left fun e => h0 (by rw [e]; rfl)
      unfold Env.Live at hl
      simp only [Env.Fresh, vecPtr, Layouts.Vec.ptr, Layouts.K.byteSize]
      omega

/-- The precondition: `SubspaceAtT.PreT` and `Subspace.AtPre`. -/
def PreF (env : Env) (s : Model.SubspaceRust) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Spec.Whir.Subspace.AtPre env s regs m

/-- **`Subspace::at`'s functional total contract.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ s, HoldsT env p i need (PreF env s) (Spec.Whir.Subspace.AtPost env s) (SretOut Layouts.Vec.byteSize)
    (Stop := AbortStop)

/-- **`Subspace::at`'s windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ s, HoldsW env p i need (PreF env s) (Spec.Whir.Subspace.AtPost env s) (SretOut Layouts.Vec.byteSize)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun s => (h s).holds_abort_code

/-- **`Subspace::at` computes `Model.SubspaceRust.at`** into a fresh vector, or ends the run with `a0 = 2`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needS needR needA needH : Nat} (hnB : 128 + needB ≤ need) (hnS : 128 + needS ≤ need)
    (hnR : 128 + needR ≤ need) (hnA : 128 + needA ≤ need) (hnH : 128 + needH ≤ need)
    (hbm : Field.BaseMulT.specT env p L.baseMul.idx needB) (hsp : Field.SpreadT.specT env p L.spread.idx needS)
    (hrd : Field.ReduceT.specT env p L.reduce.idx needR) (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Aborts env p L.handleError.idx needH) : FnT env p i need := fun s =>
  Isa.TContract.mono (total_raw env p i L hp hL hnB hnS hnR hnA hnH hbm hsp hrd hal hhe s)
    (fun _ _ _ _ ⟨⟨h1, h2, h3, h4, hP, h5⟩, hw⟩ => ⟨⟨h1, h2, h3, h4, ⟨hP.1, extraS.mpr hP.2⟩, h5⟩, hw⟩)
    (fun _ _ _ _ _ _ ⟨⟨_, _, _, _, hP, _⟩, _⟩ ⟨⟨ha, hf, hs, hq⟩, hc⟩ => ⟨⟨ha, hf, hs, post_of hP.2 hq⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

end Rv64mc.Proof.Whir.SubspaceAtW

/-- info: 'Rv64mc.Proof.Whir.SubspaceAtW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.SubspaceAtW.total
