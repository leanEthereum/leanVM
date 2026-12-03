/-
  Rv64mcFaithful.ProofF.Bytecode.Evaluate.Member

  **`Bytecode::evaluate`'s member loop** (labels 649 to 670, 183 to 648, 720 to 723): one member's positions summed
  against the low table (`pos_step`, `pos_loop`: the bounds check, the panic where a position is past the table,
  `EvaluateFail`), its product (`prod_cont`, through `Prod.prod_step`), and the loop over a block's members
  (`mem_step`, `mem_loop`) to the weight (label 96).

  ## Main results

  * `pos_step`, `pos_loop`, `prod_cont`, `mem_step`, `mem_loop`
-/

import Rv64mcFaithful.ProofF.Bytecode.Evaluate.Cuts
import Rv64mcFaithful.ProofF.Bytecode.Evaluate.Prod
import Rv64mcFaithful.ProofF.BytecodeNew.Group.GDefs

namespace Rv64mc.ProofF.Bytecode.Evaluate

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.Evaluate (Link tmpl)

theorem zext_shl4 (h : BitVec 16) : h.zeroExtend 64 <<< 4 = BitVec.ofNat 64 (16 * h.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_setWidth, Nat.shiftLeft_eq]
  have := h.isLt
  rw [Nat.mod_eq_of_lt (by omega : h.toNat < 2 ^ 64)]; omega

theorem zext_lt {h : BitVec 16} {n : Nat} (hn : n < 2 ^ 64) :
    h.zeroExtend 64 < BitVec.ofNat 64 n ↔ h.toNat < n := by
  rw [BitVec.lt_def, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (by have := h.isLt; omega)]

set_option rv_sym.heap true in
theorem pos_step {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {M1 : MachineState} {bc : Model.BytecodeRust} {pt : List E} {c : Cs}
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {needB : Nat}
    (hB : AbortsH env p L.panicBoundsCheck.idx needB) (hW : WindowsH env top M1)
    (hroom : env.stackLimit.toNat + 0x1d0 + needB ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hstop : StopE p Q bc pt) (hD : Dt env top M1 bc pt c) {M : MachineState} (hfr : Fr env top M1 M)
    {a : Word} {mb : BitVec 64 × List (BitVec 16)} (hmD : MemD env top M1 a mb)
    (hF : ∀ n (h : n < mb.2.length), 2 ^ lowLog pt.length ≤ mb.2[n].toNat → EvaluateFail bc pt)
    {n : Nat} (hn : n < mb.2.length) {r : Reg → Word}
    (h2 : r .x2 = top + 18446744073709551152#64)
    (h14 : r .x14 = M1.getMem (a + 16#64) + BitVec.ofNat 64 (2 * n))
    (h13 : r .x13 = BitVec.ofNat 64 (mb.2.length - n))
    (h15 : r .x15 = (Model.limbs (psum (lw pt) mb.2 n)).1) (h5 : r .x5 = (Model.limbs (psum (lw pt) mb.2 n)).2)
    (h12 : r .x12 = c.lptr) (h11 : r .x11 = c.llen)
    (hgo : ∀ n' (h : n' < mb.2.length), n' < n → mb.2[n'].toNat < 2 ^ lowLog pt.length)
    (hnx : ∀ r', r' .x2 = top + 18446744073709551152#64 →
      r' .x14 = M1.getMem (a + 16#64) + BitVec.ofNat 64 (2 * (n + 1)) →
      r' .x13 = BitVec.ofNat 64 (mb.2.length - (n + 1)) →
      r' .x15 = (Model.limbs (psum (lw pt) mb.2 (n + 1))).1 → r' .x5 = (Model.limbs (psum (lw pt) mb.2 (n + 1))).2 →
      r' .x12 = c.lptr → r' .x11 = c.llen → r' .x17 = r .x17 → r' .x6 = r .x6 →
      (∀ n' (h : n' < mb.2.length), n' < n + 1 → mb.2[n'].toNat < 2 ^ lowLog pt.length) →
      n + 1 < mb.2.length → At p i Q ret top rest 1318 r' M)
    (hex : ∀ r', r' .x2 = top + 18446744073709551152#64 →
      r' .x15 = (Model.limbs (psum (lw pt) mb.2 mb.2.length)).1 →
      r' .x5 = (Model.limbs (psum (lw pt) mb.2 mb.2.length)).2 → r' .x17 = r .x17 → r' .x6 = r .x6 →
      (∀ n' (h : n' < mb.2.length), mb.2[n'].toNat < 2 ^ lowLog pt.length) → At p i Q ret top rest 370 r' M) :
    At p i Q ret top rest 1318 r M := by
  obtain ⟨hfr1, hst, hcode⟩ := hfr
  have hWM : WindowsH env top M := hW.after hcode
  obtain ⟨-, -, -, hml, hps⟩ := hmD
  obtain ⟨hw2, ha2, hnf, hv⟩ := hps n hn
  have hh : M.getHalfword (M1.getMem (a + 16#64) + BitVec.ofNat 64 (2 * n)) = mb.2[n] := by
    rw [BytecodeNew.Grp.getHalfword_keep hfr1 hnf, hv]
  have hs := hD.size
  have hlw := lw_length pt hs.1
  have hll : 2 ^ lowLog pt.length < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by unfold lowLog Model.blockLog; omega)
  have hR := And.intro h2 (And.intro h14 (And.intro h13 (And.intro h12 h11)))
  unfold At
  rv_introT hR
  rv_symTH hp stop [1318, 370] with [hL] using [hB]
  · exact hw2
  · exact fun fr st r' m' hx hacc => hstop fr st r' m' ⟨hx, hF n hn (by
      rw [hh, hD.llen] at hc
      exact Nat.le_of_not_lt ((zext_lt hll).not.1 (BitVec.not_lt.2 hc)))⟩ hacc
  all_goals
    have hc1 : BitVec.zeroExtend 64 (M.getHalfword (M1.getMem (a + 16#64) + BitVec.ofNat 64 (2 * n))) < c.llen := by
      assumption
    rw [hh, hD.llen, zext_lt hll] at hc1
    have hk : mb.2[n].toNat < (lw pt).length := by rw [hlw]; exact hc1
    obtain ⟨⟨r0, e0⟩, ⟨r1, e1⟩⟩ := hD.low _ hk
    simp only [hh, zext_shl4] at *
  · exact r0.1
  · exact r0.2.1
  · exact r1.1
  · exact r1.2.1
  all_goals
    have v0 : M.getMem (c.lptr + BitVec.ofNat 64 (16 * mb.2[n].toNat)) = (Model.limbs (lw pt)[mb.2[n].toNat]).1 :=
      (hfr1 _ r0.2.2).trans e0
    have v1 : M.getMem (c.lptr + BitVec.ofNat 64 (16 * mb.2[n].toNat) + 8#64) =
        (Model.limbs (lw pt)[mb.2[n].toNat]).2 := (hfr1 _ r1.2.2).trans e1
    have ps1 : Model.limbs (psum (lw pt) mb.2 (n + 1)) =
        ((Model.limbs (psum (lw pt) mb.2 n)).1 ^^^ (Model.limbs (lw pt)[mb.2[n].toNat]).1,
          (Model.limbs (psum (lw pt) mb.2 n)).2 ^^^ (Model.limbs (lw pt)[mb.2[n].toNat]).2) := by
      rw [psum_succ _ hn, limbs_add, getD_lt hk]
    have hgo' : ∀ n' (h : n' < mb.2.length), n' < n + 1 → mb.2[n'].toNat < 2 ^ lowLog pt.length := by
      intro n' h h'
      rcases Nat.lt_succ_iff_lt_or_eq.1 h' with h'' | rfl
      · exact hgo n' h h''
      · exact hc1
  · have hlen : BitVec.ofNat 64 (mb.2.length - n) + 18446744073709551615#64 =
        BitVec.ofNat 64 (mb.2.length - (n + 1)) := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have hn1 : n + 1 < mb.2.length := by
      rw [hlen] at hc
      by_contra hz; apply hc; rw [show mb.2.length - (n + 1) = 0 by omega]
    refine hnx _ rfl (ptr_succ _ 2 n) hlen ?_ ?_ rfl rfl rfl rfl hgo' hn1
    · show _ ^^^ _ = _; rw [ps1, v0, h15, BitVec.xor_comm]
    · show _ ^^^ _ = _; rw [ps1, v1, h5, BitVec.xor_comm]
  · have hn1 : n + 1 = mb.2.length := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_add] at this; simp only [BitVec.toNat_ofNat] at this; omega
    refine hex _ rfl ?_ ?_ rfl rfl fun n' h => hgo' n' h (by omega)
    · show _ ^^^ _ = _; rw [← hn1, ps1, v0, h15, BitVec.xor_comm]
    · show _ ^^^ _ = _; rw [← hn1, ps1, v1, h5, BitVec.xor_comm]

theorem pos_loop {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {M1 : MachineState} {bc : Model.BytecodeRust} {pt : List E} {c : Cs}
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {needB : Nat}
    (hB : AbortsH env p L.panicBoundsCheck.idx needB) (hW : WindowsH env top M1)
    (hroom : env.stackLimit.toNat + 0x1d0 + needB ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hstop : StopE p Q bc pt) (hD : Dt env top M1 bc pt c) {M : MachineState} (hfr : Fr env top M1 M)
    {a am v : Word} {mb : BitVec 64 × List (BitVec 16)} (hmD : MemD env top M1 a mb)
    (hF : ∀ n (h : n < mb.2.length), 2 ^ lowLog pt.length ≤ mb.2[n].toNat → EvaluateFail bc pt)
    (hex : ∀ r', r' .x2 = top + 18446744073709551152#64 →
      r' .x15 = (Model.limbs (psum (lw pt) mb.2 mb.2.length)).1 →
      r' .x5 = (Model.limbs (psum (lw pt) mb.2 mb.2.length)).2 → r' .x17 = am → r' .x6 = v →
      (∀ n' (h : n' < mb.2.length), mb.2[n'].toNat < 2 ^ lowLog pt.length) → At p i Q ret top rest 370 r' M) :
    ∀ (d n : Nat) (r : Reg → Word), mb.2.length - n = d → n < mb.2.length →
      r .x2 = top + 18446744073709551152#64 → r .x14 = M1.getMem (a + 16#64) + BitVec.ofNat 64 (2 * n) →
      r .x13 = BitVec.ofNat 64 (mb.2.length - n) →
      r .x15 = (Model.limbs (psum (lw pt) mb.2 n)).1 → r .x5 = (Model.limbs (psum (lw pt) mb.2 n)).2 →
      r .x12 = c.lptr → r .x11 = c.llen → r .x17 = am → r .x6 = v →
      (∀ n' (h : n' < mb.2.length), n' < n → mb.2[n'].toNat < 2 ^ lowLog pt.length) →
      At p i Q ret top rest 1318 r M
  | 0, _, _, hd, hn, _, _, _, _, _, _, _, _, _, _ => absurd hn (by omega)
  | d + 1, n, r, hd, hn, h2, h14, h13, h15, h5, h12, h11, h17, h6, hgo =>
    pos_step hp hL hB hW hroom h16 hstop hD hfr hmD hF hn h2 h14 h13 h15 h5 h12 h11 hgo
      (fun r' e2 e14 e13 e15 e5 e12 e11 e17 e6 hg' hn' =>
        pos_loop hp hL hB hW hroom h16 hstop hD hfr hmD hF hex d (n + 1) r' (by omega) hn' e2 e14 e13 e15 e5 e12
          e11 (e17.trans h17) (e6.trans h6) hg')
      (fun r' e2 e15 e5 e17 e6 hg' => hex r' e2 e15 e5 (e17.trans h17) (e6.trans h6) hg')

theorem shl5_ofNat {n : Nat} (h : n < 2 ^ 58) : BitVec.ofNat 64 n <<< 5 = BitVec.ofNat 64 (32 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]; omega

theorem prod_cont {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {M1 : MachineState} {bc : Model.BytecodeRust} {pt : List E} {c : Cs}
    (hp : p[i]? = some (tmpl L)) (hW : WindowsH env top M1)
    (hroom : env.stackLimit.toNat + 0x1d0 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hD : Dt env top M1 bc pt c) {k j : Nat} (hk : k < nZ bc pt) (hj : j < (bc.blocks[k]'(lt_blocks hk)).length)
    {M : MachineState} (hA : Acc bc pt top k M) (hWt : Wt top ((hw pt)[k]'(lt_hw hk)) M)
    (h288 : M.getMem (top + 18446744073709551288#64) = BitVec.ofNat 64 (bc.blocks[k]'(lt_blocks hk)).length)
    (h280 : M.getMem (top + 18446744073709551280#64) = M1.getMem (c.bptr + BitVec.ofNat 64 (24 * k) + 8#64))
    (hBv : Bv top (bvJ (lw pt) (bc.blocks[k]'(lt_blocks hk)) j) M) (hg : GoodK bc pt k)
    (hgj : GoodJ pt (bc.blocks[k]'(lt_blocks hk)) j) (hC : Cst top c M) (hfr : Fr env top M1 M)
    (hn : ∀ r' M', HMb env top M1 bc pt c k (j + 1) hk r' M' → At p i Q ret top rest 1298 r' M')
    (hx : ∀ r' M', HW env top M1 bc pt c k hk r' M' → At p i Q ret top rest 192 r' M')
    {r : Reg → Word} (e2 : r .x2 = top + 18446744073709551152#64)
    (e15 : r .x15 = (Model.limbs (psum (lw pt) (bc.blocks[k]'(lt_blocks hk))[j].2
      (bc.blocks[k]'(lt_blocks hk))[j].2.length)).1)
    (e5 : r .x5 = (Model.limbs (psum (lw pt) (bc.blocks[k]'(lt_blocks hk))[j].2
      (bc.blocks[k]'(lt_blocks hk))[j].2.length)).2)
    (e17 : r .x17 = M1.getMem (c.bptr + BitVec.ofNat 64 (24 * k) + 8#64) + BitVec.ofNat 64 (32 * j))
    (e6 : r .x6 = BitVec.ofNat 64 j)
    (hgp : ∀ n' (h : n' < (bc.blocks[k]'(lt_blocks hk))[j].2.length),
      (bc.blocks[k]'(lt_blocks hk))[j].2[n'].toNat < 2 ^ lowLog pt.length) :
    At p i Q ret top rest 370 r M := by
  obtain ⟨-, -, hbl, hms⟩ := hD.blks k hk
  obtain ⟨⟨rw0, ew0⟩, -⟩ := hms j hj
  rw [← e17] at rw0 ew0
  refine prod_step hp hW hroom h16 e2 e15 e5 ((hfr.1 _ rw0.2.2).trans ew0) rw0 hC.2.2.2.2.2.2.2.2 hBv.1 hBv.2 hfr ?_
  intro r' M' f2 f6 f408 f400 hK hfr'
  have hbv : Bv top (bvJ (lw pt) (bc.blocks[k]'(lt_blocks hk)) (j + 1)) M' := by
    constructor
    · rw [bvJ_succ _ hj, limbs_add, limbs_mval]; exact f408
    · rw [bvJ_succ _ hj, limbs_add, limbs_mval]; exact f400
  have f6' : r' .x6 = BitVec.ofNat 64 (j + 1) := by rw [f6, e6, ofNat_succ]
  have hgj' := goodJ_succ hj hgj hgp
  refine ⟨fun heq => ?_, fun hne => ?_⟩
  · rw [f6', h288] at heq
    have hj1 : j + 1 = (bc.blocks[k]'(lt_blocks hk)).length := by
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at this
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    refine hx r' M' ⟨f2, hK.acc hA, hK.wt hWt, ?_, good_succ (lt_blocks hk) hg (hj1 ▸ hgj'), hK.cst hC, hfr'⟩
    rw [← bvJ_len, ← hj1]; exact hbv
  · rw [f6', h288] at hne
    have hj1 : j + 1 < (bc.blocks[k]'(lt_blocks hk)).length := by
      by_contra h'; exact hne (by rw [show j + 1 = (bc.blocks[k]'(lt_blocks hk)).length by omega])
    exact hn r' M' ⟨f2, f6', hj1, hK.acc hA, hK.wt hWt, hK.get.trans h288, hK.get.trans h280, hbv, hg, hgj',
      hK.cst hC, hfr'⟩

set_option rv_sym.heap true in
theorem mem_step {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {M1 : MachineState} {bc : Model.BytecodeRust} {pt : List E} {c : Cs}
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {needB : Nat}
    (hB : AbortsH env p L.panicBoundsCheck.idx needB) (hW : WindowsH env top M1)
    (hroom : env.stackLimit.toNat + 0x1d0 + needB ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hstop : StopE p Q bc pt) (hD : Dt env top M1 bc pt c) {k j : Nat} (hk : k < nZ bc pt)
    {r : Reg → Word} {M : MachineState} (hH : HMb env top M1 bc pt c k j hk r M)
    (hn : ∀ r' M', HMb env top M1 bc pt c k (j + 1) hk r' M' → At p i Q ret top rest 1298 r' M')
    (hx : ∀ r' M', HW env top M1 bc pt c k hk r' M' → At p i Q ret top rest 192 r' M') :
    At p i Q ret top rest 1298 r M := by
  obtain ⟨h2, h6, hj, hA, hWt, h288, h280, hBv, hg, hgj, hC, hfr⟩ := hH
  obtain ⟨-, -, hbl, hms⟩ := hD.blks k hk
  have hmD := hms j hj
  obtain ⟨⟨rw0, ew0⟩, rd16, ⟨rd24, e24⟩, hml, -⟩ := id hmD
  have hst := hfr.2.1
  have hWM : WindowsH env top M := hW.after hfr.2.2
  obtain ⟨-, -, c3, c4, -⟩ := id hC
  have eam : M.getMem (top + 18446744073709551280#64) + BitVec.ofNat 64 j <<< 5 =
      M1.getMem (c.bptr + BitVec.ofNat 64 (24 * k) + 8#64) + BitVec.ofNat 64 (32 * j) := by
    rw [h280, shl5_ofNat (by omega)]
  have e24' := (hfr.1 _ rd24.2.2).trans e24
  have e16' := hfr.1 _ rd16.2.2
  have hcont := fun r' => prod_cont hp hW (by omega) h16 hD hk hj hA hWt h288 h280 hBv hg hgj hC hfr hn hx
    (r := r')
  have hR := And.intro h2 h6
  unfold At
  rv_introT hR
  rv_symTH hp stop [1318, 370]
  all_goals simp only [eam] at *
  all_goals try (first | exact rd24.1 | exact rd16.1)
  · rv_symTH hp stop [370]
    rw [e24'] at hc
    have hz : (bc.blocks[k]'(lt_blocks hk))[j].2.length = 0 := by
      have := congrArg BitVec.toNat hc
      simp only [BitVec.toNat_ofNat] at this
      rwa [Nat.mod_eq_of_lt (by omega)] at this
    refine hcont _ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | rfl
      | (show (0#64 : Word) = _; rw [hz, psum_zero, Model.limbs_zero]; rfl)
      | (intro n' h; omega)
  · rw [e24'] at hc
    have hz : 0 < (bc.blocks[k]'(lt_blocks hk))[j].2.length := by
      rcases Nat.eq_zero_or_pos (bc.blocks[k]'(lt_blocks hk))[j].2.length with h | h
      · exact absurd (by rw [h]) hc
      · exact h
    refine pos_loop hp hL hB hW hroom h16 hstop hD hfr hmD
      (fun n' h hle => fail_of_pos hD.size hk (lt_blocks hk) hj h hle)
      (fun r' a b c d e f => hcont r' a b c d e f) _ 0 _ rfl hz ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (fun _ _ h => absurd h (by omega))
    all_goals simp only [Tactic.rf_get_x11, Tactic.rf_get_x12, Tactic.rf_get_x13, Tactic.rf_get_x14,
      Tactic.rf_get_x15, Tactic.rf_get_x5, Tactic.rf_get_x2, Tactic.rf_get_x17, Tactic.rf_get_x6]
    all_goals first
      | rfl
      | (rw [e16']; simp)
      | (rw [e24']; rfl)
      | simp only [c3, c4]

theorem mem_loop {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {M1 : MachineState} {bc : Model.BytecodeRust} {pt : List E} {c : Cs}
    (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {needB : Nat}
    (hB : AbortsH env p L.panicBoundsCheck.idx needB) (hW : WindowsH env top M1)
    (hroom : env.stackLimit.toNat + 0x1d0 + needB ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hstop : StopE p Q bc pt) (hD : Dt env top M1 bc pt c) {k : Nat} (hk : k < nZ bc pt)
    (hx : ∀ r' M', HW env top M1 bc pt c k hk r' M' → At p i Q ret top rest 192 r' M') :
    ∀ (d j : Nat) (r : Reg → Word) (M : MachineState), (bc.blocks[k]'(lt_blocks hk)).length - j = d →
      HMb env top M1 bc pt c k j hk r M → At p i Q ret top rest 1298 r M
  | 0, _, _, _, hd, hH => absurd hH.2.2.1 (by omega)
  | d + 1, j, r, M, hd, hH =>
    mem_step hp hL hB hW hroom h16 hstop hD hk hH
      (fun r' M' hH' => mem_loop hp hL hB hW hroom h16 hstop hD hk hx d (j + 1) r' M' (by omega) hH') hx

end Rv64mc.ProofF.Bytecode.Evaluate
