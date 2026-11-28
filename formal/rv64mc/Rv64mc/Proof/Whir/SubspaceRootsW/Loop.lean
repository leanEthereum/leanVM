/-
  Rv64mc.Proof.Whir.SubspaceRootsW.Loop

  `subspace_roots`' passes with values. The passes' head (`outerW`) reads the last root into `x21` (`last_word`);
  the layer's loop (`innerW`) replaces word `t` by `base_mul(root, v) ^ reduce(spread(v))`, its image under the
  pass's step (`SubspaceAtW.step_bits`, `inner_set`), through the callees' total contracts, whose postconditions
  are the values; `roots` is kept apart from the layer (`inner_vals`).

  ## Main results

  * `keep3`, `inner_vals`, `innerW`, `stk3`, `outerW`
-/

import Rv64mc.Proof.Whir.SubspaceRootsW.Inv
import Rv64mc.Proof.Field.U128

namespace Rv64mc.Proof.Whir.SubspaceRootsW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Whir LeanVM.Parameters
open Rv64mc.Proof.Whir.SubspaceRootsT
open Rv64mc.Proof.Whir.VecWordT (shl3)
open Rv64mc.Proof.Whir.NovelBasisW (kWords_length kWords_append)
open Rv64mc.Gen.Verifier.Whir.SubspaceRoots (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **Three callees writing nothing of the caller's** keep what is live before them. -/
theorem keep3 {env : Env} {t1 t2 t3 a : Word} {n : Nat} {M m1 m2 m3 : MachineState}
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (hl : env.Live M a n)
    (h1 : env.Frame t1 (fun _ => False) M m1) (h2 : env.Frame t2 (fun _ => False) m1 m2)
    (h3 : env.Frame t3 (fun _ => False) m2 m3) : Keeps M m3 a n :=
  ((h1.keeps_live hnx hl fun _ _ h => h).trans (h2.keeps_live h1.2.1 (hl.frame h1) fun _ _ h => h)).trans
    (h3.keeps_live h2.2.1 ((hl.frame h1).frame h2) fun _ _ h => h)

/-- **The values across a word of the layer's loop**: three callees keeping what is live (`m3`), then word `t` of
    the layer replaced by `v`: `roots` and `Sep` kept, the layer's word set. -/
theorem inner_vals {env : Env} {top lp a v : Word} {m M m3 : MachineState} {rs : List K} {ws : List Word}
    {n t : Nat} (hlim : env.stackLimit.toNat + 192 ≤ top.toNat) (hB : RV env m top M) (hR : Rts top rs M)
    (hS : Sep top lp n M) (hLay : Lay env m n lp M)
    (hW : WordsAt M lp ws) (hwl : ws.length ≤ n) (ht : t < ws.length) (ha : a.toNat = lp.toNat + 8 * t)
    (hk : ∀ b n, env.Live M b n → Keeps M m3 b n)
    (hrd : ∀ c : Word, top.toNat - 192 ≤ (top + c).toNat → (m3.setMem a v).getMem (top + c) = M.getMem (top + c)) :
    Rts top rs (m3.setMem a v) ∧ Sep top lp n (m3.setMem a v) ∧ WordsAt (m3.setMem a v) lp (ws.set t v) := by
  have hlay := env.layout
  have hrv := rts_live hR hB
  obtain ⟨hl1, hl2, hl3, hl4⟩ := hLay
  unfold Sep at hS
  have h144 := hrd 18446744073709551472#64 (by tn)
  have h152 := hrd 18446744073709551464#64 (by tn)
  have h136 := hrd 18446744073709551480#64 (by tn)
  have kr := hk _ _ (show env.Live M (M.getMem (top + 18446744073709551472#64)) (8 * rs.length) by
    unfold Env.Live; omega)
  have kl := hk lp (8 * ws.length) (by unfold Env.Live; omega)
  refine ⟨Rts.keep hR h144 h136 (kr.trans (Keeps.setMem fun hb => ?_)), Sep.keep (by unfold Sep; exact hS) h152 h144,
    Runtime.WBufW.store (hW.keep kl) ht v ha⟩
  unfold InRange at hb
  omega

set_option rv_sym.heap true in
/-- **The layer's loop with values**, from its head: word `t = k - j` of the layer replaced by its image under the
    pass's step (`spread`, `reduce`, `base_mul`), then back to the head or on to `rem`. -/
theorem innerW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needS needR : Nat} (hnB : 192 + needB ≤ need) (hnS : 192 + needS ≤ need)
    (hnR : 192 + needR ≤ need) (hbm : Field.BaseMulT.specT env p L.baseMul.idx needB)
    (hsp : Field.SpreadT.specT env p L.spread.idx needS) (hrd : Field.ReduceT.specT env p L.reduce.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    {lp : Word} {k : Nat}
    (hrem : ∀ R M, RInvW env ret top regs m lp k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 240, ret, top⟩ :: rest, R, M⟩) :
    ∀ j R M, IInvW env ret top regs m lp k j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 208, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (IInvW env ret top regs m lp k) fun j R M hIW ih => ?_
  obtain ⟨hI, rs, ly, hR, hS, hlk', he, h21, hLy⟩ := hIW
  have hlay := env.layout
  obtain ⟨⟨-, -, -, -, h26, h27, h8, hlk, hk1, h456, h448, h440, h432, h424, hn63, hLay, hM, hB⟩, h9, h19, hj1,
    hjk⟩ := id hI
  obtain ⟨hl1, hl2, hl3, hl4⟩ := id hLay
  have hnM := hM.1.2.1
  have hlim : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
  have hkn : k ≤ (regs .x11).toNat := by have := hB.1; omega
  have hwl : (kWords ((ly.take (k - j)).map (SubspaceAtW.step (rs.getLastD 0)) ++ ly.drop (k - j))).length = k := by
    simp only [kWords_length, List.length_append, List.length_map, List.length_take, List.length_drop]; omega
  have hkj : k - j < ly.length := by omega
  have hv : M.getMem (R .x9) = (ly[k - j]'hkj).toBitVec := by
    rw [Runtime.WBufW.get hLy (k := k - j) (by omega) (by omega)]
    exact inner_get _ ly (k - j) (by omega)
  have hX : True → _ := fun _ => And.intro hR (And.intro hS (And.intro hlk' (And.intro he (And.intro h21
    (And.intro hLy (And.intro hv hwl))))))
  clear hR hS he h21 hLy hv hwl
  rv_introT hI
  rv_symT hp stop [208, 240] with [hL, hlim] using [hbm, hsp, hrd]
  all_goals
    obtain ⟨hM1, hB1, hL1, rd1⟩ := call_ok hlim hM hB hLay hret1_14 keep1_1 hret1_18 hret1_15
    obtain ⟨hM2, hB2, hL2, rd2⟩ := call_ok hlim hM1 hB1 hL1 hret2_14 keep2_1 hret2_17 hret2_15
    obtain ⟨hM3, hB3, hL3, rd3⟩ := call_ok hlim hM2 hB2 hL2 hret3_14 keep3_1 hret3_17 hret3_15
    have hL3' := hL3.2.2.1
    have hM4 := fun v => hM3.fresh (a := R .x9) (v := v) hlim (by omega) (by omega)
    have rd4 : ∀ v, ∀ c : Word, ∀ q, c.toNat + q = 2 ^ 64 → q ≤ 192 →
        (m3.setMem (R .x9) v).getMem (top + c) = M.getMem (top + c) := fun v c q hc' hq => by
      have e : (top + c).toNat = top.toNat - q := by rw [BitVec.toNat_add]; omega
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by have := hM3.1.2.1; omega)), rd3 c (by omega),
        rd2 c (by omega), rd1 c (by omega)]
    have hB4 := fun v => hB3.keep (X := m3.setMem (R .x9) v) (by rw [(hM4 v).2]) (by omega) fun a h1 h2 =>
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by have := hM3.1.2.1; omega))
    have hL4 := fun v => hL3.mono (X := m3.setMem (R .x9) v) (by rw [(hM4 v).2])
    obtain ⟨hR, hS, hlk', he, h21, hLy, hv, hwl⟩ := hX trivial
    have hV := fun v => inner_vals (a := R .x9) (v := v) (t := k - j) hlim hB hR hS hLay hLy (by omega)
      (by omega) (by omega) (fun b n hl => keep3 hnM hl hret1_14 hret2_14 hret3_14)
      fun c h => by
        rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by have := hM3.1.2.1; omega)), rd3 c h, rd2 c h,
          rd1 c h]
    have hval : Model.baseMul (R .x21) (M.getMem (R .x9)) ^^^ Model.reduce
        (Spec.Field.hi128 (Model.spread (M.getMem (R .x9))) ++ Spec.Field.lo128 (Model.spread (M.getMem (R .x9)))) =
        (SubspaceAtW.step (rs.getLastD 0) (ly[k - j]'hkj)).toBitVec := by
      rw [Spec.Field.append_hi_lo, h21, hv, SubspaceAtW.step_bits]
    clear hX
  -- back to the head
  · have hj2 : 2 ≤ j := by
      refine Nat.le_of_not_lt fun h => hc (BitVec.eq_of_toNat_eq ?_)
      rw [toNat_add_ofNat (by omega)]; omega
    obtain ⟨hR4, hS4, hW4⟩ := hV _
    refine ih (j - 1) _ _ (by omega) ⟨⟨⟨rfl, rfl, rfl, ?_, h26, h27, ?_, ?_, hk1, ?_, ?_, ?_, ?_, ?_, hn63, hL4 _,
      (hM4 _).1, hB4 _⟩, ?_, h19, by omega, by omega⟩, rs, ly, hR4, hS4, hlk', he, h21, ?_⟩
    all_goals try simp only [Tactic.rf]
    · rw [rd4 _ 18446744073709551480#64 136 rfl (by omega)]
    · rw [rd4 _ 18446744073709551480#64 136 rfl (by omega)]; exact h8
    · rw [rd4 _ 18446744073709551480#64 136 rfl (by omega)]; exact hlk
    · rw [rd4 _ 18446744073709551456#64 160 rfl (by omega), rd4 _ 18446744073709551472#64 144 rfl (by omega)]
      exact h456
    · rw [rd4 _ 18446744073709551448#64 168 rfl (by omega)]; exact h448
    · rw [rd4 _ 18446744073709551440#64 176 rfl (by omega)]; exact h440
    · rw [rd4 _ 18446744073709551432#64 184 rfl (by omega)]; exact h432
    · rw [rd4 _ 18446744073709551424#64 192 rfl (by omega)]; exact h424
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [hval, show k - (j - 1) = k - j + 1 by omega]
      rw [hval, inner_set _ ly (k - j) hkj] at hW4
      exact hW4
  -- the layer's last word: on to `rem`
  · have hj : j = 1 := by
      have := congrArg BitVec.toNat hc; rw [toNat_add_ofNat (by omega)] at this; omega
    obtain ⟨hR4, hS4, hW4⟩ := hV _
    refine hrem _ _ ⟨⟨rfl, rfl, rfl, ?_, h26, h27, ?_, ?_, hk1, ?_, ?_, ?_, ?_, ?_, hn63, hL4 _, (hM4 _).1, hB4 _⟩,
      rs, ly, hR4, hS4, hlk', he, ?_⟩
    all_goals try simp only [Tactic.rf]
    · rw [rd4 _ 18446744073709551480#64 136 rfl (by omega)]
    · rw [rd4 _ 18446744073709551480#64 136 rfl (by omega)]; exact h8
    · rw [rd4 _ 18446744073709551480#64 136 rfl (by omega)]; exact hlk
    · rw [rd4 _ 18446744073709551456#64 160 rfl (by omega), rd4 _ 18446744073709551472#64 144 rfl (by omega)]
      exact h456
    · rw [rd4 _ 18446744073709551448#64 168 rfl (by omega)]; exact h448
    · rw [rd4 _ 18446744073709551440#64 176 rfl (by omega)]; exact h440
    · rw [rd4 _ 18446744073709551432#64 184 rfl (by omega)]; exact h432
    · rw [rd4 _ 18446744073709551424#64 192 rfl (by omega)]; exact h424
    · rw [hval]
      rw [hval, inner_set _ ly (k - j) hkj, show k - j + 1 = ly.length by omega, inner_all] at hW4
      exact hW4

/-- **Three stores into the frame** keep a buffer below the heap's end. -/
theorem stk3 {env : Env} {top a v1 v2 v3 : Word} {ws : List Word} {M : MachineState}
    (hlim : env.stackLimit.toNat + 192 ≤ top.toNat) (h : WordsAt M a ws)
    (hb : a.toNat + 8 * ws.length ≤ env.heapEnd.toNat) :
    WordsAt (((M.setMem (top + 18446744073709551456#64) v1).setMem (top + 18446744073709551448#64)
      v2).setMem (top + 18446744073709551440#64) v3) a ws := by
  have hlay := env.layout
  exact words_store (words_store (words_store h (.inr (by tn))) (.inr (by tn))) (.inr (by tn))

set_option rv_sym.heap true in
/-- **The passes with values**, from their head: the last root read into `x21`, the passes' count and the layer's
    size saved, then the layer's loop with no word rewritten. -/
theorem outerW (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 192 ≤ need) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) {lp : Word}
    (hin : ∀ k, (∀ R M, 2 ≤ k → OInvW env ret top regs m lp (k - 1) R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 184, ret, top⟩ :: rest, R, M⟩) →
      ∀ j R M, IInvW env ret top regs m lp k j R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 208, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, OInvW env ret top regs m lp k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 184, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (OInvW env ret top regs m lp) fun k R M hIW ih => ?_
  obtain ⟨hI, rs, ly, hR, hS, hLy, hlk', he⟩ := hIW
  have hlay := env.layout
  obtain ⟨-, -, -, -, -, h26, h27, h12, hlk, hk1, h432, h424, hn63, hLay, hM, hB⟩ := id hI
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := id hB
  obtain ⟨hl1, hl2, hl3, hl4⟩ := id hLay
  have hnM := hM.1.2.1
  have hlim : env.stackLimit.toNat + 192 ≤ top.toNat := by omega
  have hs3 : (M.getMem (top + 18446744073709551480#64) <<< 3).toNat =
      8 * (M.getMem (top + 18446744073709551480#64)).toNat := shl3 (by omega)
  have hA : (M.getMem (top + 18446744073709551472#64) + M.getMem (top + 18446744073709551480#64) <<< 3 +
      18446744073709551608#64).toNat = (M.getMem (top + 18446744073709551472#64)).toNat +
        8 * (M.getMem (top + 18446744073709551480#64)).toNat - 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hs3, BitVec.toNat_ofNat]; omega
  have hrl := hR.2
  have hroot : M.getMem (M.getMem (top + 18446744073709551472#64) + M.getMem (top + 18446744073709551480#64) <<< 3 +
      18446744073709551608#64) = (rs.getLastD 0).toBitVec := by
    rw [Runtime.WBufW.get hR.1 (k := rs.length - 1) (by rw [kWords_length]; omega) (by rw [hA]; omega)]
    exact last_word rs (by omega)
  have hrv := rts_live hR hB
  have hX : True → _ := fun _ => And.intro hR (And.intro hS (And.intro hLy (And.intro he hroot)))
  clear hR hS hLy he hroot
  rv_introT hI
  rv_symT hp stop [208, 326] with [hlim]
  -- `remove(0)` of an empty layer: never
  · exfalso; have h0 := congrArg BitVec.toNat hc; rw [BitVec.toNat_ofNat] at h0; omega
  · obtain ⟨hM1, hB1, hn1, rd⟩ := slots3 (v1 := M.getMem (top + 18446744073709551472#64)) (v2 := R .x12 + 1#64)
      (v3 := R .x26 <<< 3) hlim hM hB
    have hkn : k ≤ (regs .x11).toNat := by omega
    obtain ⟨hR, hS, hLy, he, hroot⟩ := hX trivial
    have hR1 := Rts.keep (X := ((M.setMem (top + 18446744073709551456#64)
      (M.getMem (top + 18446744073709551472#64))).setMem (top + 18446744073709551448#64) (R .x12 + 1#64)).setMem
      (top + 18446744073709551440#64) (R .x26 <<< 3)) hR
      (rd _ (by decide) (by decide) (by decide)) (rd _ (by decide) (by decide) (by decide)) fun b hb => by
        unfold InRange at hb
        have e1 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := by tn
        have e2 : (top + 18446744073709551448#64).toNat = top.toNat - 168 := by tn
        have e3 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := by tn
        rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
          MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    have hS1 := Sep.keep (X := ((M.setMem (top + 18446744073709551456#64)
      (M.getMem (top + 18446744073709551472#64))).setMem (top + 18446744073709551448#64) (R .x12 + 1#64)).setMem
      (top + 18446744073709551440#64) (R .x26 <<< 3)) hS
      (rd _ (by decide) (by decide) (by decide)) (rd _ (by decide) (by decide) (by decide))
    have hLy1 := stk3 (v1 := M.getMem (top + 18446744073709551472#64)) (v2 := R .x12 + 1#64) (v3 := R .x26 <<< 3)
      hlim hLy (by rw [kWords_length]; omega)
    refine hin k (fun R' M' h2 h' => ih (k - 1) R' M' (by omega) h') k _ _ ⟨⟨⟨rfl, rfl, rfl, ?_, h26, h27, ?_, ?_,
      hk1, ?_, ?_, ?_, ?_, ?_, hn63, hLay.mono (by rw [hn1]), hM1, hB1⟩, ?_, ?_, hk1, Nat.le_refl _⟩,
      rs, ly, hR1, hS1, hlk', he, ?_, ?_⟩
    all_goals try simp only [Tactic.rf]
    · rw [rd _ (by decide) (by decide) (by decide)]
    · rw [rd _ (by decide) (by decide) (by decide)]; exact hs3
    · rw [rd _ (by decide) (by decide) (by decide)]; exact hlk
    · rw [rd 18446744073709551472#64 (by decide) (by decide) (by decide),
        MachineState.getMem_setMem_ne (ne_off (by decide)), MachineState.getMem_setMem_ne (ne_off (by decide)),
        MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne (ne_off (by decide)), MachineState.getMem_setMem_eq,
        toNat_add_ofNat (by omega)]
      omega
    · rw [MachineState.getMem_setMem_eq, shl3 (by omega), h26]
    · rw [rd _ (by decide) (by decide) (by decide)]; exact h432
    · rw [rd _ (by decide) (by decide) (by decide)]; exact h424
    · rw [BitVec.toNat_add, h27]; omega
    · exact hroot
    · rw [Nat.sub_self, List.take_zero, List.drop_zero, List.map_nil, List.nil_append]; exact hLy1

end Rv64mc.Proof.Whir.SubspaceRootsW
