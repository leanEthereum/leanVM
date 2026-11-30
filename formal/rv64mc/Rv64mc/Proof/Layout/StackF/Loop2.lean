/-
  Rv64mc.Proof.Layout.StackF.Loop2

  `stack`'s second loop and its return with values (`StackF`): `StackT.loop2`'s and `StackT.fin`'s runs, carrying
  the blocks, the offsets and the log `stack_offsets` returned, and the result's block holding the offsets set so far
  (`accOf`); the return writes the vector's header and the log floored at `16` (`log_hi`, `log_lo`).

  ## Main definitions

  * `X2`

  ## Main results

  * `stack_length`, `log_hi`, `log_lo`, `vec_ok`, `finF`, `loop2F`
-/

import Rv64mc.Proof.Layout.StackFVals

namespace Rv64mc.Proof.Layout.StackF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Spec.Layout (UsizesAt ElemsAt)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.CloneT (ClonePostT)
open Rv64mc.Proof.Layout.StackT
open Rv64mc.Gen.Verifier.Layout.Stack (Link tmpl)

theorem stack_length (kappas : List Nat) : (Model.stackRust kappas).1.length = kappas.length := by
  rw [← acc_full, acc_length]

theorem log_hi {kappas : List Nat} (hc : 16#64 < BitVec.ofNat 64 (logOf kappas)) :
    BitVec.ofNat 64 (logOf kappas) = BitVec.ofNat 64 (Model.stackRust kappas).2 := by
  have := logOf_lt kappas
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this] at hc
  rw [stack_snd, Nat.max_eq_right (by omega)]

theorem log_lo {kappas : List Nat} (hc : BitVec.ofNat 64 (logOf kappas) ≤ 16#64) :
    16#64 = BitVec.ofNat 64 (Model.stackRust kappas).2 := by
  have := logOf_lt kappas
  rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this] at hc
  rw [stack_snd, Nat.max_eq_left (by omega)]

/-- **The result's vector** after the four stores at `sret`: the offsets' block `Z` of `n` elements. -/
theorem vec_ok {env : Env} {m M : MachineState} {top Z v : Word} {regs : Reg → Word} {kappas : List Nat}
    (hown : env.Owned m top (regs .x10) 32) (hn : (regs .x12).toNat = kappas.length)
    (hn16 : (regs .x12).toNat * 16 < 2 ^ 63) (hnM : (env.next M).toNat ≤ env.heapEnd.toNat)
    (htop : env.heapEnd.toNat < top.toNat)
    (hP : (regs .x12).toNat = 0 ∨ (env.next m).toNat ≤ Z.toNat ∧ Z.toNat + (regs .x12).toNat * 16 ≤ (env.next M).toNat)
    (hZ : ElemsAt 16 OptU64At M Z (Model.stackRust kappas).1) :
    ∃ q cap, VecAt (ElemsAt 16 OptU64At) ((((M.setMem (regs .x10) (regs .x12)).setMem (regs .x10 + 8#64) Z).setMem
      (regs .x10 + 16#64) (regs .x12)).setMem (regs .x10 + 24#64) v) (regs .x10) q cap (Model.stackRust kappas).1 := by
  have h32 := hown.2
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
  have e24 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := toNat_add_ofNat (by omega)
  have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b hab e => hab (by rw [e])
  have hl := stack_length kappas
  have hx : regs .x12 = BitVec.ofNat 64 kappas.length := by rw [← hn]; simp
  refine ⟨Z, kappas.length, ⟨?_, ?_, ?_, by omega, by omega, ?_⟩⟩
  · rw [Runtime.VecHdrT.vecPtr_eq, MachineState.getMem_setMem_ne (ne _ _ (by omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_eq]
  · rw [Runtime.VecHdrT.vecCap_eq, MachineState.getMem_setMem_ne (ne _ _ (by omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
      MachineState.getMem_setMem_eq, hx]
  · rw [Runtime.VecHdrT.vecLen_eq, MachineState.getMem_setMem_ne (ne _ _ (by omega)),
      MachineState.getMem_setMem_eq, hx, hl]
  · refine elems_keep hZ fun b h1 h2 => ?_
    rw [hl] at h2
    have hs : b.toNat < (regs .x10).toNat ∨ (regs .x10).toNat + 32 ≤ b.toNat := by
      rcases hP with h0 | ⟨h3, h4⟩
      · omega
      · rcases hown.1 with h5 | h5 <;> omega
    rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
      MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega))]

set_option rv_sym.heap true in
/-- **The return**, from instruction 202: `stack`'s offsets in the block `x12`, the log in `x20`. -/
theorem finF {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {kappas : List Nat}
    (hk : ∀ r' m', HoldsT.post env (PostF env kappas) (Spec.Whir.SretOut 32) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hlim : env.stackLimit.toNat + 128 ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h2 : regs .x2 = top) (hpre : PreT env regs m) (hn : (regs .x12).toNat = kappas.length) :
    ∀ R M, Fin env m top ret regs R M → R .x20 = BitVec.ofNat 64 (logOf kappas) →
      ElemsAt 16 OptU64At M (R .x12) (Model.stackRust kappas).1 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 202, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hlog hZ
  obtain ⟨hR2, hR8, hR9, hR10, hsv, hn16, hP, hsl, hF, hS, hc⟩ := hI
  obtain ⟨hown, hwin, hal, -⟩ := hpre
  rw [h2] at hown
  have hlay := env.layout
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hwin' := hwin
  unfold InWin at hwin'
  have := hown.2
  have hq : ∀ v : Word,
      env.Frame top (Spec.Whir.SretOut 32 regs m) m ((((M.setMem (regs .x10) (regs .x12)).setMem (regs .x10 + 8#64)
        (R .x12)).setMem (regs .x10 + 16#64) (regs .x12)).setMem (regs .x10 + 24#64) v) ∧
      env.Static ((((M.setMem (regs .x10) (regs .x12)).setMem (regs .x10 + 8#64) (R .x12)).setMem (regs .x10 + 16#64)
        (regs .x12)).setMem (regs .x10 + 24#64) v) ∧
      env.next ((((M.setMem (regs .x10) (regs .x12)).setMem (regs .x10 + 8#64) (R .x12)).setMem (regs .x10 + 16#64)
        (regs .x12)).setMem (regs .x10 + 24#64) v) = env.next M ∧
      ClonePostT env 16 regs m (fun _ => 0#64) ((((M.setMem (regs .x10) (regs .x12)).setMem (regs .x10 + 8#64)
        (R .x12)).setMem (regs .x10 + 16#64) (regs .x12)).setMem (regs .x10 + 24#64) v) := fun v => by
    obtain ⟨-, f, t, -, n, r0, r8, r16, -⟩ := hdr4 (v0 := regs .x12) (v1 := R .x12) (v2 := regs .x12) (v3 := v)
      hlim rfl hown hwin hsl hF hS hc
    refine ⟨f, t, n, Runtime.VecHdrT.post_ok (Runtime.MemsetT.InWin.sub hwin (Nat.le_refl _) (by omega)) hal r0
      r8 r16 ?_ hn16⟩
    exact hP.imp_right fun ⟨h1, h3, h4, h5⟩ => ⟨h1, h3, by rw [n]; omega, h5⟩
  have hv := fun v => vec_ok (Z := R .x12) (v := v) hown hn hn16 hF.2.1 (by omega)
    (hP.imp_right fun ⟨_, h3, h4, _⟩ => ⟨h3, h4⟩) hZ
  have hR := And.intro hR2 (And.intro hR8 (And.intro hR9 (And.intro hR10 (And.intro hlog hsv))))
  have hnm := hF.1
  have hnM := hF.2.1
  have hsep : (regs .x10).toNat + 32 ≤ top.toNat - 72 ∨ top.toNat ≤ (regs .x10).toNat := by
    rcases hown.1 with h3 | h3 <;> omega
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := hsl
  clear hF hS
  rv_introT hR
  rv_symT hp with [_hL]
  all_goals first
    | exact (hq _).1
    | exact (hq _).2.1
    | exact (hq _).2.2.2.1.2.1.2.2.1
    | exact (hq _).2.2.2.1.2.1.2.2.2
    | exact hv _
    | exact log_hi hc
    | exact log_lo hc

/-- **The second loop's values** with `k + 1` blocks left (`nb - 1 - k` done): the log in `x20`, the blocks at `B`,
    the offsets at `O`, both before the result's block `x12`, which holds `accOf kappas (nb - 1 - k)`. -/
def X2 (kappas : List Nat) (B O : Word) (nb k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  nb = (blocksOf kappas).length ∧ R .x20 = BitVec.ofNat 64 (logOf kappas) ∧ UsizesAt M B (blocksOf kappas) ∧
    WordsAt M O (offsOf kappas) ∧ B.toNat + 8 * nb ≤ (R .x12).toNat ∧ O.toNat + 8 * nb ≤ (R .x12).toNat ∧
    ElemsAt 16 OptU64At M (R .x12) (accOf kappas (nb - 1 - k))

set_option rv_sym.heap true in
/-- **The second loop**, from its head: `offsets[block] = Some(offset)` for each block, then `finF`. -/
theorem loop2F {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needP : Nat} (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top B O : Word} {nb : Nat} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {kappas : List Nat}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hnP : env.stackLimit.toNat + 128 + needP ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hn : (regs .x12).toNat = kappas.length)
    (hfin : ∀ R M, Fin env m top ret regs R M → R .x20 = BitVec.ofNat 64 (logOf kappas) →
      ElemsAt 16 OptU64At M (R .x12) (Model.stackRust kappas).1 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 202, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, L2 env m top ret regs B O nb k R M → X2 kappas B O nb k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 176, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun k R M => L2 env m top ret regs B O nb k R M ∧ X2 kappas B O nb k R M)
    (fun k R M hI ih => ?_) |> fun h k R M h1 h2 => h k R M ⟨h1, h2⟩
  obtain ⟨⟨hR2, hR8, hR9, hR10, hR14, hsv, hn16, hP, hk, hB1, hB8, hB2, hO1, hO8, hO2, h21, h22, h18, h13, hsl, hF,
    hS, hc⟩, hnb, hlog, hBv, hOv, hBZ, hOZ, hZ⟩ := hI
  have hlay := env.layout
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hnm := hF.1
  have hnM := hF.2.1
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  have h8 := Runtime.CloneT.toNat_add_neg (t := R .x18) (c := 18446744073709551608#64) (k := 8) rfl (by omega)
  have h8' := Runtime.CloneT.toNat_add_neg (t := R .x13) (c := 18446744073709551608#64) (k := 8) rfl (by omega)
  have hx13 : R .x13 ≠ 0#64 := fun h => by have := congrArg BitVec.toNat h; rw [h13] at this; simp at this
  have hj : nb - 1 - k < (blocksOf kappas).length := by omega
  have hbj := blocks_lt kappas hj
  have hbr : M.getMem (R .x21) = BitVec.ofNat 64 (blocksOf kappas)[nb - 1 - k] := usizes_read hBv hj (by omega)
  have hbt : (M.getMem (R .x21)).toNat = (blocksOf kappas)[nb - 1 - k] := by
    rw [hbr, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hor : M.getMem (R .x22) = (offsOf kappas)[nb - 1 - k]'(by rw [offs_length]; exact hj) :=
    words_read hOv (by rw [offs_length]; exact hj) (by omega)
  have hR := And.intro hR2 (And.intro hR8 (And.intro hR9 (And.intro hR10 (And.intro hR14 (And.intro hlog hsv)))))
  rv_introT hR
  rv_symT hp stop [182, 202] with [hL] using [hpb]
  · exact absurd hc hx13
  · have hb : (M.getMem (R .x21)).toNat < (regs .x12).toNat := by rw [BitVec.lt_def] at hc; exact hc
    clear hc
    obtain ⟨hP1, hP2, hP3, hP4⟩ := hP.resolve_left (by omega)
    have hsh : (M.getMem (R .x21) <<< 4).toNat = 16 * (M.getMem (R .x21)).toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have hA : (R .x12 + M.getMem (R .x21) <<< 4).toNat = (R .x12).toNat + 16 * (M.getMem (R .x21)).toNat := by
      rw [BitVec.toNat_add, hsh]; omega
    have hA8 : (R .x12 + M.getMem (R .x21) <<< 4 + 8#64).toNat =
        (R .x12).toNat + 16 * (M.getMem (R .x21)).toNat + 8 := by
      rw [toNat_add_ofNat (by omega), hA]
    obtain ⟨s1, f1, t1, c1, n1⟩ := store_ok (a := R .x12 + M.getMem (R .x21) <<< 4) (v := 1#64) hlim hsl hF hS hc_1
      (by omega) (by omega)
    obtain ⟨s2, f2, t2, c2, n2⟩ := store_ok (a := R .x12 + M.getMem (R .x21) <<< 4 + 8#64)
      (v := M.getMem (R .x22)) hlim s1 f1 t1 c1 (by rw [hA8]; omega) (by rw [hA8, n1]; omega)
    have hP' : (regs .x12).toNat = 0 ∨ (0x10000000 ≤ (R .x12).toNat ∧ (env.next m).toNat ≤ (R .x12).toNat ∧
        (R .x12).toNat + (regs .x12).toNat * 16 ≤ (env.next (((M.setMem (R .x12 + M.getMem (R .x21) <<< 4) 1#64).setMem
          (R .x12 + M.getMem (R .x21) <<< 4 + 8#64) (M.getMem (R .x22))))).toNat ∧ (R .x12).toNat % 8 = 0) :=
      .inr ⟨hP1, hP2, by rw [n2, n1]; exact hP3, hP4⟩
    have hBv' := words_store (c := R .x12 + M.getMem (R .x21) <<< 4 + 8#64) (v := M.getMem (R .x22))
      (words_store (c := R .x12 + M.getMem (R .x21) <<< 4) (v := 1#64) hBv (.inr (by rw [List.length_map]; omega)))
      (.inr (by rw [List.length_map, hA8]; omega))
    have hOv' := words_store (c := R .x12 + M.getMem (R .x21) <<< 4 + 8#64) (v := M.getMem (R .x22))
      (words_store (c := R .x12 + M.getMem (R .x21) <<< 4) (v := 1#64) hOv (.inr (by rw [offs_length]; omega)))
      (.inr (by rw [offs_length, hA8]; omega))
    have hZ' : ElemsAt 16 OptU64At (((M.setMem (R .x12 + M.getMem (R .x21) <<< 4) 1#64).setMem
        (R .x12 + M.getMem (R .x21) <<< 4 + 8#64) (M.getMem (R .x22)))) (R .x12) (accOf kappas (nb - 1 - k + 1)) := by
      rw [acc_succ kappas hj, ← hor]
      exact elems_set hZ (by rw [acc_length]; omega) (by rw [hA, hbt])
    clear hsl hF hS s1 f1 t1 c1
    rv_symT hp stop [176, 202] with [hL]
    · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [h8]; simp; omega))
      refine ih (k - 1) _ _ (by omega) ⟨⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, hn16, hP', by omega, hB1, hB8,
        by rw [n2, n1]; exact hB2, hO1, hO8, by rw [n2, n1]; exact hO2, ?_, ?_, ?_, ?_, s2, f2, t2, c2⟩,
        hnb, rfl, hBv', hOv', hBZ, hOZ, ?_⟩ <;> simp only [Tactic.rf]
      · rw [toNat_add_ofNat (by omega)]; omega
      · rw [toNat_add_ofNat (by omega)]; omega
      · rw [h8]; omega
      · rw [h8']; omega
      · rw [show nb - 1 - (k - 1) = nb - 1 - k + 1 by omega]; exact hZ'
    · have hk0 : k = 0 := by have := congrArg BitVec.toNat hc; rw [h8] at this; simp at this; omega
      subst hk0
      refine hfin _ _ ⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, hn16, hP', s2, f2, t2, c2⟩ rfl ?_
      simp only [Tactic.rf]
      rw [← acc_full, ← hnb, show nb = nb - 1 - 0 + 1 by omega]
      exact hZ'

end Rv64mc.Proof.Layout.StackF
