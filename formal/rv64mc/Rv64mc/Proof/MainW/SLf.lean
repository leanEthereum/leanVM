/-
  Rv64mc.Proof.MainW.SLf

  `main`'s part `SLfW` (labels 193 to 197), functionally: `MainT.sLf`'s loop (`Total.loop` on the words left). Each
  iteration copies the input's word at `a2 = s8 + 8 w`, which is `words[pos + w]` (`DecodeAt.getMem`), to `a3 =
  s5 + 8 w`, extending the copied prefix `(words.drop pos).take w` by one (`wordsAt_snoc`). The store lies in the
  leaf's buffer, above `Mp`'s `NEXT` and below the stack, so it keeps `Fr`, `PA` (`MainT.keepR`), `FwK` and so `PC`,
  and `NEXT`; the reader's registers and the leaf's length are not written, so the decoder stays at the leaf.
  `lfW_step` gives `ILfW` with one more word copied or, the last word copied, `ILeW`.

  ## Main definitions

  * `LfIW`

  ## Main results

  * `wordsAt_snoc`, `lfW_step`, `sLfW`
-/

import Rv64mc.Proof.MainW.SPaBase

namespace Rv64mc.Proof.MainW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode Rv64mc.Spec.Transcript
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open Rv64mc.Proof.MainB (DecodeAt spa_word)
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Proof.MainT (Mem Fr PA MBuf RdR fw PA.next_le keepR)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **One more word stored** past the words `ws` at `a`. -/
theorem wordsAt_snoc {M : MachineState} {a v : Word} {ws : List Word} (h : WordsAt M a ws)
    (hb : a.toNat + 8 * ws.length + 8 < 2 ^ 64) :
    WordsAt (M.setMem (a + BitVec.ofNat 64 (8 * ws.length)) v) a (ws ++ [v]) := by
  refine ⟨by simp only [List.length_append, List.length_singleton]; omega, fun k hk => ?_⟩
  simp only [List.length_append, List.length_singleton] at hk
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
      rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)]; omega)), List.getElem_append_left hk]
    exact h.2 k hk
  · rw [MachineState.getMem_setMem_eq]
    simp

/-- **One word of the leaf copied**: from `ILfW`, the store at `a3` of the word at `a2`, `a2` and `a3` moved on, gives
    `ILfW` again or, the last word copied, `ILeW`. -/
theorem lfW_step {words : List Word} {k j : Nat} {R R' : Reg → Word} {M : MachineState}
    (hlim : env.stackLimit.toNat + 416 ≤ top.toNat) (hal : top.toNat % 16 = 0) (hC : MCtxW env words regs m)
    (h : ILfW words k j env ret top regs m R M) (r2 : R' .x2 = top + 18446744073709551200#64) (r8 : R' .x8 = R .x8)
    (r9 : R' .x9 = R .x9) (r20 : R' .x20 = R .x20) (r21 : R' .x21 = R .x21) (r22 : R' .x22 = R .x22)
    (r24 : R' .x24 = R .x24) (r25 : R' .x25 = R .x25) (r10 : R' .x10 = R .x10) (r18 : R' .x18 = R .x18)
    (r23 : R' .x23 = R .x23) (r11 : R' .x11 = R .x11) (r12 : R' .x12 = R .x12 + 8#64)
    (r13 : R' .x13 = R .x13 + 8#64) :
    (¬R .x13 + 8#64 = R .x11 →
        ILfW words k j env ret top regs m R' (M.setMem (R .x13) (M.getMem (R .x12)))) ∧
      (R .x13 + 8#64 = R .x11 → ILeW words k j env ret top regs m R' (M.setMem (R .x13) (M.getMem (R .x12)))) := by
  obtain ⟨M0, Mh, Mp, ⟨hF, hP, hB, hRd, h22, h11, w, hw, h12, h13⟩, q, idx, pos, w', hHd, hD, h18, hph, hpa, hacc,
    hpl, hSt, hPh, hO, hPa, hQ, h12', -, hws, hc1, hc2, hL, h8⟩ := h
  have ew : w' = w := by omega
  subst w'
  have hlay := env.layout
  have hnm : (env.next m).toNat = 0x20000000 := by rw [hC.1.2.2.2]; rfl
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hF.2.1.1.2.1
  obtain ⟨hn0, hnh, hnp⟩ := hP.next_le
  have h0 := hF.2.2.2.2.2.2
  have hn22 : (R .x22).toNat ≠ 0 := fun h => h22 (BitVec.eq_of_toNat_eq (by simpa using h))
  obtain ⟨hB1, hB2, -⟩ : (env.next Mp).toNat ≤ (R .x21).toNat ∧
      (R .x21).toNat + 8 * (R .x22).toNat ≤ (env.next M).toNat ∧ (R .x21).toNat % 8 = 0 := by
    rcases hB with hB | hB
    · omega
    · exact hB
  obtain ⟨hM', hn⟩ := hF.2.1.fresh (a := R .x13) (v := M.getMem (R .x12)) slots (by omega) (by omega) (by omega)
  have hne : R .x13 ≠ env.nextAddr := Tactic.ne_of_toNat (by omega)
  obtain ⟨hFr, hPA⟩ := keepR hlim hF hP hM' (fun B hB hle => hB.setMem (by omega) hne) (by rw [hn])
    (fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rcases hb with hb | hb <;> omega)))
    (r2.trans hF.1.symm) r8 r9 r20
  have hK : FwK top M (M.setMem (R .x13) (M.getMem (R .x12))) := fun b hb =>
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rcases hb with hb | hb <;> omega))
  have hPC := (show PC env top R M0 Mh M q k from ⟨hHd, hph, hacc, hSt, hPh, hO, hQ⟩).fwk (R' := R') hK
    (by rw [hn]) (by omega) (by omega) r8 r20
  -- the word copied
  have hlen := hD.len_toNat
  obtain ⟨hR0, hR8, hRl, hR22, hR10⟩ := hRd
  have hpw : pos + w < words.length := by omega
  have ea : R .x12 = R .x24 + BitVec.ofNat 64 (8 * w) :=
    BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega)]; omega)
  have ev : M.getMem (R .x12) = words[pos + w] := by rw [ea]; exact spa_word hD hC.1 hF.2.1 hpw
  have hwl : ((words.drop pos).take w).length = w := by
    simp only [List.length_take, List.length_drop]; omega
  have e13 : R .x13 = R .x21 + BitVec.ofNat 64 (8 * ((words.drop pos).take w).length) :=
    BitVec.eq_of_toNat_eq (by rw [hwl, toNat_add_ofNat (by omega)]; omega)
  have et : (words.drop pos).take (w + 1) = (words.drop pos).take w ++ [words[pos + w]] := by
    rw [List.take_add_one, List.getElem?_drop, List.getElem?_eq_getElem hpw]; rfl
  have hws' : WordsAt (M.setMem (R .x13) (M.getMem (R .x12))) (R .x21) ((words.drop pos).take (w + 1)) := by
    rw [et, ev, e13]; exact wordsAt_snoc hws (by rw [hwl]; omega)
  have hLc : LeCore words k j env ret top regs m M0 Mh Mp q idx pos R' (M.setMem (R .x13) (M.getMem (R .x12))) := by
    refine ⟨⟨hFr, hPA, ?_, ?_⟩, hPC, ?_, ?_, ?_, hpl, ?_, ?_, ?_, ?_, ?_⟩
    · rw [r21, r22]; exact hB.grow (by rw [hn])
    · unfold MainT.RdR; rw [r24, r25, r22, r10]; exact ⟨hR0, hR8, hRl, hR22, hR10⟩
    · rw [r22, r24, r25]; exact hD
    · rw [r18]; exact h18
    · rw [r20]; exact hpa
    · have e : loQ R' = loQ R := by simp only [loQ, r8, r20]
      rw [r8, e]; exact hPa
    · rw [r22, r23]; exact hc1
    · rw [r23]; exact hc2
    · rw [r21, r22]; unfold Env.Live at hL ⊢; rw [hn]; exact hL
    · rw [r22, r21]; exact .inr h8
  have e13' : (R .x13 + 8#64).toNat = (R .x13).toNat + 8 := toNat_add_ofNat (by omega)
  have e12' : (R .x12 + 8#64).toNat = (R .x12).toNat + 8 := toNat_add_ofNat (by omega)
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · have hne' : w + 1 ≠ (R .x22).toNat := fun e => hc (BitVec.eq_of_toNat_eq (by rw [e13']; omega))
    refine hLc.ilf (by rw [r22]; exact h22) (by rw [r11, r21, r22]; exact h11) (w := w + 1) (by rw [r22]; omega)
      (by rw [r12, r24, e12']; omega) (by rw [r13, r21, e13']; omega) (by rw [r21]; exact hws')
  · have e : w + 1 = (R .x22).toNat := by have := congrArg BitVec.toNat hc; rw [e13'] at this; omega
    exact hLc.ile (by rw [r21, r22, ← e]; exact hws')

/-- The leaf copy loop's invariant with `c` words left. -/
def LfIW (env : Env) (words : List Word) (ret top : Word) (regs : Reg → Word) (m : MachineState) (k j c : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  ILfW words k j env ret top regs m R M ∧ (R .x11).toNat = (R .x13).toNat + 8 * c

/-- **`SLfW`**: the leaf's copy loop, from `ILfW k i` to `ILeW k i`, by `Total.loop` on the words left. -/
theorem sLfW (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) {need : Nat}
    (hn : 416 ≤ need) (words : List Word) : SLfW env words p i need := by
  intro k j Q ret top rest regs m hstop hstk hal hW h2 hC houts
  have gLe : Goes env p i Q ret top rest regs m 396 (ILeW words k j) := houts (396, ILeW words k j) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hnm : (env.next m).toNat = 0x20000000 := by rw [hC.1.2.2.2]; rfl
  have hend := hC.2
  clear houts
  suffices h : ∀ c R M, LfIW env words ret top regs m k j c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 386, ret, top⟩ :: rest, R, M⟩ by
    intro R M hI
    have hI' := hI
    obtain ⟨-, -, -, ⟨-, -, -, -, -, h11, w, hw, -, h13⟩, -⟩ := hI'
    exact h ((R .x22).toNat - w) R M ⟨hI, by omega⟩
  refine Total.loop (I := rvIsa) (LfIW env words ret top regs m k j) fun c R M hI ih => ?_
  have hI0 := hI.1
  obtain ⟨⟨M0, Mh, Mp, ⟨hF, hP, hB, hRd, h22, h11, w, hw, h12, h13⟩, -⟩, hc11⟩ := hI
  have hR : R .x2 = top + 18446744073709551200#64 := hF.1
  have hM := hF.2.1
  have hlay := env.layout
  have htop := hW.top_le
  have hcode := hM.2.1
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
  have h0 := hF.2.2.2.2.2.2
  obtain ⟨hRd0, hRd8, hRdl, hRd22, -⟩ := hRd
  have h22' : (R .x22).toNat ≠ 0 := fun h => h22 (BitVec.eq_of_toNat_eq (by simpa using h))
  obtain ⟨hB1, hB2, hB3⟩ : (env.next Mp).toNat ≤ (R .x21).toNat ∧
      (R .x21).toNat + 8 * (R .x22).toNat ≤ (env.next M).toNat ∧ (R .x21).toNat % 8 = 0 := by
    rcases hB with hB | hB
    · omega
    · exact hB
  obtain ⟨hn0, hnh, hnp⟩ := hP.next_le
  have hE : env.heapEnd.toNat = 0x78000000 := by rw [hend]; rfl
  clear hB hF hP
  rv_introT hR
  rv_symT hp stop [386, 396] with [hlim]
  · have hX := (env.next M).isLt
    have e13 : (R .x13 + 8#64).toNat = (R .x13).toNat + 8 := toNat_add_ofNat (by omega)
    have hne : (R .x13).toNat + 8 ≠ (R .x11).toNat := fun h => hc (BitVec.eq_of_toNat_eq (by rw [e13]; exact h))
    refine ih (c - 1) _ _ (by omega) ⟨?_, by rw [Tactic.rf_get_x11, Tactic.rf_get_x13, e13]; omega⟩
    exact (lfW_step (R' := Tactic.rf (R .x0) (R .x1) (top + 18446744073709551200#64) (R .x3) (R .x4) (R .x5) (R .x6)
      (R .x7) (R .x8) (R .x9) (R .x10) (R .x11) (R .x12 + 8#64) (R .x13 + 8#64) (M.getMem (R .x12)) (R .x15)
      (R .x16) (R .x17) (R .x18) (R .x19) (R .x20) (R .x21) (R .x22) (R .x23) (R .x24) (R .x25) (R .x26) (R .x27)
      (R .x28) (R .x29) (R .x30) (R .x31)) hlim hal hC hI0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl).1 hc
  · exact gLe _ _ ((lfW_step (R' := Tactic.rf (R .x0) (R .x1) (top + 18446744073709551200#64) (R .x3) (R .x4)
      (R .x5) (R .x6) (R .x7) (R .x8) (R .x9) (R .x10) (R .x11) (R .x12 + 8#64) (R .x13 + 8#64) (M.getMem (R .x12))
      (R .x15) (R .x16) (R .x17) (R .x18) (R .x19) (R .x20) (R .x21) (R .x22) (R .x23) (R .x24) (R .x25) (R .x26)
      (R .x27) (R .x28) (R .x29) (R .x30) (R .x31)) hlim hal hC hI0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl).2 hc)

end Rv64mc.Proof.MainW

/-- info: 'Rv64mc.Proof.MainW.sLfW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.sLfW
