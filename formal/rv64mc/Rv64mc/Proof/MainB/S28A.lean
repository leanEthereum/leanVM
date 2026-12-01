/-
  Rv64mc.Proof.MainB.S28A

  `main`'s part `S28B` up to label 47, with no abort: `MainT.s28a`'s run (the error niche returns `1`, else the
  `Bytecode`'s eight words moved from the result slot `sp + 0xe8` to `sp + 0x58`), carrying the decoder and `BcW`.
  `BcW` moves with the bytecode (`BcW.move`): its header is the 64 bytes copied, and everything else it reads (the
  blocks, their positions) lies below `NEXT`, kept (`bytecodeAt_keep`, `bPos_grow`). Label 47 (`I47B`) is cut so
  that the rest of the part starts from the memory `M0` of `Fr`.

  ## Main definitions

  * `I47B`

  ## Main results

  * `s28_byte`, `BcW.move`, `s28aB`
-/

import Rv64mc.Proof.MainB.Callees
import Rv64mc.Proof.MainB.BcWalk
import Rv64mc.Proof.MainT.S28A
import Rv64mc.Proof.Layout.BuildLayoutF.TailOkLay

namespace Rv64mc.Proof.MainB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (BufT VecT)
open Rv64mc.Proof.Bytecode.BlocksReprT (BlocksT)
open Rv64mc.Proof.Bytecode.BytecodeNewB (BPos EPos)
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Proof.MainT (Mem sp Grow I47 i47_of st1 X254)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

/-- A byte read from a doubleword copied: `x` and `y` at the same offset in their doublewords. -/
theorem s28_byte {M X : MachineState} {x y : Word} (ho : x.toNat % 8 = y.toNat % 8)
    (h : X.getMem (alignToDword y) = M.getMem (alignToDword x)) : X.getByte y = M.getByte x := by
  simp only [MachineState.getByte, byteOffset_eq_toNat_mod, h, ho]

/-- **`BcW` moved** from `a` in `M` to `b` in `X`: the 64 bytes copied, `a`'s 64 bytes and every word below `M`'s
    `NEXT` kept (`Grow`); the blocks' vector (`VecT`, `BlocksT`) places their positions below `NEXT`. -/
theorem BcW.move {M X : MachineState} {a b : Word} (h : BcW env M a) (hv : VecT env M a 24)
    (hbl : BlocksT env M (vecPtr M a) (vecLen M a).toNat) (hG : Grow env M X) (ha8 : a.toNat % 8 = 0)
    (hb8 : b.toNat % 8 = 0) (ha : a.toNat + 64 < 2 ^ 64) (hb : b.toNat + 64 < 2 ^ 64)
    (hka : ∀ x : Word, a.toNat ≤ x.toNat → x.toNat < a.toNat + 64 → X.getMem x = M.getMem x)
    (hw : ∀ o, o < 64 → o % 8 = 0 → X.getMem (b + BitVec.ofNat 64 o) = M.getMem (a + BitVec.ofNat 64 o)) :
    BcW env X b := by
  obtain ⟨⟨bc, hbc⟩, hpos⟩ := h
  obtain ⟨hlen, hiv, hblk⟩ := Layout.BuildLayoutF.bytecodeAt_keep hbc ha8 ha hG.1 fun x hx =>
    hx.elim (hG.2 x) fun h => hka x h.1 h.2
  have hw' : ∀ o, o < 64 → o % 8 = 0 → X.getMem (b + BitVec.ofNat 64 o) = X.getMem (a + BitVec.ofNat 64 o) :=
    fun o h1 h2 => by
      rw [hw o h1 h2, hka _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)]
  have e0 : ∀ c : Word, c + BitVec.ofNat 64 Layouts.Bytecode.blocks = c := fun c => BitVec.add_zero c
  refine ⟨⟨bc, ⟨(hw' 24 (by decide) (by decide)).trans hlen, ?_, ?_⟩⟩, ?_⟩
  · obtain ⟨hl, hbd, hby⟩ := hiv
    simp only [Layouts.Bytecode.fiat_shamir_iv, Layouts.Digest.byteSize] at hl hbd hby ⊢
    refine ⟨hl, ?_, fun k hk => ?_⟩
    · rw [toNat_add_ofNat (by omega), hl]; omega
    have hk32 : k < 32 := by rw [hl] at hk; exact hk
    have ea : (a + BitVec.ofNat 64 32 + BitVec.ofNat 64 k).toNat = a.toNat + 32 + k := by
      rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
    have eb : (b + BitVec.ofNat 64 32 + BitVec.ofNat 64 k).toNat = b.toNat + 32 + k := by
      rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
    have aa : alignToDword (a + BitVec.ofNat 64 32 + BitVec.ofNat 64 k) = a + BitVec.ofNat 64 (32 + 8 * (k / 8)) := by
      apply BitVec.eq_of_toNat_eq; rw [toNat_alignToDword, ea, toNat_add_ofNat (by omega)]; omega
    have ab : alignToDword (b + BitVec.ofNat 64 32 + BitVec.ofNat 64 k) = b + BitVec.ofNat 64 (32 + 8 * (k / 8)) := by
      apply BitVec.eq_of_toNat_eq; rw [toNat_alignToDword, eb, toNat_add_ofNat (by omega)]; omega
    rw [s28_byte (M := X) (by rw [ea, eb]; omega) (by rw [aa, ab]; exact hw' _ (by omega) (by omega))]
    exact hby k hk
  · obtain ⟨ptr, cap, hvv, hl⟩ := hblk
    rw [e0] at hvv
    rw [e0]
    refine ⟨ptr, cap, Layout.FormInKeep.vecAt_move hvv (fun j hj => hw' _ (by omega) (by omega)) id, hl⟩
  · have ep : vecPtr X b = vecPtr M a := hw 8 (by decide) (by decide)
    have el : vecLen X b = vecLen M a := hw 16 (by decide) (by decide)
    have e24 : X.getMem (b + 24#64) = M.getMem (a + 24#64) := hw 24 (by decide) (by decide)
    rw [ep, el, e24]
    obtain ⟨hbuf, -, -⟩ := Layout.FormReprT.vecT_buf hv
    refine bPos_grow hpos hbl (by decide) ?_ hG
    rcases hbuf with h0 | ⟨-, hL, -⟩
    · exact .inl h0
    · unfold Env.Live at hL; exact .inr (by omega)

/-- The bytecode's eight words at `sp + 0x58` in `X` those at `sp + 0xe8` in `M`, from each word's equation. -/
theorem s28_hw {M X : MachineState} {top : Word}
    (h0 : X.getMem (top + 18446744073709551288#64) = M.getMem (top + 18446744073709551432#64))
    (h1 : X.getMem (top + 18446744073709551296#64) = M.getMem (top + 18446744073709551440#64))
    (h2 : X.getMem (top + 18446744073709551304#64) = M.getMem (top + 18446744073709551448#64))
    (h3 : X.getMem (top + 18446744073709551312#64) = M.getMem (top + 18446744073709551456#64))
    (h4 : X.getMem (top + 18446744073709551320#64) = M.getMem (top + 18446744073709551464#64))
    (h5 : X.getMem (top + 18446744073709551328#64) = M.getMem (top + 18446744073709551472#64))
    (h6 : X.getMem (top + 18446744073709551336#64) = M.getMem (top + 18446744073709551480#64))
    (h7 : X.getMem (top + 18446744073709551344#64) = M.getMem (top + 18446744073709551488#64)) :
    ∀ o, o < 64 → o % 8 = 0 → X.getMem (top + 18446744073709551288#64 + BitVec.ofNat 64 o) =
      M.getMem (top + 18446744073709551432#64 + BitVec.ofNat 64 o) := by
  intro o h1' h2'
  have : o = 0 ∨ o = 8 ∨ o = 16 ∨ o = 24 ∨ o = 32 ∨ o = 40 ∨ o = 48 ∨ o = 56 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [BitVec.add_assoc, BitVec.add_assoc]
  exacts [h0, h1, h2, h3, h4, h5, h6, h7]

/-- A store below `x` keeps the word at `x`. -/
theorem s28_kh {M : MachineState} {top c v x : Word} (h : (top + c).toNat < x.toNat) :
    (M.setMem (top + c) v).getMem x = M.getMem x :=
  MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))

/-- Label 47 (pc 94), the bytecode moved: `MainT.I47`; `BcW` at `sp + 0x58`; the decoder at the public input at the
    reader in memory. -/
def I47B (words : List Word) : Inv := fun env ret top regs m R M =>
  I47 env ret top regs m R M ∧ BcW env M (top + 18446744073709551288#64) ∧
    ∃ bc, DB env words (.pub bc) (M.getMem (top + 18446744073709551272#64))
      (M.getMem (top + 18446744073709551280#64)) M

/-- **`S28B` to label 47**: `Bytecode::new`'s error niche returns `1` (`X254`); otherwise the bytecode moved, with
    `BcW` and the decoder. -/
theorem s28aB (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) {need : Nat}
    (hn : 416 ≤ need) (words : List Word) :
    MPartB env words p i need 56 (I28B words) [(94, I47B words), (508, X254)] := by
  intro Q ret top rest regs m hstk hal hW h2 hC houts R M hI
  have g47 : Goes env p i Q ret top rest regs m 94 (I47B words) := houts (94, I47B words) (by simp)
  have g254 : Goes env p i Q ret top rest regs m 508 X254 := houts (508, X254) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨⟨-, -, -, hnx⟩, -, -, -⟩ := hC
  obtain ⟨⟨hR, hM, hRB, hres⟩, ⟨bc, pos, hD, hbud⟩, hbw⟩ := hI
  have hR' : R .x2 = top + 18446744073709551200#64 := hR
  clear hR houts
  have hlay := env.layout
  have htop := hW.top_le
  have hW' : Windows env (top + 18446744073709551200#64) M :=
    (hW.after hM.2.1 hM.1.1).callee (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  have e432 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e288 : (top + 18446744073709551288#64).toNat = top.toNat - 328 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rv_introT hR'
  rv_symT hp stop [94, 508] with [hlim]
  · exact g254 _ _ ⟨rfl, hM, .inr rfl⟩
  · rcases hres with h | ⟨hv, hb⟩
    · exact absurd h hc
    have hbw' := hbw.resolve_left hc
    clear hc hbw
    have hnM : 0x20000000 ≤ (env.next M).toNat := by have := hM.next_le; rw [hnx] at this; exact this
    have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
    refine g47 _ _ (And.intro ?_ (And.intro ?_ ⟨bc, pos, ?_, ?_⟩))
    · refine i47_of rfl ?_ hlim htop hal hnM hRB ?_ ?_ hv hb ?_ ?_ ?_
      · iterate 8 refine st1 ?_ hlim
        exact ⟨hM, Grow.refl M⟩
      all_goals simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    · refine BcW.move hbw' hv hb ?_ (by omega) (by omega) (by omega) (by omega) ?_ (s28_hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · iterate 8 refine Grow.setMem_stack ?_ hnxM (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        exact Grow.refl M
      · intro x h1 _
        rw [e432] at h1
        simp (disch := rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) only [s28_kh]
      all_goals simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    · simp (disch := decide) only [Transcript.getMem_setMem_off]
      exact hD
    · simp (disch := exact Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)) only
        [Tactic.next_setMem]
      exact hbud

end Rv64mc.Proof.MainB

/-- info: 'Rv64mc.Proof.MainB.s28aB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.s28aB
