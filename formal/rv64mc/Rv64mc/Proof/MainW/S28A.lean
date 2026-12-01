/-
  Rv64mc.Proof.MainW.S28A

  `main`'s part `S28W` up to label 47: `MainT.s28a`'s run, carrying the decoder and `Bytecode::new`'s result. The
  error niche returns `1`, and `main` does not accept there (`not_mainAcc`): on an input that decodes, the decoded
  bytecode is the one read (`Tracks.agrees` at `.pub bc`), on which `Bytecode::new` failed (the niche is
  `ResultBytecodeAt`'s `none`), so `Model.mainVerdictRust` is `false`. Otherwise the result is a Model bytecode, moved
  with its eight words to `sp + 0x58` (`bytecodeAt_move`, `MainB.BcW.move`'s first half: its header is the 64 bytes
  copied, everything else it reads lies below `NEXT`, kept). Label 47 (`I47W`) is cut so that the rest of the part
  starts from the memory `M0` of `Fr`.

  ## Main definitions

  * `I47W`

  ## Main results

  * `not_mainAcc`, `x254W_one`, `bytecodeAt_move`, `s28aW`
-/

import Rv64mc.Proof.MainW.Cuts
import Rv64mc.Proof.MainW.Bytes
import Rv64mc.Proof.MainB.S28A

namespace Rv64mc.Proof.MainW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.MainDecode
open Rv64mc.Proof.WalkT (Inv Goes offs slots)
open Rv64mc.Proof.MainT (Mem sp Grow I47 i47_of st1 X254)
open Rv64mc.Proof.MainB (DecodeAt s28_byte s28_hw s28_kh)
open Rv64mc.Gen.Main (Link tmpl)

variable {env : Env}

/-- **`Bytecode::new`'s error is not accepted**: on the decoded bytecode `bc`, its result the error niche. -/
theorem not_mainAcc {words : List Word} {bc : List LeanVM.Parameters.K} {pos : Nat} {ptr len a : Word}
    {M : MachineState} (hD : DecodeAt words (.pub bc) pos ptr len)
    (hR : Spec.Bytecode.New.ResultBytecodeAt env M a (Model.newRust (bc.map BF64.toBitVec)))
    (hn : M.getMem a = 18446744073709551615#64) : ¬ MainAcc words := by
  rintro ⟨bc', pi, pf, hd, hv⟩
  have ha : bc' = bc := hD.2.2.2.2.agrees hd
  subst ha
  have e0 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
  cases e : Model.newRust (bc'.map BF64.toBitVec) with
  | none => simp [Model.mainVerdictRust, e] at hv
  | some b =>
    rw [e] at hR
    simp only [Spec.Bytecode.New.ResultBytecodeAt, e0] at hR
    exact hR.1 hn

/-- `X254W` where `main` returns `1` and does not accept. -/
theorem x254W_one {words : List Word} {ret top : Word} {regs R : Reg → Word} {m M : MachineState}
    (h : X254 env ret top regs m R M) (h1 : R .x10 = 1#64) (hn : ¬ MainAcc words) :
    X254W words env ret top regs m R M :=
  ⟨h, by rw [h1]; exact iff_of_false (by decide) hn⟩

/-- **The bytecode moved** from `a` in `M` to `b` in `X`: the 64 bytes copied, `a`'s 64 bytes and every word below
    `M`'s `NEXT` kept (`Grow`). -/
theorem bytecodeAt_move {M X : MachineState} {a b : Word} {bc : Model.BytecodeRust}
    (hbc : Spec.Walk.BytecodeAt env M a bc) (hG : Grow env M X) (ha8 : a.toNat % 8 = 0)
    (hb8 : b.toNat % 8 = 0) (ha : a.toNat + 64 < 2 ^ 64) (hb : b.toNat + 64 < 2 ^ 64)
    (hka : ∀ x : Word, a.toNat ≤ x.toNat → x.toNat < a.toNat + 64 → X.getMem x = M.getMem x)
    (hw : ∀ o, o < 64 → o % 8 = 0 → X.getMem (b + BitVec.ofNat 64 o) = M.getMem (a + BitVec.ofNat 64 o)) :
    Spec.Walk.BytecodeAt env X b bc := by
  obtain ⟨hlen, hiv, hblk⟩ := Layout.BuildLayoutF.bytecodeAt_keep hbc ha8 ha hG.1 fun x hx =>
    hx.elim (hG.2 x) fun h => hka x h.1 h.2
  have hw' : ∀ o, o < 64 → o % 8 = 0 → X.getMem (b + BitVec.ofNat 64 o) = X.getMem (a + BitVec.ofNat 64 o) :=
    fun o h1 h2 => by
      rw [hw o h1 h2, hka _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)]
  have e0 : ∀ c : Word, c + BitVec.ofNat 64 Layouts.Bytecode.blocks = c := fun c => BitVec.add_zero c
  refine ⟨(hw' 24 (by decide) (by decide)).trans hlen, ?_, ?_⟩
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
    exact ⟨ptr, cap, Layout.FormInKeep.vecAt_move hvv (fun j hj => hw' _ (by omega) (by omega)) id, hl⟩

/-- Label 47 (pc 94), the bytecode moved: `MainT.I47`; the bytecode `Bytecode::new` made of the decoded `bc` at
    `sp + 0x58`; the decoder at the public input at the reader in memory. -/
def I47W (words : List Word) : Inv := fun env ret top regs m R M =>
  I47 env ret top regs m R M ∧ ∃ bc, BcF env M (top + 18446744073709551288#64) bc ∧
    DW words (.pub bc) (M.getMem (top + 18446744073709551272#64)) (M.getMem (top + 18446744073709551280#64))

/-- **`S28W` to label 47**: `Bytecode::new`'s error niche returns `1` (`X254W`, not accepted); otherwise the
    bytecode moved, with the decoder. -/
theorem s28aW (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) {need : Nat}
    (hn : 416 ≤ need) (words : List Word) :
    MPartW env words p i need 56 (I28W words) [(94, I47W words), (508, X254W words)] := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have g47 : Goes env p i Q ret top rest regs m 94 (I47W words) := houts (94, I47W words) (by simp)
  have g254 : Goes env p i Q ret top rest regs m 508 (X254W words) := houts (508, X254W words) (by simp)
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  obtain ⟨⟨-, -, -, hnx⟩, -⟩ := hC
  obtain ⟨⟨hR, hM, hRB, hres⟩, bc, ⟨pos, hD⟩, hbr⟩ := hI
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
  have e0 : top + 18446744073709551432#64 + BitVec.ofNat 64 0 = top + 18446744073709551432#64 := BitVec.add_zero _
  rv_introT hR'
  rv_symT hp stop [94, 508] with [hlim]
  · exact g254 _ _ (x254W_one ⟨rfl, hM, .inr rfl⟩ rfl (not_mainAcc hD hbr hc))
  · rcases hres with h | ⟨hv, hb⟩
    · exact absurd h hc
    obtain ⟨bm, hbm, hbA⟩ : ∃ bm, Model.newRust (bc.map BF64.toBitVec) = some bm ∧
        Spec.Walk.BytecodeAt env M (top + 18446744073709551432#64) bm := by
      cases e : Model.newRust (bc.map BF64.toBitVec) with
      | none =>
        rw [e] at hbr; simp only [Spec.Bytecode.New.ResultBytecodeAt, e0] at hbr; exact absurd hbr hc
      | some bm =>
        rw [e] at hbr; simp only [Spec.Bytecode.New.ResultBytecodeAt, e0] at hbr; exact ⟨bm, rfl, hbr.2⟩
    clear hc hbr
    have hnM : 0x20000000 ≤ (env.next M).toNat := by have := hM.next_le; rw [hnx] at this; exact this
    have hnxM : (env.next M).toNat ≤ env.heapEnd.toNat := hM.1.2.1
    refine g47 _ _ ⟨?_, bc, ⟨bm, hbm, ?_⟩, pos, ?_⟩
    · refine i47_of rfl ?_ hlim htop hal hnM hRB ?_ ?_ hv hb ?_ ?_ ?_
      · iterate 8 refine st1 ?_ hlim
        exact ⟨hM, Grow.refl M⟩
      all_goals simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    · refine bytecodeAt_move hbA ?_ (by omega) (by omega) (by omega) (by omega) ?_ (s28_hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · iterate 8 refine Grow.setMem_stack ?_ hnxM (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        exact Grow.refl M
      · intro x h1 _
        rw [e432] at h1
        simp (disch := rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega) only [s28_kh]
      all_goals simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    · simp (disch := decide) only [Transcript.getMem_setMem_off]
      exact hD

end Rv64mc.Proof.MainW

/-- info: 'Rv64mc.Proof.MainW.s28aW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainW.s28aW
