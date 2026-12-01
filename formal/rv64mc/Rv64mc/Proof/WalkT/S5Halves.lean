/-
  Rv64mc.Proof.WalkT.S5Halves

  A second total contract of `Digest::halves`, for `walk`'s call at template step 392 (the public input's halves):
  `DigestHalvesT.specT` asks the digest `Owned` at the callee's stack pointer, which a static public input (at
  `0xa0000000` and above, below `stackLimit`) is not. `hvOff` is `DigestHalvesT.total`'s proof over the template with
  that conjunct dropped: the digest only off the stack below the stack pointer and in a window, which is all
  `Digest::words` asks. `hvSafe` states only safety: from the slot (in a window, aligned, owned) and the digest's
  window facts, it writes at most the slot.

  ## Main definitions

  * `HvPre`, `HvSafePre`

  ## Main results

  * `slot_ne_off`, `hvOff`, `hvSafe`
-/

import Rv64mc.Proof.Hash.DigestHalvesT

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Hash.DigestHalves Rv64mc.Spec.Runtime
open Rv64mc.Proof.Hash.DigestHalves (slot_toNat)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Gen.Verifier.Hash.Digest.Halves (Link tmpl)

/-- `DigestHalvesT.PreT` without the digest `Owned`: the digest `d` at `a1`, in a window and off the stack below the
    stack pointer; the slot (`a0`, two `E`s) owned, in a window and aligned. -/
def HvPre (env : Env) (d : List (BitVec 8)) (regs : Reg → Word) (m : MachineState) : Prop :=
  DigestAt m (regs .x11) d ∧ env.Owned m (regs .x2) (regs .x10) (2 * Layouts.E.byteSize) ∧
    InWin env (regs .x10) (2 * Layouts.E.byteSize) ∧ (regs .x10).toNat % 8 = 0 ∧
    inWindow (regs .x11) Layouts.Digest.byteSize = true ∧ OffStack env (regs .x2) (regs .x11) Layouts.Digest.byteSize

/-- `HvPre` for some digest. -/
def HvSafePre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  env.Owned m (regs .x2) (regs .x10) (2 * Layouts.E.byteSize) ∧
    InWin env (regs .x10) (2 * Layouts.E.byteSize) ∧ (regs .x10).toNat % 8 = 0 ∧
    inWindow (regs .x11) Layouts.Digest.byteSize = true ∧ OffStack env (regs .x2) (regs .x11) Layouts.Digest.byteSize

/-- A stack slot below `top` is none of the aligned words of `n` bytes at `a` off the stack below `top`. -/
theorem slot_ne_off {env : Env} {top a s : Word} {n k : Nat} (hO : OffStack env top a n) (hw : a.toNat + n < 2 ^ 64)
    (hk : k < n) (hlim : env.stackLimit.toNat ≤ s.toNat) (hs : s.toNat < top.toNat) (hal : top.toNat % 8 = 0) :
    s ≠ alignToDword (a + BitVec.ofNat 64 k) := by
  intro he
  have e := congrArg BitVec.toNat he
  rw [toNat_alignToDword, toNat_add_ofNat (by omega)] at e
  rcases hO with h | h <;> omega

set_option rv_sym.heap true in
/-- **`Digest::halves` is total from `HvPre`**, with `DigestHalves.Post`, from `Digest::words`' total contract. -/
theorem hvOff (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needW : Nat} (hnW : 48 + needW ≤ need) (hw : Hash.DigestWordsT.specT env p L.words.idx needW) :
    ∀ d, HoldsT env p i need (HvPre env d) (Post d) Out := by
  intro d
  rv_autoT hp with [hL] using [hw d]
  · have hlim : env.stackLimit.toNat + 48 ≤ top.toNat := by omega
    have h8 := slot_toNat (top := top) (c := 8) (by omega) (by decide) (by decide)
    have h16 := slot_toNat (top := top) (c := 16) (by omega) (by decide) (by decide)
    simp only [show (2 : Nat) ^ 64 - 8 = 18446744073709551608 from rfl,
      show (2 : Nat) ^ 64 - 16 = 18446744073709551600 from rfl] at h8 h16
    have hw11 : (regs .x11).toNat + Layouts.Digest.byteSize < 2 ^ 64 := by
      have := inWindow_iff.1 hpre_11; simp only [Layouts.Digest.byteSize] at this ⊢; omega
    refine ⟨hpre_6.1, hpre_6.2.1, fun k hk => ?_⟩
    have hk' : k < Layouts.Digest.byteSize := by rw [← hpre_6.1]; exact hk
    rw [getByte_setMem_ne (slot_ne_off hpre_12 hw11 hk' (by rw [h16]; omega) (by rw [h16, hpre_2]; omega)
        (by rw [hpre_2]; omega)),
      getByte_setMem_ne (slot_ne_off hpre_12 hw11 hk' (by rw [h8]; omega) (by rw [h8, hpre_2]; omega)
        (by rw [hpre_2]; omega)), hpre_6.2.2 k hk]
  all_goals
    have hl : (Model.digestWordsRust d).length = 4 := by simp [Model.digestWordsRust]
    have g : ∀ k (hk : k < 4), (Model.digestWordsRust d).getD k 0 =
        m1.getMem (top + 18446744073709551568#64 + BitVec.ofNat 64 (8 * k)) := fun k hk => by
      rw [List.getD_eq_getElem _ _ (by omega), hret1_16.2 k (by omega)]
    have g0 := g 0 (by decide); have g1 := g 1 (by decide); have g2 := g 2 (by decide); have g3 := g 3 (by decide)
    simp only [Nat.mul_zero, Nat.reduceMul, BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.add_assoc,
      BitVec.reduceAdd] at g0 g1 g2 g3
    simp (config := { decide := true }) only [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.E.byteSize,
      Model.digestHalvesRust, g0, g1, g2, g3, BitVec.ofNat_eq_ofNat, BitVec.add_zero, BitVec.add_assoc,
      BitVec.reduceAdd, MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne, ne_eq, BitVec.add_right_inj,
      Tactic.ne_add]

/-- **`Digest::halves` is total from `HvSafePre`**, writing at most its slot. -/
theorem hvSafe (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needW : Nat} (hnW : 48 + needW ≤ need) (hw : Hash.DigestWordsT.specT env p L.words.idx needW) :
    HoldsT env p i need (HvSafePre env) (fun _ _ _ _ => True) Out := by
  intro Q ret top rest r M ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩ hstop hk
  obtain ⟨h1, h2, h3, h4, h5⟩ := hP
  have hb : (r .x11).toNat + 32 < 2 ^ 64 := by
    have := inWindow_iff.1 h4; simp only [Layouts.Digest.byteSize] at this; omega
  refine hvOff env p i L hp hL hnW hw (List.ofFn fun k : Fin 32 => M.getByte (r .x11 + BitVec.ofNat 64 k)) Q ret top
    rest r M ⟨⟨he, hs, hst, hn, ⟨⟨by rw [List.length_ofFn], by rw [List.length_ofFn]; exact hb,
    fun k hk => by rw [List.getElem_ofFn]⟩, h1, h2,
    h3, h4, h5⟩, hal⟩, hW⟩ hstop fun r' m' ⟨⟨a, b, c, _⟩, e⟩ => hk r' m' ⟨⟨a, b, c, trivial⟩, e⟩

end Rv64mc.Proof.WalkT

/-- info: 'Rv64mc.Proof.WalkT.hvSafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkT.hvSafe
