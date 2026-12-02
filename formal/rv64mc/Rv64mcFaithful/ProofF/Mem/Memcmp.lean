/-
  Rv64mcFaithful.ProofF.Mem.Memcmp

  **`memcmp` of the faithful image meets `MemcmpH`** (`Mem/Defs.lean`): it returns `memcmpVal` of the two byte
  strings and writes nothing. The template is the legacy one's (`Rv64mc/Proof/Runtime/MemcmpT.lean`), whose
  invariant and Env-free lemmas (`Proof/Runtime/Memcmp.lean`) this proof reuses over `HoldsTH`: the loop is
  `Total.loop` at its head with the bytes left as the measure (`LoopInv`), each string's bytes left in a window
  (`Rd`, from `ReadOk`'s rounded range).

  ## Main definitions

  * `Rd`, `LoopInv`

  ## Main results

  * `total`, `memcmp_image`
-/

import Rv64mcFaithful.ProofF.Mem.Defs
import Rv64mc.Proof.Runtime.Memcmp
import Rv64mc.TacticH.SymTH
import Rv64mc.GenF.Link.Misc

namespace Rv64mc.ProofF.Mem.Memcmp

open RiscvZkvm.Rv64 Lprog Lprog.RiscV MachineChecked.RiscV.Lift Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.Memcmp (bytesFrom_succ setWidth_inj pred_ofNat pred_ne memcmpVal_eq memcmpVal_ne)
open Rv64mc.ProofF.BytecodeNew (ReadOk)
open Rv64mc.GenF.Memcmp (Link tmpl)

/-- The `n` bytes from `a` in a window. -/
def Rd (a : Word) (n : Nat) : Prop :=
  (0x10000000 ≤ a.toNat ∧ a.toNat + n ≤ 0x78000000) ∨ (0xa0000000 ≤ a.toNat ∧ a.toNat + n ≤ 0xc0000000)

/-- `ReadOk`'s rounded range in a window puts the bytes themselves in it. -/
theorem rd_of_readOk {env : EnvH} {sp a : Word} {n : Nat} (h : ReadOk env sp a n) (hn : n ≠ 0) : Rd a n := by
  rcases h with h | ⟨h, -⟩
  · exact absurd h hn
  rw [inWindow_iff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := a.isLt; omega)] at h
  unfold Rd; omega

/-- The loop at its head with `k + 1` bytes left from `R .x10` and `R .x11`, in windows, whose comparison is the
whole one `V`; the memory and the registers the contract keeps as at the entry. -/
def LoopInv (top ret : Word) (regs : Reg → Word) (m : MachineState) (V : Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  M = m ∧ AbiRegs top regs R ∧ R .x1 = ret ∧ R .x12 = BitVec.ofNat 64 (k + 1) ∧ k + 1 < 2 ^ 64 ∧
    Rd (R .x10) (k + 1) ∧ Rd (R .x11) (k + 1) ∧
    memcmpVal (bytesFrom m (R .x10) (k + 1)) (bytesFrom m (R .x11) (k + 1)) = V

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link}

/-- **`memcmp` meets `MemcmpH`**, with no stack. -/
theorem total (hp : p[i]? = some (tmpl L)) (need : Nat) : MemcmpH env p i need := by
  rv_autoTH hp
  -- nothing to compare: nothing written, and zero
  · exact fun _ _ => rfl
  · rw [hc]; rfl
  -- the loop, with every byte left
  · obtain ⟨k, hn⟩ : ∃ k, (regs .x12).toNat = k + 1 :=
      ⟨(regs .x12).toNat - 1, by have : (regs .x12).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h); omega⟩
    have ha := rd_of_readOk hpre_5 (by omega)
    have hb := rd_of_readOk hpre_6 (by omega)
    refine Total.loop (LoopInv top ret regs m (memcmpVal (bytesFrom m (regs .x10) (regs .x12).toNat)
      (bytesFrom m (regs .x11) (regs .x12).toNat))) ?_ k _ _ ?_
    · intro k R M hI ih
      obtain ⟨rfl, hI⟩ := hI
      rv_introT hI
      rv_symTH hp
      all_goals try exact fun _ _ => rfl
      -- the bytes differ: their difference
      · rw [← hI_19, bytesFrom_succ, bytesFrom_succ,
          memcmpVal_ne fun h => hc (congrArg (BitVec.setWidth 64) h), BitVec.sub_eq_add_neg]
      -- equal, and bytes left: the next one
      · cases k with
        | zero => exact absurd (by decide) hc
        | succ k =>
          have h10 : (R .x10 + 1#64).toNat = (R .x10).toNat + 1 := toNat_add_ofNat (by omega)
          have h11 : (R .x11 + 1#64).toNat = (R .x11).toNat + 1 := toNat_add_ofNat (by omega)
          refine ih k _ _ (by omega) ⟨rfl, by unfold AbiRegs; and_intros <;> rfl, rfl, pred_ofNat k, by omega,
            by show Rd (R .x10 + 1#64) (k + 1); unfold Rd; omega,
            by show Rd (R .x11 + 1#64) (k + 1); unfold Rd; omega, ?_⟩
          rw [← hI_19, bytesFrom_succ M (R .x10) (k + 1), bytesFrom_succ M (R .x11) (k + 1),
            memcmpVal_eq (setWidth_inj hc_2)]
          rfl
      -- equal, and none left: zero
      · cases k with
        | zero => rw [← hI_19, bytesFrom_succ, bytesFrom_succ, memcmpVal_eq (setWidth_inj hc_2)]; rfl
        | succ k => exact absurd hc (pred_ne (by omega))
    · refine ⟨rfl, by unfold AbiRegs; and_intros <;> rfl, rfl, ?_, hn ▸ (regs .x12).isLt, hn ▸ ha, hn ▸ hb,
        ?_⟩
      · show regs .x12 = _
        rw [← hn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · show memcmpVal (bytesFrom m (regs .x10) (k + 1)) (bytesFrom m (regs .x11) (k + 1)) = _
        rw [hn]

/-- **`memcmp` of the faithful image meets `MemcmpH`**, at every stack. -/
theorem memcmp_image (env : EnvH) (need : Nat) : MemcmpH env (liftProg GenF.fns) GenF.Idx.Memcmp need :=
  total GenF.Memcmp.tmpl_eq need

end Rv64mc.ProofF.Mem.Memcmp

/-- info: 'Rv64mc.ProofF.Mem.Memcmp.memcmp_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Mem.Memcmp.memcmp_image
