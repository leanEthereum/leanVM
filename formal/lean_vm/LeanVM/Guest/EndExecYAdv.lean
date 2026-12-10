/-
  LeanVM.Guest.EndExecYAdv

  Facts of the guest's advice the hint track reads, decided by the kernel: every heap witness run's
  offset and length are small, and every run a hint writes or reads is nonempty.
-/

module

public import Statement.Data.AdviceHints
import all Statement.Data.AdviceHints
import LeanVM.Guest.Mode.HintsCtx
import LeanVM.Guest.B2C.KernelList
import Mathlib.Data.Nat.Notation
public import Statement.LeanVmGuest

/-!
# The advice's streams

`advHintOk h`: a heap witness run's offset and length are below `2^30`, a `KECCAK` hinted value's stream one of `freeStreams`. `adviceHints_ok`: every hint of the advice passes it. `posHintOk h`: the run a hint writes or
reads is nonempty, so its last cell bounds it (`runAt`); `hints_pos`: every hint the executor runs
passes it.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Prover.Exec

@[expose] public section

/-- The streams of the `KECCAK` hinted values, each entry two words (`honestPushes_free`). -/
def freeStreams : List String := ["wots_chain", "lx_sib", "lx_rand", "sp_rand", "sp_fors", "sp_sib", "sp_ctr"]

/-- What the hint track reads of an advice hint's constants: a heap witness run's bounds, a `KECCAK`
hinted value's stream. -/
def advHintOk : Hint → Bool
  | .witnessHeap _ _ lo len => Nat.blt (lo + len) (2 ^ 30)
  | .keccakFree name => freeStreams.contains name
  | _ => true

/-- The run a hint writes or reads is nonempty. -/
def posHintOk : Hint → Bool
  | .witnessStack _ _ len | .witnessHeap _ _ _ len | .fieldLimbs _ _ len => Nat.blt 0 len
  | .log2Ceil _ _ nbits _ | .bitDecompose _ _ nbits | .bitDecomposeExp _ _ nbits => Nat.blt 0 nbits
  | .digitDecomposeExp _ _ _ ndigits _ _ _ => Nat.blt 0 ndigits
  | .windowsExp _ _ _ _ _ count => Nat.blt 0 count
  | _ => true

end

public section

/-- Both checks of every hint of the advice, in one kernel walk (`ListK.allK`). -/
private theorem adviceHints_both :
    Data.adviceHints.all (fun p ↦ p.2.all fun h ↦ advHintOk h && posHintOk h) = true := by
  have h : ListK.allK Data.adviceHints
      (fun p ↦ ListK.allK p.2 (fun h ↦ advHintOk h && posHintOk h)) = true := by
    decide +kernel
  simpa only [ListK.allK_eq] using h

theorem adviceHints_ok : Data.adviceHints.all (fun p ↦ p.2.all advHintOk) = true := by
  have h := adviceHints_both
  simp only [List.all_eq_true, Bool.and_eq_true] at h ⊢
  exact fun p hp x hx ↦ (h p hp x hx).1

theorem adviceHints_pos : Data.adviceHints.all (fun p ↦ p.2.all posHintOk) = true := by
  have h := adviceHints_both
  simp only [List.all_eq_true, Bool.and_eq_true] at h ⊢
  exact fun p hp x hx ↦ (h p hp x hx).2

/-- **Every hint the executor runs on the guest's advice has a nonempty run.** -/
theorem hints_pos {adv : Advice} {C : Ctx} (hC : Ctx.of guestProgram adv = .ok C) (ha : adv.hints = Data.adviceHints)
    {pc : ℕ} (hpc : pc < 2 ^ guestProgram.logSize) : ∀ h ∈ (C.hints[pc]?).getD [], posHintOk h = true := by
  intro h hh
  rw [Mode.ctx_hints hC (ha ▸ Mode.adviceHints_incr) hpc, ha] at hh
  unfold Mode.hintsAt at hh
  split at hh
  · rename_i p hp
    exact List.all_eq_true.mp (List.all_eq_true.mp adviceHints_pos p (List.mem_of_find?_eq_some hp)) h hh
  · cases hh

end

end LeanVM.Guest.EndExec
