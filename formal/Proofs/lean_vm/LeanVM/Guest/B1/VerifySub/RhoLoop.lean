/-
  LeanVM.Guest.B1.VerifySub.RhoLoop

  `verify_sub`'s copy of the table sumcheck's point into the Keccak reduction's point
  `verify_sub_loop0`: one coordinate a step.
-/

module

public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Common.Atoms
public import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Tables.Basic
public import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.CoreData
import LeanVM.Guest.Vc
import LeanVM.Guest.Value.Bits

/-!
# `rho[x] = chi[x]` (`verify_sub_loop0`)

`verify_sub_loop0(x, g^τ, rho, chi)` at `x = g^j` reads `chi[x]` and writes it at `rho[x]`, then
calls itself at `x·g` while `x·g ≠ g^τ`. `rho_step`: an iteration's fact (`RhoB`) and the next
iteration's call; `rho_loop`: from `1` below `g^τ`, every coordinate `j < τ` copied.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- What an iteration at `x` gives: `rho[x] = chi[x]`. -/
def RhoB (rd : Reader) (rho chi x : E) : Prop :=
  ∃ v, LoadHolds rd (chi * x) 0 v ∧ LoadHolds rd (rho * x) 0 v

/-- **An iteration of `verify_sub_loop0`.** -/
theorem rho_step {rd : Reader} {N rho chi : E} (d : ℕ) (x : E)
    (h : coreProgram.relN rd (d + 1) fn_idx% «verify_sub_loop0» [x, N, rho, chi] []) :
    RhoB rd rho chi x ∧
      (x * gen + N ≠ 0 → coreProgram.relN rd d fn_idx% «verify_sub_loop0» [x * gen, N, rho, chi] []) := by
  revert h
  rw [B1.relN_succ_iff_fnSem (coreProgram_find?_at (j := idx% «verify_sub_loop0») rfl)]
  vc [B1.word_gen]
  rintro ⟨v, l1, l2, -, hn, -⟩
  exact ⟨⟨v, l1, l2⟩, hn⟩

/-- **`verify_sub_loop0` from `1` below `g^n`**: every coordinate `j < n` copied. -/
theorem rho_loop {rd : Reader} {rho chi : E} {n : ℕ} (hn0 : 0 < n) (hn : n < 2 ^ 62)
    (h : coreProgram.Rel rd fn_idx% «verify_sub_loop0» [1, gen ^ n, rho, chi] []) :
    ∀ j < n, RhoB rd rho chi (gen ^ j) := by
  rw [← pow_zero gen] at h
  obtain ⟨m, -, hN, hall⟩ := Tables.tb_loop_sound (B := RhoB rd rho chi)
    (fun d x hx => rho_step d x hx) 0 h
  have hm : n ≤ m := by
    by_contra hc
    have := gen_pow_inj (by omega) (by omega) hN
    omega
  intro j hj
  exact hall j (by omega) (by omega)

end
end LeanVM.Guest.B1.VerifySub
