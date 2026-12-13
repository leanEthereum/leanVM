/-
  Guest.Functions.VerifySub.RhoLoop

  `verify_sub`'s copy of the table sumcheck's point into the Keccak reduction's point
  `verify_sub_loop0`: one coordinate a step.
-/

module

public import Guest.Data.NameStrings
public import Guest.Functions.Common.Atoms
public import Guest.Functions.Common.Basic
import Guest.Functions.Common.Vc
import Guest.Functions.Common.Find
import Guest.Functions.Tables.Basic
public import Guest.StmtsAppend
public import Guest.CoreData
import Guest.Vc
import Guest.Value.Bits

/-!
# `rho[x] = chi[x]` (`verify_sub_loop0`)

`verify_sub_loop0(x, g^τ, rho, chi)` at `x = g^j` reads `chi[x]` and writes it at `rho[x]`, then
calls itself at `x·g` while `x·g ≠ g^τ`. `rho_step`: an iteration's fact (`RhoB`) and the next
iteration's call; `rho_loop`: from `1` below `g^τ`, every coordinate `j < τ` copied.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Common.Parameters

@[expose] public section

/-- `verify_sub_loop0`'s body. -/
def rhoBody : List Stmt :=
  [.atom (.mul (.n 4) (.n 3) (.n 0)), .atom (.load (.n 5) (.n 4) 0),
    .atom (.mul (.n 6) (.n 2) (.n 0)), .atom (.load (.n 5) (.n 6) 0),
    .atom (.const (.n 7) (word 2 0)), .atom (.mul (.n 8) (.n 0) (.n 7)),
    .atom (.add (.n 9) (.n 8) (.n 1)), .atom (.const (.n 10) (word 2 0)),
    .atom (.mul (.n 11) (.n 0) (.n 10)),
    .callIf (.n 9) fn_idx% «verify_sub_loop0» [.n 11, .n 1, .n 2, .n 3], .ret []]

noncomputable def rhoCheck : Bool :=
  fnIs coreProgram (fn_idx% «verify_sub_loop0») ((List.range 4).map V.n) rhoBody

theorem rhoCheck_eq : rhoCheck = true := by decide +kernel

theorem rhoFound : ∃ fn : Fn, coreProgram.find? fn_idx% «verify_sub_loop0» = some fn ∧
    fn.params = (List.range 4).map V.n ∧ fn.body = rhoBody :=
  fnIs_sound rhoCheck_eq

/-- What an iteration at `x` gives: `rho[x] = chi[x]`. -/
def RhoB (rd : Reader) (rho chi x : E) : Prop :=
  ∃ v, LoadHolds rd (chi * x) 0 v ∧ LoadHolds rd (rho * x) 0 v

/-- **An iteration of `verify_sub_loop0`.** -/
theorem rho_step {rd : Reader} {N rho chi : E} (d : ℕ) (x : E)
    (h : coreProgram.relN rd (d + 1) fn_idx% «verify_sub_loop0» [x, N, rho, chi] []) :
    RhoB rd rho chi x ∧
      (x * gen + N ≠ 0 → coreProgram.relN rd d fn_idx% «verify_sub_loop0» [x * gen, N, rho, chi] []) := by
  revert h
  rw [Functions.relN_succ_iff_fnSem (coreProgram_find?_at (j := idx% «verify_sub_loop0») rfl)]
  vc [Functions.word_gen]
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
end LeanVM.Guest.Functions.VerifySub
