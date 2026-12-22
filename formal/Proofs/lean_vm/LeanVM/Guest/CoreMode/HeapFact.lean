/-
  LeanVM.Guest.CoreMode.HeapFact

  The heap check's facts, one at a time: what each says, and the pass's state as a set of them.
-/

module

import LeanVM.Guest.TrieFacts
public import LeanVM.Guest.CoreMode.HeapCInv

/-!
# The heap check's facts, one at a time

The heap pass's state (`CSt`, `HeapC.lean`) is a set of facts about a path at a site: cells and runs written, pointer
facts, words stored, values' monomials, sums, loads' sources, equations, runs at words, guarantees under selectors.
A local certificate names them one by one: a read cites a few, each justified once where it is established, and the
order, residual and path facts its witness uses (pairs of cells, not in the state). `HFact` is one fact,
`HFact.Holds rd W σ` what it says at a valuation `σ`, memory `rd` and written set `W` (its clause of `StOk`,
`HeapCInv.lean`, or of `FOk`, `CRes.Holds`, `CCond.Holds`).

* `HFact.Holds.mono`: a fact holding for `W` holds for any larger written set, so a fact established at a position
  holds at every later position of the path.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory
open LeanVM.Guest.Exec (Trie)
open LeanVM.Guest.Check (getF setF)

@[expose] public section

/-- **A fact of the heap pass**: one entry of its state (`CSt`), or an order, residual or path fact. -/
inductive HFact where
  /-- The cell `c` written (a write event or a precondition, `CSt.sc`). -/
  | w (c : CCell)
  /-- The run `R` written (`CSt.rs`). -/
  | run (R : PRun)
  /-- The cells at the offsets `offs` past the word at `c` written (a pointer fact, `CSt.pf`). -/
  | ptr (c : CCell) (offs : List ℕ)
  /-- The cells at the offsets `offs` past the word at each cell of `R` written (a pointer run, `CSt.pr`). -/
  | ptrRun (R : PRun) (offs : List ℕ)
  /-- The word `m` stored at the cell `c` (`CSt.sv`). -/
  | sv (c m : CCell)
  /-- Value `k`'s word is the monomial `c`'s (an environment row, `CSt.env`). -/
  | env (k : ℕ) (c : CCell)
  /-- Value `k`'s word is the sum of `a`'s and `b`'s (`CSt.ad`). -/
  | sum (k : ℕ) (a b : CCell)
  /-- Value `k`'s word is the word at the cell `c` (`CSt.src`). -/
  | src (k : ℕ) (c : CCell)
  /-- `a` and `b` one word (a kept equation, `CSt.eqs`). -/
  | eq (a b : CCell)
  /-- The run `R` at the word stored at `c` written (`CSt.dq`). -/
  | dq (c : CCell) (R : PRun)
  /-- A dispatch's arms' guarantees under its selector (`CSt.cd`). -/
  | cd (e : CdE)
  /-- `a`'s exponent below `b`'s, both existing (an order fact, `LtF`). -/
  | lt (a b : CCell)
  /-- The cell `c` in the run `R` (a residual `sub`). -/
  | sub (c : CCell) (R : PRun)
  /-- The run `Q` inside the run `R` (a residual `subR`). -/
  | subR (Q R : PRun)
  /-- A branch condition (the path's). -/
  | cond (c : CCond)
  /-- The cell `c` written, the word at it value `v - 1`'s if `v ≠ 0` (a written cell with its word). -/
  | wv (c : CCell) (v : ℕ)
  /-- The word of `c` has an exponent (a side of an order fact, or alone). -/
  | ex (c : CCell)
  /-- The fact `f` where the branch condition `c` holds (a fact under a conditional call's guard). -/
  | imp (c : CCond) (f : HFact)

section

variable (rd : Reader) (W : K → Prop) (σ : Val)

/-- **What a fact says** at the valuation `σ`, the memory `rd` and the written addresses `W`. -/
def HFact.Holds : HFact → Prop
  | .w c => W (c.addr σ)
  | .run R => RunF W (vw σ) R.base R.stride R.lo R.hi
  | .ptr c offs => ∀ x, PtrSet rd (c.addr σ) offs x → W x
  | .ptrRun R offs => ∀ a, RunSet (vw σ) R.base R.stride R.lo R.hi a → ∀ x, PtrSet rd a offs x → W x
  | .sv c m => rd (c.addr σ) = some (m.valW (vw σ))
  | .env k c => σ (V.n k) = c.val σ
  | .sum k a b => σ (V.n k) = a.valW (vw σ) + b.valW (vw σ)
  | .src k c => rd (c.addr σ) = some (σ (V.n k))
  | .eq a b => a.valW (vw σ) = b.valW (vw σ)
  | .dq c R => ∀ w, rd (c.addr σ) = some w → ∀ x, RunSetB (vw σ) w R.base R.stride R.lo R.hi x → W x
  | .cd e => ∀ j a, nth e.arms j = some a → e.mx.valW (vw σ) = ofK (addressOfIndex j) → CdAOk rd W σ a
  | .lt a b => LtF (vw σ) a b
  | .sub c R => RunSet (vw σ) R.base R.stride R.lo R.hi (c.addr σ)
  | .subR Q R => ∀ x, RunSet (vw σ) Q.base Q.stride Q.lo Q.hi x → RunSet (vw σ) R.base R.stride R.lo R.hi x
  | .cond c => c.Holds σ
  | .wv c v => W (c.addr σ) ∧ ∀ k, v = k + 1 → rd (c.addr σ) = some (σ (V.n k))
  | .ex c => ∃ y, rep (c.valW (vw σ)) = some y
  | .imp c f => c.Holds σ → f.Holds

end

section

variable {rd : Reader} {W W' : K → Prop} {σ : Val}

/-- **A fact holds in any larger written set.** -/
theorem HFact.Holds.mono (hw : ∀ x, W x → W' x) : ∀ {f : HFact}, f.Holds rd W σ → f.Holds rd W' σ
  | .w _, h => hw _ h
  | .run _, h => fun x hx ↦ hw _ (h x hx)
  | .ptr .., h => fun x hx ↦ hw _ (h x hx)
  | .ptrRun .., h => fun a ha x hx ↦ hw _ (h a ha x hx)
  | .sv .., h | .env .., h | .sum .., h | .src .., h | .eq .., h => h
  | .dq .., h => fun w hr x hx ↦ hw _ (h w hr x hx)
  | .cd e, h => fun j a ha hj ↦
      CdOk.mono hw (cd := [e]) (fun e' he' ↦ by rw [List.mem_singleton.mp he']; exact h) e List.mem_cons_self j a ha hj
  | .lt .., h | .sub .., h | .subR .., h | .cond _, h | .ex _, h => h
  | .wv .., h => ⟨hw _ h.1, h.2⟩
  | .imp .., h => fun hc ↦ HFact.Holds.mono hw (h hc)

end

end

end LeanVM.Guest.CoreMode
