module

public import Elf.X64.Sym.Cfg.Cut

/-!
# The fills' block closures: an edge's ghosts

An edge's ghosts `gOf σ env`, checked by `decide` on `σ`: `svKeep σ l`, the ghosts `l` kept (`gOf_svKeep`);
`svIs σ l`, the ghosts `l` the expressions it says (`gOf_svIs`).
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The ghosts `l` an edge keeps. -/
def svKeep (σ : List (Nat × Sym)) (l : List Nat) : Bool := l.all fun x => sv σ x == .var x

/-- The ghosts `σ` gives are the expressions `l` says. -/
def svIs (σ : List (Nat × Sym)) (l : List (Nat × Sym)) : Bool := l.all fun q => sv σ q.1 == q.2

section
variable [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env}

/-- **A ghost an edge keeps.** -/
theorem gOf_svKeep {l : List Nat} (h : svKeep σ l = true) {x : Nat} (hx : x ∈ l) :
    gOf σ env x = env.vars x := by
  unfold gOf
  rw [beq_iff_eq.mp (List.all_eq_true.mp h x hx)]
  rfl

/-- **A ghost an edge sets.** -/
theorem gOf_svIs {l : List (Nat × Sym)} (h : svIs σ l = true) {x : Nat} {e : Sym} (hx : (x, e) ∈ l) :
    gOf σ env x = e.eval env := by
  unfold gOf
  rw [beq_iff_eq.mp (List.all_eq_true.mp h _ hx)]

end

end

end ProverAsm.Layout.FillJob.Block
