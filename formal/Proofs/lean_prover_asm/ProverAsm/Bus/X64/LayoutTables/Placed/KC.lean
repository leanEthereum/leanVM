module

public import ProverAsm.Bus.X64.LayoutTables.Placed.Steps

/-!
# `placed`: the walks' conditions on `k` and `c`

The loop's branches test only `k` (ghost 2) and the index `c` (ghost 22). A condition of those alone has the same
value in an environment with nothing else (`envKC`, no labels), so a finite check over `k < 26` and `c < 9`
(`decide +kernel` on the conditions' literal) gives what a leaf's conditions say of `k` and `c` (`kc_of`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Placed

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- No labels. -/
@[instance_reducible] def noLabels : Kraken.Labels := ⟨fun _ => none⟩

/-- An environment with `k` as ghost 2 and `c` as every other ghost. -/
def envKC (kv cv : BitVec 64) : Env :=
  { regs := fun _ => 0, flags := ⟨false, false, false, false, false, false⟩, mem0 := ∅, regions := [],
    vars := fun i => if i = 2 then kv else cv }

/-- The conditions `cs` hold in `envKC`. -/
def condsKC (cs : List (SBool × Bool)) (kv cv : BitVec 64) : Bool :=
  cs.all fun p => @SBool.eval noLabels (envKC kv cv) p.1 == p.2

theorem allOf_all {α : Type} {P : α → Prop} {p : α → Bool} (hp : ∀ a, P a → p a = true) :
    ∀ {l : List α}, AllOf P l → l.all p = true
  | [], _ => rfl
  | a :: _, ⟨ha, hl⟩ => by simp only [List.all_cons, hp a ha, allOf_all hp hl, Bool.and_self]

/-- **What a leaf's conditions of `k` and `c` alone say**: `Q k c`, for `k < 26` and `c < cmax`, by a finite check.
`he` (by `rfl`) says the conditions read nothing but ghosts 2 and 22. -/
theorem kc_of [Kraken.Labels] {env : Env} {cs : List (SBool × Bool)} (h : CondsOk env cs)
    (he : CondsOk env cs = @CondsOk noLabels (envKC (env.vars 2) (env.vars 22)) cs) {cmax : Nat}
    {Q : Nat → Nat → Prop}
    (hQ : ∀ k < 26, ∀ c < cmax, condsKC cs (BitVec.ofNat 64 k) (BitVec.ofNat 64 c) = true → Q k c)
    {k c : Nat} (hk : k < 26) (hc : c < cmax) (h2 : env.vars 2 = BitVec.ofNat 64 k)
    (h22 : env.vars 22 = BitVec.ofNat 64 c) : Q k c := by
  have h' : @CondsOk noLabels (envKC (env.vars 2) (env.vars 22)) cs := he ▸ h
  rw [h2, h22] at h'
  exact hQ k hk c hc (allOf_all (fun p hp => by simp [hp]) h')

end

end ProverAsm.Bus.X64.LayoutTables.Placed
