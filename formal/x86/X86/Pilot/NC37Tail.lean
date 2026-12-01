module

public import X86.Pilot.NC37H8

/-!
# `induce_basis`' tables task: the query's tail

`TailP` from the callees' contracts (`tail_of`): `high`'s block (`toC167`, `toL180`), the products loop (`toC209`,
`fromC209`, by `Sym.loop` over `nH - j`), the slot's words and `free(what)` (`toA245`), the slot and the next query
(`toNext`).
-/

namespace X86.Pilot.NC37Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TensorModel
open X86.Code.F.New_call_ccde8afd

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **`TailP`**, from `__rust_alloc`'s, `try_map`'s and `free`'s contracts. -/
theorem tail_of {k : Nat} (hp : Placed code k)
    (hal : Spec (Labels.label allocL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (htm : Spec (Labels.label tryL) ReduceMap.Pre ReduceMap.Post)
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) : TailP k := by
  intro m hpre i p cL pL c2 p2 st hA
  refine Eventually.bind (toC167 hp hal hpre st hA) fun s1 h1 => ?_
  refine Eventually.bind (toL180 hp hpre s1 h1) fun s2 h2 => ?_
  have hl : Eventually (stepX) (A228 k m i p cL pL c2 p2 (reg s1.data .rax)) s2 :=
    Sym.loop (fun n s => ∃ j, n = nH m - j ∧ L180 k m i p cL pL c2 p2 (reg s1.data .rax) j s)
      (fun _ s ⟨j, hn, hL⟩ => (Eventually.bind (toC209 hp htm hpre s hL) fun s' hC =>
        fromC209 hp hfree hpre s' hC).mono fun s' h =>
          h.elim (fun h => .inr ⟨nH m - (j + 1), by have := hL.jn; omega, j + 1, rfl, h⟩) .inl) ⟨0, rfl, h2⟩
  exact Eventually.bind hl fun s3 h3 => Eventually.bind (toA245 hp hfree hpre s3 h3) fun s4 h4 => toNext hp hpre s4 h4

end

end

end X86.Pilot.NC37Model
