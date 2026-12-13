/-
  Guest.CoreMode.Fn.open_stacked.LqQDefs

  What `open_stacked` hands `level_queries` (`LqQ`, `LqW`): the statements.
-/

module

public import Guest.CoreMode.Fam.RefDefs
public import Guest.Functions.Opening.Interface
public import Guest.Functions.Whir.HelperTables
public import Guest.ExpTables
public import Guest.WalkWindows

namespace LeanVM.Guest.EndExec

open Common.Parameters LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open Common.Parameters (gen)

@[expose] public section

/-- **A level's records at an instance of `level_queries`**, a row of `lqTable`: its queries' records decode their
positions and its tables are the split tables. -/
def LqQ (r : Ref) (J : Inst) : Prop :=
  ∀ f σ bufs kids, J.t = .node f σ bufs kids → ∀ e ∈ Functions.Whir.lqTable, e.1 = f →
    Functions.QueryRecsOk r.img.read (σ (.n 3)) e.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2.1 ∧
      Functions.SplitTabs r.img.read (σ (.n 5))

/-- **A level's window pointers at an instance of `level_queries`**, a row of `lqTable`: each record's window
pointer, if read, names path windows. -/
def LqW (r : Ref) (J : Inst) : Prop :=
  ∀ f σ bufs kids, J.t = .node f σ bufs kids → ∀ e ∈ Functions.Whir.lqTable, e.1 = f →
    Functions.QWins r.img.read (e.2.2.2.2.2.1 - e.2.2.2.2.2.2.1) (σ (.n 3)) (gen ^ (e.2.1 - 1))

end

end LeanVM.Guest.EndExec
