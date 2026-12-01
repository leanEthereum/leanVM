module

public import X86.Auto.TransportHost
public import X86.Pilot.GrowProgram

/-!
# `grow_amortized`, `verifier`'s copy, by transport with its callee renamed

`Grow_amortized_85c4b444` is `_64a997ee` (`lean_xmss`'s) with its symbol, three block labels and its callee renamed:
it calls `Finish_grow_e8932da2` where `_64a997ee` calls `Finish_grow_db4c5be0`, a copy with the same contract. The
reference copy's contract (`GrowAmortized.spec` at its walks) gives it, the callee's taken at the renamed label.
-/

namespace X86.Auto.TransportGrow

open X86.Auto.Transport X86.Pilot

@[expose] public section

/-- `_85c4b444`'s labels to `_64a997ee`'s. -/
def ρ : Ren := Ren.ofSwaps
  [(X86.Code.F.Grow_amortized_64a997ee.sym, X86.Code.F.Grow_amortized_85c4b444.sym),
   (".LGrow_amortized_64a997ee_3", ".LGrow_amortized_85c4b444_3"),
   (X86.Code.F.Finish_grow_db4c5be0.sym, X86.Code.F.Finish_grow_e8932da2.sym),
   (".LGrow_amortized_64a997ee_5", ".LGrow_amortized_85c4b444_5"),
   (".LGrow_amortized_64a997ee_6", ".LGrow_amortized_85c4b444_6")]

theorem code_ren : X86.Code.F.Grow_amortized_85c4b444.code.map (rD ρ.f) = X86.Code.F.Grow_amortized_64a997ee.code := by
  decide +kernel

theorem fg_ren : ρ.g X86.Code.F.Finish_grow_db4c5be0.sym = X86.Code.F.Finish_grow_e8932da2.sym := by decide +kernel

variable [XHostV] [AllocModel]

/-- **The contract** of the copy, placed anywhere, calling `Finish_grow_e8932da2`. -/
theorem spec {k : Nat} (hp : Placed X86.Code.F.Grow_amortized_85c4b444.code k)
    (hfg : Spec (Labels.label X86.Code.F.Finish_grow_e8932da2.sym) FinishGrow.Pre FinishGrow.Post) :
    Spec (Host.addrOf k) GrowAmortized.Pre GrowAmortized.Post :=
  have hfg' := callee_ren ρ (x := X86.Code.F.Finish_grow_db4c5be0.sym) (by rw [fg_ren]; exact hfg)
  spec_transport ρ code_ren hp fun hp' =>
    letI := renHostV ρ (by decide +kernel)
    GrowAmortized.spec hp' rfl GrowAmortized.wC rfl hfg'

/-- **`grow_amortized` (`verifier`'s copy) in the program**: the statement of `growAmortized3`, by transport. -/
theorem growAmortized3 (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Grow_amortized_85c4b444.offset) GrowAmortized.Pre GrowAmortized.Post :=
  spec (X86.Code.F.Grow_amortized_85c4b444.placed h)
    (Spec.at_entry (X86.Code.F.Finish_grow_e8932da2.placed h) X86.Code.F.Finish_grow_e8932da2.entry_at
      (finishGrow6 h hlibc))

end

end X86.Auto.TransportGrow
