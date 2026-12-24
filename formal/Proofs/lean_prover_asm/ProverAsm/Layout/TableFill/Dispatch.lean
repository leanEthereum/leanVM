module

public import ProverX64V3Clmul.Runtime.DispKit.Spec

/-!
# `Table::fill`'s dispatch: lane B's kit

Each fill dispatches its job (`fillJob`) inline: `FillCtx::runs` calls `parallel::for_each_chunk`, which the
compiler inlines into the fill. From `__tls_get_addr`'s return to the block after `IN_TASK`'s clear, the code is the
pool's dispatch sequence (`IN_TASK` checked and set, `TOPOLOGY`, the inline path or `POOL`, the dispatch lock, the
job's words, the wake loop, `drain`, the join, the clear), which lane B's dispatch kit (`ProverX64V3Clmul.DispKit`)
proves for any site that gives its numbers (`DispSite`) and its walks' checks (`DispCode`, and `InlCode` for an
inline path that calls the trampoline).

`FillDispatchSpec code K`: the fill's code fits the kit at the site `K`. Then `fill_dispatch`: the kit's
`disp_specKIn` takes the machine from the head (`AtHeadK`) to the dispatch's end (`AtDoneK`) or a stop of `drain`'s or
the trampoline's (`Stp`, their contracts' stops), under those contracts: the dispatch's own panic calls are dead. A
separate proof gives each fill's `DispCode` and `InlCode` (its walks from
the site's directives).
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 ProverX64V3Clmul.DispKit

@[expose] public section

/-- **A fill's code fits the dispatch kit** at the site `K`: its walks' checks (`DispCode`, `InlCode`). -/
def FillDispatchSpec [Kraken.Labels] (code : List Directive) (K : DispSite) : Prop :=
  Nonempty (Σ' D : DispCode code K, InlCode code K D.rs)

/-- **A fill's dispatch**, from the kit (`disp_specKIn`): it stops only where its calls' contracts do (`Stp`). -/
theorem fill_dispatch [Host] {code : List Directive} {K : DispSite} (h : FillDispatchSpec code K) :
    ∃ (D : DispCode code K) (I : InlCode code K D.rs), ∀ Stp k c n Sd Si Sw Bf Val PreD PreI,
      DispSpecKIn Stp D I k c n Sd Si Sw Bf Val PreD PreI :=
  let ⟨⟨D, I⟩⟩ := h
  ⟨D, I, fun Stp k c n Sd Si Sw Bf Val PreD PreI => disp_specKIn Stp D I k c n Sd Si Sw Bf Val PreD PreI⟩

end

end ProverAsm.Layout.TableFill
