module

public import ProverAsm.Bus.X64.Products.E.Facts
public import ProverAsm.Bus.X64.Products.R.Cuts

/-!
# `gkr::prove_products_with`: what `R`'s entry carries

`PRt`: what the layers' loop (`BL`) hands `R` at `rt` (`.LBB384_148`, directive 1207): `E`'s exit
(`E.PBl`) with the three trees' layers built (`LayersAt`, the `Vec`s at `672 + 24 t`, ghosts
`120 + 3 t` on) and the transcript as at the entry (`PsPre`).
-/

namespace ProverAsm.Bus.X64.Products.R

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64

@[expose] public section

/-- **At `rt`**, `R`'s entry: `Base`, the `Leaves`' ghosts, `D` below `64`, `IN_TASK`'s address and
its byte clear, at the runtime's `σ` (keeping the entry's live blocks) the pool ready, the three
clones done, the three `Leaves` as at the entry, the transcript as at the entry, and tree `t`'s
layers (ghosts `120 + 3 t`, `121 + 3 t`, `122 + 3 t`: cap, pointer, length) those of the product
tree of its leaves. -/
structure PRt [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell dtpoff : BitVec 64) (sc : Scratches) (a : ProductsArgs) (g : Nat → BitVec 64)
    (d : MachineData) : Prop where
  base : Base m0 g d
  ones : OnesG a g
  D : (g 26).toNat = a.D
  D64 : a.D < 64
  inTask : g 40 + (Kraken.Labels.label! E.dtp).toBitVec = sc.tbs 0 + dtpoff ∧ WordAt d.dmem (sc.tbs 0 + dtpoff) 1 0
  rt : ∃ σ, RtAt rt σ0 m0 σ d ∧ (∀ b ∈ σ0.live, b ∈ σ.live) ∧ PoolReady σ T pool wp cell sc d.dmem ∧
    (∀ t : Fin 3, E.CloneOk σ0 m0 σ d (g (E.blkG t)) (a.leaves t).ones) ∧
    (∀ t : Fin 3, LeavesAt d.dmem (off (reg m0 .rsi) (leavesBytes * t.val)) (a.bufs t) (a.leaves t)) ∧
    PsPre σ (reg m0 .rdx) a.ps d.dmem ∧
    ∀ t : Fin 3, LayersAt σ0 m0 a σ d (g (120 + 3 * t.val)) (g (121 + 3 * t.val)) (g (122 + 3 * t.val))
      (LeanVM.Prover.treeLayers a.D (a.P t))

end

end ProverAsm.Bus.X64.Products.R
