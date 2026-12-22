module

public import ProverAsm.Bus.X64.Products.R.Facts
public import ProverAsm.Bus.X64.Products.BL.Cuts

/-!
# `gkr::prove_products_with`: what `BL`'s cuts carry

- `PB t`: what every cut of tree `t` carries, from its head on: `E`'s exit (`E.PBl`) but the
  `Leaves` of the trees before `t`, which their `build_layers` consumed, and with those trees'
  layers built (`LayersAt`, the `Vec`s at `672 + 24 t'`, ghosts `111 + 3 t'` on), the transcript as
  at the entry (`PsPre`, which `R`'s `PRt` needs);
- `LvG t`: from `c339` on, ghosts 90 to 100 are tree `t`'s `Leaves`' words; `LvG.cap4`: the
  `fours`' capacity (ghost 93) is below `2^63`, so `stop536` refutes directive 536.
-/

namespace ProverAsm.Bus.X64.Products.BL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64

@[expose] public section

/-- **At a cut of `BL` for tree `t`**: `Base`, the `Leaves`' ghosts, `D` below `64`, `IN_TASK`'s
address (ghost `taskG`, its byte the cut's region 24), at the runtime's `σ` (keeping the entry's live blocks) the pool ready,
the three clones done, the `Leaves` of the trees after `t` as at the entry, the transcript as at the
entry, and the layers of the trees before `t` (ghosts `111 + 3 t'` on: cap, pointer, length) those
of the product tree of their leaves. -/
structure PB [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell dtpoff : BitVec 64) (sc : Scratches) (a : ProductsArgs) (t : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop where
  base : Base m0 g d
  ones : OnesG a g
  D : (g 26).toNat = a.D
  D64 : a.D < 64
  inTask : g taskG = sc.tbs 0 + dtpoff
  rt : ∃ σ, RtAt rt σ0 m0 σ d ∧ (∀ b ∈ σ0.live, b ∈ σ.live) ∧ PoolReady σ T pool wp cell sc d.dmem ∧
    (∀ t' : Fin 3, E.CloneOk σ0 m0 σ d (g (E.blkG t')) (a.leaves t').ones) ∧
    (∀ t' : Fin 3, t < t'.val →
      LeavesAt d.dmem (off (reg m0 .rsi) (leavesBytes * t'.val)) (a.bufs t') (a.leaves t')) ∧
    PsPre σ (reg m0 .rdx) a.ps d.dmem ∧
    ∀ t' : Fin 3, t'.val < t →
      LayersAt σ0 m0 a σ d (g (111 + 3 * t'.val)) (g (112 + 3 * t'.val)) (g (113 + 3 * t'.val))
        (LeanVM.Prover.treeLayers a.D (a.P t'))

/-- **Tree `t`'s `Leaves`' words** (`lv`): ghost `90 + i` the word at `8 i` of its 96 bytes at the
entry. -/
def LvG (m0 : MachineData) (t : Nat) (g : Nat → BitVec 64) : Prop :=
  ∀ i < 11, g (90 + i) = word m0.dmem (off (reg m0 .rsi) (leavesBytes * t + 8 * i))

/-- **The `fours`' capacity** (ghost 93) is below `2^63`: a `Vec`'s. -/
theorem LvG.cap4 {m0 : MachineData} {t : Nat} {g : Nat → BitVec 64} (hlv : LvG m0 t g) {b : LeavesBufs}
    {l : LeafVecs} (hl : LeavesAt m0.dmem (off (reg m0 .rsi) (leavesBytes * t)) b l) :
    (g 93).toNat < 2 ^ 63 := by
  obtain ⟨-, ⟨⟨⟨cap, hu, -, -, -, hc, -⟩, -⟩, -⟩, -⟩ := hl
  rw [off_off] at hu
  have h3 := hlv 3 (by omega)
  rw [show 90 + 3 = 93 from rfl, show leavesBytes * t + 8 * 3 = leavesBytes * t + 24 by omega,
    word_of_usizeAt hu] at h3
  rw [h3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hc

end

end ProverAsm.Bus.X64.Products.BL
