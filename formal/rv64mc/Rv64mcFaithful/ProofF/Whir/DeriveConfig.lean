/-
  Rv64mcFaithful.ProofF.Whir.DeriveConfig

  **`derive_config` meets `DeriveConfigC`** over any program holding its template (`total`), from
  `allocate_first_fit`'s, `grow_one`'s (`RawVec<usize>`, `(8, 8)`) and `halt`'s contracts, the image's allocator and
  the static data `derive_config` reads (`Table.data` in `env.data`, the slices inside `[staticLo, staticHi)`).

  The parts, in order: the prologue and the window test (`entry`, `Err` outside it), the table's entry and
  `folds = vec![6]` (`allocF`), `log_inv_rates = vec![r]` (`allocR`), the two first grows and the first level
  (`grow0`, `grow1`), the loop (`loop`: `loopA`, `loopB`, `loopC`, by induction on the levels left), the `Ok` (`exitP`)
  and the epilogue (`fin`).

  ## Main results

  * `loop`, `total`
-/

import Rv64mcFaithful.ProofF.Whir.DeriveConfig.LoopC
import Rv64mcFaithful.ProofF.Whir.DeriveConfig.Exit

namespace Rv64mc.ProofF.Whir.DeriveConfig

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Hyps (GrowOneSpecT)
open Rv64mc.GenF.Verifier.Whir.DeriveConfig (Link tmpl)

/-- **The loop**, from its head with `n` levels built to the exit's test. -/
theorem loop {env : EnvH} {p : Lprog (Op Reg) Reg} {i needG : Nat} {L : Link} {live : List Hole} {τ : Nat}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (E : Ent env p i needG L live τ Q ret top rest regs m) {b a : Nat} :
    ∀ k n R M, (a + 4) / 4 + 2 - n = k → n < (a + 4) / 4 + 2 → LS env live τ top ret regs m b a n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 254, ret, top⟩ :: rest, R, M⟩
  | 0, _, _, _, hk, hn, _ => absurd hk (by omega)
  | k + 1, n, R, M, hk, hn, hS =>
    loopA E (fun _ _ h => loopB E (fun _ _ h => loopC E (fun R' M' h' hlt => loop E k (n + 1) R' M' (by omega) hlt h')
      (fun _ _ h' => exitP E h') h) h) hS hn

/-- **`derive_config` meets `DeriveConfigC`** for any function with its template, at `208` bytes of stack above
`grow_one`'s. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hae : env.alloc = AllocEnv.image) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    (hT : L.d_c960_dba1010e.addr = 0xa0001928#64) (hdata : ∀ q ∈ data, q ∈ env.data)
    (hlo : env.staticLo.toNat ≤ 0xa0000bb8) (hhi : 0xa0001928 ≤ env.staticHi.toNat)
    (haff : AffSpecT env p L.allocateFirstFit.idx) {needG : Nat} (hgrow : GrowOneSpecT env 8 8 p L.growOne.idx needG)
    (hhalt : HaltH env p L.halt.idx) : DeriveConfigC env p i (208 + needG) := by
  intro live own τ Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨hP, hH⟩, hal⟩, hW⟩ := hpre
  obtain ⟨rfl, -⟩ := id hP
  have E : Ent env p i needG L live τ Q ret top rest regs m :=
    ⟨hp, hL, hae, hD, hT, hdata, hlo, hhi, haff, hgrow, hhalt, hra, hsp, by omega, hst, hP, hH, hal, hW, hstop, hk⟩
  exact entry E fun b a _ _ h => allocF E (fun _ _ h => allocR E (fun _ _ h => grow0 E (fun _ _ h =>
    grow1 E (fun _ _ h => loop E _ 2 _ _ rfl (by omega) h) h) h) h) h

end Rv64mc.ProofF.Whir.DeriveConfig

/-- info: 'Rv64mc.ProofF.Whir.DeriveConfig.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Whir.DeriveConfig.total
