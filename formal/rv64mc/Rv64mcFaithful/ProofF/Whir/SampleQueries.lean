/-
  Rv64mcFaithful.ProofF.Whir.SampleQueries

  **`sample_queries` is total** (`SampleQueriesC`, `Whir/Contracts.lean`) over any program holding its template, the
  image's allocator and de Bruijn table (`Ent`), from the contracts of `allocate_first_fit`, `halt`,
  `capacity_overflow` and `Sponge::duplex` (`Whir.Pending.DuplexC`). The entry (`entry`), the result's buffer
  (`alloc_ok`), then the two loops (`loops`, by induction on the positions left: the outer body `outer`, the inner
  body `chunk` then `push`), every path ending at the exit (`fin`).

  ## Main results

  * `loops`, `total`
-/

import Rv64mcFaithful.ProofF.Whir.SampleQueries.Alloc
import Rv64mcFaithful.ProofF.Whir.SampleQueries.Push

namespace Rv64mc.ProofF.Whir.SampleQueries

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.GenF.Verifier.Whir.SampleQueries (Link tmpl)

/-- **The two loops**, from either head with `k` positions, by induction on the `count - k` left. -/
theorem loops {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needD : Nat} {t : Model.TState}
    {live : List Hole} {τ : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (E : Ent env p i L needD t live τ Q ret top rest regs m) (P : Word) (d : Nat) :
    ∀ n k, (regs .x13).toNat - k = n →
      (∀ R M, OI env t live τ top ret regs m P d k R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 156, ret, top⟩ :: rest, R, M⟩) ∧
      (∀ R M, II env t live τ top ret regs m P d k R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 210, ret, top⟩ :: rest, R, M⟩) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    refine ⟨fun R M h => ?_, fun R M h => ?_⟩
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hlt, -⟩ := h; omega
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hlt, -⟩ := h; omega
  | succ n ih =>
    intro k hk
    have hII := chunk E (push E (ih (k + 1) (by omega)).2 (ih (k + 1) (by omega)).1 (fin E))
    exact ⟨outer E hII, hII⟩

/-- **`sample_queries` is total**, over any program holding its template, for every stack of at least its frame
above `duplex`'s. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hae : env.alloc = AllocEnv.image) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    (hdA : L.d_c8_14ca7de5.addr = 0xa00003d0#64) (hdB : L.d_c64_b1d69b10.addr = 0xa0000643#64)
    (hmul : (0xa00003d0#64, 0x0218a392cd3d5dbf#64) ∈ env.data)
    (htab : ∀ k (h : k < 9), (0xa0000640#64 + BitVec.ofNat 64 (8 * k), tabW[k]) ∈ env.data)
    (haff : AffSpecT env p L.allocateFirstFit.idx) (hhalt : HaltH env p L.halt.idx)
    (hcov : AbortsH env p L.capacityOverflow.idx 0) {needD : Nat} (hdup : Pending.DuplexC env p L.duplex.idx needD)
    {need : Nat} (hn : 176 + needD ≤ need) : SampleQueriesC env p i need := by
  intro t live own τ Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨hP, hH⟩, hal⟩, hW⟩ := hpre
  obtain rfl := hP.1
  have E : Ent env p i L needD t live τ Q ret top rest regs m :=
    ⟨hp, hL, hae, hD, hdA, hdB, hmul, htab, haff, hhalt, hcov, hdup, hra, hsp, by omega, hst, hP, hH, hal, hW, hstop,
      hk⟩
  exact entry E (alloc_ok E (fun d R M h => (loops E (R .x20) d _ 0 rfl).1 R M h) (fin E))

end Rv64mc.ProofF.Whir.SampleQueries

/-- info: 'Rv64mc.ProofF.Whir.SampleQueries.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.SampleQueries.total
