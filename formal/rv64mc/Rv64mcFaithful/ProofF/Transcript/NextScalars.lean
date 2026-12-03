/-
  Rv64mcFaithful.ProofF.Transcript.NextScalars

  **`verifier::transcript::Transcript::next_scalars` keeps its contract** (`NextScalarsC`,
  `Shared/Contracts/Transcript.lean`) on any program holding its faithful template (195 instructions, a frame of 160
  bytes), from the contracts of `Sponge::duplex` (`DuplexC`), `panic_fmt` (`AbortsH`), `allocate_first_fit`
  (`AffSpecT`), `halt` (`HaltH`), `do_reserve_and_handle` (`DoReserveSpecT`) and `HoleList::deallocate`
  (`DeallocSpecTC`). The entry's facts as numbers (`cx_of`, from `TranscSlotPre`); over a fixed ghost allocator
  (`run`), the entry to `Fst` (`entry_ok`), the allocation to the loop's head (`alloc_ok`), and the loop by induction
  on the scalars left: the read (`body_a`), the exhausted stream's exit (`err_exit`), the push and the grow
  (`body_b`).

  ## Main results

  * `cx_of`, `run`, `total`
-/

import Rv64mcFaithful.ProofF.Transcript.NextScalars.BodyA
import Rv64mcFaithful.ProofF.Transcript.NextScalars.BodyB
import Rv64mcFaithful.ProofF.Transcript.NextScalars.ErrExit
import Rv64mcFaithful.ProofF.Transcript.NextScalar

namespace Rv64mc.ProofF.Transcript.NextScalars

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Alloc.Hyps (DoReserveSpecT)
open Rv64mc.GenF.Verifier.Transcript.Transcript.NextScalars (Link tmpl)
open Rv64mc.ProofF.Runtime.FromElemOpt (unwritten_of)

/-- **The entry's facts as numbers**, from `TranscSlotPre` (`next_scalar`'s `fx_of` for the windows and the
apartness, `unwritten_of` for the regions outside the write set). -/
theorem cx_of {env : EnvH} {live bs : List Hole} {g : LHeap} {top : Word} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} (hW : WindowsH env top m) (hroom : env.stackLimit.toNat + 160 ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (h2 : regs .x2 = top) (hg : GhostOk env.alloc g live)
    (hP : TranscSlotPre env live bs (regs .x2) (regs .x11) (regs .x10) GenF.Layouts.ResultVecE.byteSize t m) :
    Cx env live bs top regs m := by
  obtain ⟨hbl, hTP, hoT, hoQ, hdS, hs8, hoS, hapA, hapQ, hapB⟩ := hP
  have F := NextScalar.fx_of hW (by omega) hal h2 hTP hdS hs8 hapA hapQ hapB
  exact ⟨hW, hroom, hal, F.a8, F.aw, F.ast, F.s8, F.sw, F.sst, F.sa, F.q8, F.qw, F.qs, F.qsa, F.qa, F.bsa, hbl,
    unwritten_of hg (by rw [h2]; exact F.ast) hoT, unwritten_of hg (by rw [h2]; exact F.qs) hoQ,
    unwritten_of hg (by rw [h2]; exact F.sst) hoS⟩

/-- **`next_scalars` over a fixed ghost allocator `g`**: from `TranscSlotPre` and `g` in memory below `τ`, the
contract's post, write set and stops. -/
theorem run {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hae : env.alloc = AllocEnv.image) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    {needD needA needR needF need : Nat} (hdup : DuplexC env p L.duplex.idx needD)
    (habort : AbortsH env p L.panicFmt.idx needA) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hH : HaltH env p L.halt.idx) (hres : DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needR)
    (hDe : DeallocSpecTC env p L.deallocate.idx needF) (hnD : 160 + needD ≤ need) (hnA : 160 + needA ≤ need)
    (hnR : 160 + needR ≤ need) (hnF : 160 + needF ≤ need) (g : LHeap) (live bs : List Hole) (τ : Nat)
    (t : Model.TState) :
    HoldsTH env p i need
      (fun regs m => TranscSlotPre env live bs (regs .x2) (regs .x11) (regs .x10)
        GenF.Layouts.ResultVecE.byteSize t m ∧ AllocAt env.alloc m g live ∧ g.list.hi ≤ τ)
      (fun regs m _ m' => Post env t bs live τ regs m m') (HeapW env live [] Out)
      (fun regs _ r' _ => r' .x10 = 2 ∧ (¬ Room env.alloc τ (collectP (regs .x12).toNat) ∨
        nextScalarsFail (regs .x12).toNat t)) := by
  intro Q ret top rest regs m ⟨⟨⟨h1, h2⟩, hstk, hst, ⟨hP, hAM, hτ⟩, hal⟩, hW⟩ hstop hk
  have C := cx_of hW (by omega) hal h2 hAM.1 hP
  have hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = 0xa0002008#64 := hL.d_ALLOCATOR.trans hD
  have eA : (0xa0002008#64 : Word).toNat = env.alloc.heap := by rw [(imgFacts hae).1]; rfl
  have hloop : ∀ n j, (regs .x12).toNat - j = n → ∀ R M, Hd env live bs τ 0xa0002008#64 ret top regs m t j R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 154, ret, top⟩ :: rest, R, M⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro j hn R M hH
      have hjn : j < (regs .x12).toNat := by
        obtain ⟨_, _, _, _, -, -, -, -, -, hjn, -⟩ := hH
        exact hjn
      exact body_a hp hL hdup habort C h2 (by omega) (by omega) hstop
        (fun _ _ hE => err_exit hp hL hae hDe eA C h2 (by omega) hk hE)
        (fun _ _ hPu => body_b hp hL hae hres C h2 (by omega) hstop hk
          (fun _ _ hH' => ih _ (by omega) (j + 1) rfl _ _ hH') hPu) hH
  exact entry_ok hp hL hdup habort C hP.2.1.1 hAM (by omega) (by omega) h1 h2 hst hstop hk
    fun _ _ hFst => alloc_ok hp hL hae hF hH hA8 eA hτ C h2 hstop hk (hloop _ 1 rfl) hFst

/-- **`Transcript::next_scalars` keeps its contract**, with `160` bytes of frame above each callee's need. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hae : env.alloc = AllocEnv.image) (hD : L.d_ALLOCATOR.addr = 0xa0002008#64)
    {needD needA needR needF need : Nat} (hdup : DuplexC env p L.duplex.idx needD)
    (habort : AbortsH env p L.panicFmt.idx needA) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hH : HaltH env p L.halt.idx) (hres : DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needR)
    (hDe : DeallocSpecTC env p L.deallocate.idx needF) (hnD : 160 + needD ≤ need) (hnA : 160 + needA ≤ need)
    (hnR : 160 + needR ≤ need) (hnF : 160 + needF ≤ need) :
    NextScalarsC env p i need := by
  intro t bs live own τ
  refine HoldsTH.of_forall
    (fun g => run hp hL hae hD hdup habort hF hH hres hDe hnD hnA hnR hnF g live bs τ t)
    fun _ _ _ _ ⟨⟨hown, hpre⟩, g, hat, _, hτ⟩ => ?_
  subst hown
  exact ⟨g, ⟨hpre, hat, hτ⟩, fun _ _ h => h, fun _ h => h, fun _ _ h => h⟩

end Rv64mc.ProofF.Transcript.NextScalars

/-- info: 'Rv64mc.ProofF.Transcript.NextScalars.alloc_ok' depends on axioms: [propext, Classical.choice,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Transcript.NextScalars.alloc_ok

/-- info: 'Rv64mc.ProofF.Transcript.NextScalars.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Transcript.NextScalars.total
