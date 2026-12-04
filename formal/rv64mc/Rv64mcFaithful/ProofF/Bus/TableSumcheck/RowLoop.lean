/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.RowLoop

  **`table_sumcheck`'s rows loop** (labels 1101 to 1161, `campaign/faithful/maps/table_sumcheck.md`, `RW k`): by
  induction from `RW k`, each row through `rw_pre` and `rw_post`, to label 1167 with `RW m` (`m` the zip's length), or
  to label 1378 with `RE k` at the first `next_scalars` `Err`; the stops are the prefix's allocation's and
  `next_scalars`'.

  ## Main results

  * `rw_loop`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.RowPost

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- **The rows loop**: from `RW k` with `n + 1` rows left, to label 1167 with `RW m`, or to label 1378 with `RE j`
for the first row `j` whose `next_scalars` returns `Err`. -/
theorem rw_loop (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR_6.addr = 0xa0002008#64) (hF : AffSpecT env p L.allocateFirstFit.idx)
    (hH : HaltH env p L.halt.idx) {nM nN : Nat} (hMC : MemcpyGH env p L.memcpy.idx nM)
    (hNS : NextScalarsC env p L.nextScalars.idx nN) (hroomM : env.stackLimit.toNat + 0x240 + nM ≤ top.toNat)
    (hroomN : env.stackLimit.toNat + 0x240 + nN ≤ top.toNat)
    {Out : Word → Prop} {live : List Hole} {regs : Reg → Word} {m : MachineState} {c : Rf}
    (hc : RwH env top Out live c) (hx2 : regs .x2 = top) (hA : c.A = L.d_ALLOCATOR_6.hi + L.d_ALLOCATOR_6.lo)
    (hstopA : ∀ k (hk : k < c.Z.length) fr st r' m', r' .x10 = 2 ∧ 0 < c.Z[k].2 ∧
      ¬ Room env.alloc (rtau c k) (alignSize (16 * c.Z[k].2)) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstopN : ∀ k (hk : k < c.Z.length) rows t, rowsK c.pt c.Z c.t₁ k = some (rows, t) → ∀ fr st r' m',
      r' .x10 = 2 → (¬ Room env.alloc (rtau c k + allocP (GenF.Layouts.E.byteSize * c.Z[k].2))
        (collectP c.Z[k].1.width) ∨ nextScalarsFail c.Z[k].1.width t) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (herr : ∀ k (hk : k < c.Z.length) r' M' lv' lv t rows ebs pw pb,
      RE env Out live top ret regs m c k c.Z[k] r' M' lv' lv t rows ebs pw pb → At p i Q ret top rest 2756 r' M')
    (hdone : ∀ r' M' lv' t' rows' ebs', r' .x11 = BitVec.ofNat 64 c.Z.length →
      RW env Out live top ret regs m c c.Z.length r' M' lv' t' rows' ebs' → At p i Q ret top rest 2334 r' M') :
    ∀ n k, c.Z.length = k + n + 1 → ∀ r M lv t rows ebs,
      RW env Out live top ret regs m c k r M lv t rows ebs → At p i Q ret top rest 2202 r M
  | n, k, hn, r, M, lv, t, rows, ebs, hR => by
    have hk : k < c.Z.length := by omega
    have hrk := hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    refine rw_pre hp hL hae hDA hF hH hMC hroomM hc hx2 hA hk hR (hstopA k hk) fun r' M' pw pb hRP => ?_
    refine rw_post hp hL hNS hroomN hc hx2 hk hRP (hstopN k hk rows t hrk)
      (fun r' M' lv' => herr k hk r' M' lv' lv t rows ebs pw pb) ?_ ?_
    · intro r'' M'' lv'' t' rows' ebs' hk1 hRW
      match n, hn with
      | 0, hn => exact absurd hk1 (by omega)
      | n + 1, hn =>
        exact rw_loop hp hL hae hDA hF hH hMC hNS hroomM hroomN hc hx2 hA hstopA hstopN herr hdone n
          (k + 1) (by omega) r'' M'' lv'' t' rows' ebs' hRW
    · intro r'' M'' lv'' t' rows' ebs' hk1 h11 hRW
      exact hdone r'' M'' lv'' t' rows' ebs' h11 (hk1 ▸ hRW)

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.rw_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rw_loop

end Rv64mc.ProofF.Bus.TableSumcheck
