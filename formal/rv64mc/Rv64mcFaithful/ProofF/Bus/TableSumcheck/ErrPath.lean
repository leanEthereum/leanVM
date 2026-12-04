/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.ErrPath

  **`table_sumcheck` returning `sumcheck`'s `Err`** (labels 93 to 137, 1515 to 1535): the tag tested, the error's
  words stored to the output slot, the options' buffer freed, and the epilogue's return.

  ## Main results

  * `sc_err_path`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.ScTag

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- **Labels 93 to 137, 1515 to 1535**, `sumcheck`'s `Err`: with its tag `-1` at the frame's `0x198`, the slot
gets `-1` and the error's words (the frame's `0x1a0`, `0x1a8`), the options' block is freed when `n > 0`, and the
run returns through `epi` with any `spec` of the final memory and the drift's `PostRel` at the final live set. -/
theorem sc_err_path (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA : L.d_ALLOCATOR_14.addr = 0xa0002008#64) (hDA8 : L.d_c48_17b0761f_at8.addr = 0xa0002010#64) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hroom : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat)
    (h16 : top.toNat % 16 = 0)
    {Out : (Reg → Word) → MachineState → Word → Prop} {live own lv : List Hole} {τ τ' D : Nat}
    {spec : (Reg → Word) → MachineState → List Hole → Prop} {regs : Reg → Word} {m M : MachineState}
    (hM : Mx env (Out regs m) live lv τ' top ret regs m M) (hx2 : regs .x2 = top) (hl : ∀ b ∈ live, b ∈ lv)
    (hOs : ∀ y, Out regs m y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat) ∧
      ¬ (env.alloc.heap ≤ y.toNat ∧ y.toNat < env.alloc.heap + env.alloc.statSize) ∧
      (¬ (env.alloc.bottom ≤ y.toNat ∧ y.toNat < env.alloc.top) ∨ ∃ b ∈ live, b.Mem y.toNat))
    {n : Nat} {q : Word} (hn : n ≤ 0x0555555555555555)
    (hbO : 0 < n → (⟨q.toNat, alignSize (24 * n)⟩ : Hole) ∈ lv ∧
      (⟨q.toNat, alignSize (24 * n)⟩ : Hole) ∉ live)
    {slot : Word} (hsl : M.getMem (top + 18446744073709551080#64) = slot)
    (hst : top.toNat ≤ slot.toNat ∨ ∃ b ∈ live, b.addr ≤ slot.toNat ∧ slot.toNat + 24 ≤ b.addr + b.size)
    (hsw : slot.toNat + 24 ≤ 2 ^ 64) (hsa : slot.toNat % 8 = 0) (w0 : inWindow slot 8 = true)
    (w8 : inWindow (slot + 8#64) 8 = true) (w16 : inWindow (slot + 16#64) 8 = true)
    (hO0 : Out regs m slot) (hO8 : Out regs m (slot + 8#64)) (hO16 : Out regs m (slot + 16#64))
    (htag : M.getMem (top + 18446744073709551448#64) = 18446744073709551615#64)
    {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551040#64) (h18 : r .x18 = BitVec.ofNat 64 n)
    (h26 : r .x26 = q)
    (hk : ∀ r' m', HoldsTH.post env (fun _ _ r' m' => HeapPost env.alloc live own τ D (spec r' m') m')
      (HeapW env live own Out) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hpost : ∀ lv' M', (n = 0 → lv' = lv) → (0 < n → lv' = lv.erase ⟨q.toNat, alignSize (24 * n)⟩) →
      Mx env (Out regs m) live lv' τ' top ret regs m M' → M'.getMem slot = 18446744073709551615#64 →
      M'.getMem (slot + 8#64) = M.getMem (top + 18446744073709551456#64) →
      M'.getMem (slot + 16#64) = M.getMem (top + 18446744073709551464#64) →
      PostRel live own τ D lv' ∧ ∀ r', spec r' M' lv') :
    At p i Q ret top rest 186 r M := by
  refine sc_tag hp hM.2.2.2.2.1 (by omega) h16 h2 htag fun r1 e2 e10 e9 e11 e18 e26 => ?_
  refine sc_err hp hL hae hDA hDA8 hDe hroom h16 hM hx2 hl hOs hn hbO hsl hst hsw hsa w0 w8 w16 hO0 hO8 hO16
    e2 (e18.trans h18) (e26.trans h26) fun r' M' lv' f2 f0 fp hM' s0 s8 s16 => ?_
  obtain ⟨hrel, hs⟩ := hpost lv' M' f0 fp hM' (s0.trans e10) (s8.trans e9) (s16.trans e11)
  exact epi hp hL (by omega) h16 hx2 hk f2 hM' hrel hs

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.sc_err_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sc_err_path

end Rv64mc.ProofF.Bus.TableSumcheck
