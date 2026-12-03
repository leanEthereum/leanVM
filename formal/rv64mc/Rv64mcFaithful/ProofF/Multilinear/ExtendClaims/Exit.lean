/-
  Rv64mcFaithful.ProofF.Multilinear.ExtendClaims.Exit

  **The exit** (labels 86 to 95): the saved registers restored, the frame freed, the return with
  `ExtendClaimsPost`.
-/

import Rv64mcFaithful.ProofF.Multilinear.ExtendClaims.Copy

namespace Rv64mc.ProofF.Multilinear.ExtendClaims

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Shared.Contracts (ClaimArrH capTo growsP claimCost extendP ExtendClaimsPre ExtendClaimsFail
  ExtendClaimsPost)
open Rv64mc.GenF.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45 (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needE : Nat} {top : Word}
  {R0 : Reg → Word} {m0 : MachineState} {cs : List (Model.StackWeightRust × E)} {claims : List ColumnClaim}
  {l : Model.LayoutRust} {cbs : List (List Hole)} {bc : Word} {lbs live own : List Hole} {τ : Nat}
  {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}

set_option rv_sym.heap true in
theorem exit86 (F : Fx env p i L needE top R0 m0 cs claims l cbs bc lbs live own τ) (h1 : R0 .x1 = ret)
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live own τ
      (extendP l claims (memNat m (regs .x10).toNat) cs.length)
      (ExtendClaimsPost cs claims l cbs bc lbs live own τ regs m r' m') m')
      (HeapW env live own XOut) ret top R0 m0 r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    {R : Reg → Word} {M : MachineState} (hI : Iexit env top R0 m0 cs claims l live own τ R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 172, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have ht := F.room
  obtain ⟨hnf, ⟨h2, hsv, hK, hF, hS, hcd⟩, g, lv, bufs, hA, hperm, hSC, hbufs, hhi, hcap⟩ := hI
  have hs := pro_saved (by omega) hK
  clear hK
  rv_introT h2
  rv_symTH hp stop [] with [hL]
  · exact hF
  · have hpre : preC l claims claims.length = claims.filterMap (Model.onStackRust l) := by
      unfold preC; rw [List.take_length]
    refine ⟨g, lv, hA, ⟨fun b hb ho =>
      hperm.mem_iff.2 (List.mem_append_right _ (List.mem_diff_of_mem hb ho)), fun b hb hbl => ?_⟩,
      fun ⟨c, hc, hcl⟩ => ?_, ⟨bufs, by rw [← hpre]; exact hSC, hperm, fun b hb => (hbufs b hb).1, ?_⟩,
      F.arr_at hF, F.lay_at hF⟩
    · rcases List.mem_append.1 (hperm.mem_iff.1 hb) with h | h
      · have := (hbufs b h).2 hbl
        have := spent_le (l := l) (claims := claims) (cap := memNat m0 (R0 .x10).toNat) (len := cs.length)
          (j := claims.length)
        omega
      · exact absurd ((List.diff_sublist live own).subset h) hbl
    · have := hnf c (by rw [List.take_length]; exact hc)
      omega
    · rw [hcap, ← hpre]; rfl

end Rv64mc.ProofF.Multilinear.ExtendClaims
