/-
  Rv64mcFaithful.ProofF.Whir.SubspaceRoots.Inner

  `subspace_roots`' inner loop (`Total.loop` on the words left), from its head (index 448, `InnerI i j`) to its head
  again (`InnerI i (j + 1)`) or to the tail (index 964, `TailI i`): one word `v` of the layer rewritten to
  `v.square() + root * v` with `clmul` inlined. The executor runs in six stretches, naming between them the loaded
  word, its reversal (`reverse_net`), the reversed operands' low product (`Model.clmulLow`), its reversal, and the
  new word (`baseMul_rev`, `kSquare_sqV`, `step_bits`).

  ## Main results

  * `inner`
-/

import Rv64mcFaithful.ProofF.Whir.SubspaceRoots.Defs
import Rv64mc.TacticH.SymTH
import Rv64mc.Proof.Field.Reverse
import Rv64mc.Proof.Field.ClmulLow

namespace Rv64mc.ProofF.Whir.SubspaceRoots

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.GenF.Verifier.Whir.SubspaceRoots (Link tmpl)
open Rv64mc.ProofF.Whir.SubspaceAt (total_upd ofNat_inj live_in_heap le_alignSize subK)

set_option maxHeartbeats 2600000 in -- six executor stretches per word, clmul inlined and the square named between
set_option maxRecDepth 8192 in
set_option rv_sym.heap true in
theorem inner {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {live : List Hole} {τ : Nat} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} (hW : WindowsH env (regs .x2) m)
    (hlim : env.stackLimit.toNat + 0x1d0 ≤ (regs .x2).toNat) (hal : (regs .x2).toNat % 16 = 0) {k : Nat}
    (htail : ∀ R M, TailI env L live τ regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 964, ret, regs .x2⟩ :: rest, R, M⟩) :
    ∀ d R M, (∃ j, j + d = (regs .x11).toNat - k ∧ InnerI env L live τ regs m k j R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 448, ret, regs .x2⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) _ fun d R M hI ih => ?_
  obtain ⟨j, hjd, rcap, rp, lp, g, X, w0, w1, w2, w3, w4, w5, hk, hj, hC, h2, h7, h6, h20, h21, h18, h27, h26, h8,
      hmem⟩ := hI
  have hmem0 := hmem
  obtain ⟨hF, hS, hcode, hRW, hLW, hlly, hlr, hcr, hH, hn0, hn28, hrp8, hlp8⟩ := id hC
  simp only [spR, itC, itcList, outC, outList, stores, tmpL] at h2 hmem
  obtain ⟨hl1, hl2⟩ := st_len (regs .x11).toNat k
  obtain ⟨hA, hrf, hlf, hhi⟩ := hH
  have hlb := le_alignSize (8 * (regs .x11).toNat)
  obtain ⟨eq, hqb⟩ := heap_word hA (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (j := j) (by omega)
  have hlh := live_in_heap hA (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [Hole.stop] at hlh
  have htop := hW.heapEnd_le
  have hbot := hW.heap_ge
  have hsl := hW.stackLimit_ge
  have hl := env.layout
  have hqs : (lp + BitVec.ofNat 64 (8 * j)).toNat + 8 ≤ (regs .x2).toNat - 0x1d0 := by omega
  have e0 : (midLayer (regs .x11).toNat k j).length = (st (regs .x11).toNat k).2.length := midLayer_length ..
  have hv : M.getMem (lp + BitVec.ofNat 64 (8 * j)) = ((st (regs .x11).toNat k).2[j]'(by omega)).toBitVec := by
    rw [hLW j (by omega), midLayer_get _ _ _ _ (by omega), ite_eq_right (by omega)]
  have tq : inWindow (lp + BitVec.ofNat 64 (8 * j)) 8 = true :=
    (inWindow_iff (w := 8)).2 (.inl ⟨by rw [eq]; omega, by rw [eq]; omega⟩)
  have taq : (lp + BitVec.ofNat 64 (8 * j)).toNat % 8 = 0 := by rw [eq]; omega
  have tsq : (lp + BitVec.ofNat 64 (8 * j)).toNat < env.staticLo.toNat ∨
      env.staticHi.toNat ≤ (lp + BitVec.ofNat 64 (8 * j)).toNat := .inl (by rw [eq]; omega)
  have hR := And.intro h2 (And.intro h7 (And.intro h21 (And.intro h18 (And.intro h27 (And.intro h26
    (And.intro h8 (And.intro h6 h20)))))))
  rv_introT hR
  set v := ((st (regs .x11).toNat k).2[j]'(by omega)).toBitVec with hvdef
  set rt := (rootOf (regs .x11).toNat k).toBitVec with hrtdef
  rv_symTH hp stop [452] with [hlim]
  refine total_upd .x23 (v := v) (by rv_mem; exact hv) ?_
  rv_symTH hp stop [694] with [hlim]
  refine total_upd .x11 (v := v.reverse) ?_ ?_
  · rv_mem
    rw [← Rv64mc.Spec.Field.reverse_net v]
    simp only [Rv64mc.Spec.Field.swapBits, Rv64mc.Spec.Field.bswap]
  rv_symTH hp stop [812] with [hlim]
  refine total_upd .x11 (v := Model.clmulLow rt.reverse v.reverse) ?_ ?_
  · rv_mem
    simp only [Model.clmulLow, Rv64mc.Proof.Field.ClmulLow.classMask_0, Rv64mc.Proof.Field.ClmulLow.classMask_1,
      Rv64mc.Proof.Field.ClmulLow.classMask_2, Rv64mc.Proof.Field.ClmulLow.classMask_3]
    ac_rfl
  rv_symTH hp stop [902] with [hlim]
  refine total_upd .x11 (v := (Model.clmulLow rt.reverse v.reverse).reverse) ?_ ?_
  · rv_mem
    rw [← Rv64mc.Spec.Field.reverse_net (Model.clmulLow rt.reverse v.reverse)]
    simp only [Rv64mc.Spec.Field.swapBits, Rv64mc.Spec.Field.bswap]
  rv_symTH hp stop [956] with [hlim]
  refine total_upd .x10 (v := (Rv64mc.Proof.Whir.SubspaceAtW.step (rootOf (regs .x11).toNat k)
    ((st (regs .x11).toNat k).2[j]'(by omega))).toBitVec) ?_ ?_
  · rv_mem
    rw [← Rv64mc.Proof.Whir.SubspaceAtW.step_bits, show ∀ b, Model.reduce (Model.spread b) = Model.kSquare b from
      fun _ => rfl, ← hvdef, ← hrtdef, baseMul_rev, Rv64mc.ProofF.Whir.SubspaceAt.kSquare_sqV]
    simp only [redH, Rv64mc.ProofF.Whir.SubspaceAt.sqV, Rv64mc.ProofF.Whir.SubspaceAt.sqH,
      Rv64mc.ProofF.Whir.SubspaceAt.sqL, Model.spreadTail, Model.spreadStep, Model.clmulLow,
      Rv64mc.Proof.Field.ClmulLow.classMask_0, Rv64mc.Proof.Field.ClmulLow.classMask_1,
      Rv64mc.Proof.Field.ClmulLow.classMask_2, Rv64mc.Proof.Field.ClmulLow.classMask_3]
    ac_rfl
  rv_symTH hp stop [448, 964] with [hlim]
  all_goals
    have hqa : ∀ a, spR (regs .x2) ≤ a → a ≠ lp + BitVec.ofNat 64 (8 * j) := fun a ha e => by
      rw [e, spR, BitVec.le_def, subK (k := 0x1d0) rfl (by omega)] at ha; omega
  · -- the next word
    have hj1 : j + 1 < (regs .x11).toNat - k := by
      rw [BitVec.add_assoc, BitVec.add_right_inj, ← BitVec.ofNat_add] at hc
      have : 8 * j + 8 ≠ 8 * ((regs .x11).toNat - k) := fun h => hc (by rw [h])
      omega
    refine ih (d - 1) _ _ (by omega) ⟨j + 1, by omega, rcap, rp, lp, g, X, _, _, _, _, _, _, hk, hj1,
      common_store (by omega) hC ?_ ?_, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun a ha => (MachineState.getMem_setMem_ne (hqa a ha)).trans
        ((stores_congr hmem0 (tmpL _ _ _ _ _ _) a ha).trans (stores_overwrite (tmpL_fst ..) _ a))⟩
    · rv_frameTH
    · simp only [MachineState.code_setMem]
    · show lp + BitVec.ofNat 64 (8 * j) + 8#64 = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * j + 8 = 8 * (j + 1) by omega]
  · -- the layer rewritten
    have hj1 : j + 1 = (regs .x11).toNat - k := by
      rw [BitVec.add_assoc, BitVec.add_right_inj, ← BitVec.ofNat_add] at hc
      have := ofNat_inj (by omega) (by omega) hc
      omega
    have hml : midLayer (regs .x11).toNat k (j + 1) =
        (st (regs .x11).toNat k).2.map (Rv64mc.Proof.Whir.SubspaceAtW.step (rootOf (regs .x11).toNat k)) := by
      simp only [midLayer, hj1, ← hl2, List.take_length, List.drop_length, List.append_nil]
    refine htail _ _ ⟨rcap, rp, lp, g, X, _, _, _, _, _, _, hk, hml ▸ common_store (by omega) hC ?_ ?_, rfl, rfl,
      rfl, rfl, rfl, rfl,
      fun a ha => (MachineState.getMem_setMem_ne (hqa a ha)).trans
        ((stores_congr hmem0 (tmpL _ _ _ _ _ _) a ha).trans (stores_overwrite (tmpL_fst ..) _ a))⟩
    · rv_frameTH
    · simp only [MachineState.code_setMem]

end Rv64mc.ProofF.Whir.SubspaceRoots
