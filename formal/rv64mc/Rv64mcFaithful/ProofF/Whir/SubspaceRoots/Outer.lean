/-
  Rv64mcFaithful.ProofF.Whir.SubspaceRoots.Outer

  `subspace_roots`' outer loop's head (index 314) at pass `i` to the inner loop's head (index 448, `InnerI i 0`):
  `layer.remove(0)`'s emptiness check (`assert_failed`, unreachable: the layer holds `n - i > 0` words), the pass's
  counts and the layer's end spilled, the last root loaded and its four masked parts and its reversal's
  (`reverse_net`) spilled.

  ## Main results

  * `outer`
-/

import Rv64mcFaithful.ProofF.Whir.SubspaceRoots.Defs
import Rv64mc.TacticH.SymTH
import Rv64mc.Proof.Field.Reverse

namespace Rv64mc.ProofF.Whir.SubspaceRoots

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.GenF.Verifier.Whir.SubspaceRoots (Link tmpl)
open Rv64mc.ProofF.Whir.SubspaceAt (total_upd pro ofNat_shl3 ofNat_inj live_in_heap le_alignSize subK)

theorem getMem_setMem_lt {M : MachineState} {a b v : Word} (h : a.toNat < b.toNat) :
    (M.setMem b v).getMem a = M.getMem a :=
  MachineState.getMem_setMem_ne fun e => by rw [e] at h; omega

/-- The last word of a nonempty list, by index. -/
theorem getLastD_eq {l : List K} {k : Nat} (h : l.length = k + 1) : l[k]'(by omega) = l.getLastD 0 := by
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
  simp [List.getLast_eq_getElem, h]

set_option maxHeartbeats 4000000 in
set_option rv_sym.heap true in
theorem outer {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    {live : List Hole} {τ : Nat} {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} (hW : WindowsH env (regs .x2) m)
    (hlim : env.stackLimit.toNat + 0x1d0 ≤ (regs .x2).toNat) (hal : (regs .x2).toNat % 16 = 0)
    {k : Nat} (hinner : ∀ R M, InnerI env L live τ regs m k 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 448, ret, regs .x2⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hI : OuterI env L live τ regs m k R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 314, ret, regs .x2⟩ :: rest, R, M⟩ := by
  obtain ⟨rcap, rp, lp, g, X, hk, hC, h2, h5, h9, h12, h15, h25, h30, h7, h6, h20, h24, h21, h18, h27, h26, h8, h19,
    hmem⟩ := hI
  have hmem0 := hmem
  obtain ⟨hF, hS, hcode, hRW, hLW, hlly, hlr, hcr, hH, hn0, hn28, hrp8, hlp8⟩ := id hC
  simp only [spR, outC, outList, stores] at h2 hmem
  have hR := And.intro h2 (And.intro h5 (And.intro h9 (And.intro h12 (And.intro h15 (And.intro h25 (And.intro h30
    (And.intro h7 (And.intro h6 (And.intro h20 (And.intro h24 (And.intro h21 (And.intro h18 (And.intro h27
    (And.intro h26 (And.intro h8 h19)))))))))))))))
  have hlen := st_len (regs .x11).toNat k
  obtain ⟨hl1, hl2⟩ := hlen
  rw [hl1] at hlr hcr
  obtain ⟨hA, hrf, hlf, hhi⟩ := hH
  obtain ⟨hrb1, hrb2⟩ := live_in_heap hA (List.mem_cons_self ..)
  have hal8 : 8 * rcap ≤ alignSize (8 * rcap) := le_alignSize _
  simp only [Hole.stop] at hrb1 hrb2
  have htop := hW.heapEnd_le
  have hbot := hW.heap_ge
  have hri : (rp + BitVec.ofNat 64 (8 * k)).toNat = rp.toNat + 8 * k := toNat_add_ofNat (by omega)
  have t48 : (regs .x2 + 0xfffffffffffffe78#64).toNat = (regs .x2).toNat - 0x188 := subK rfl (by omega)
  have t68 : (regs .x2 + 0xfffffffffffffe98#64).toNat = (regs .x2).toNat - 0x168 := subK rfl (by omega)
  have hsl := hW.stackLimit_ge
  have tw : inWindow (rp + BitVec.ofNat 64 (8 * k)) 8 = true :=
    (inWindow_iff (w := 8)).2 (.inl ⟨by rw [hri]; omega, by rw [hri]; omega⟩)
  have ta : (rp + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0 := by rw [hri]; omega
  have hadd := addr_last rp (i := k) (by omega)
  rv_introT hR
  rv_symTH hp stop [326] with [hlim]
  all_goals try rw [hadd]
  · exact absurd (ofNat_inj (by omega) (by decide) hc) (by omega)
  refine total_upd .x10 (v := (rootOf (regs .x11).toNat k).toBitVec) ?_ ?_
  · rv_mem
    rw [getMem_setMem_lt (by rw [hri, t48]; omega),
      getMem_setMem_lt (by rw [hri, t68]; omega), hRW k (by omega), getLastD_eq hl1]
  rv_symTH hp stop [428] with [hlim]
  refine total_upd .x12 (v := (rootOf (regs .x11).toNat k).toBitVec.reverse) ?_ ?_
  · rv_mem
    rw [← reverse_netR (rootOf (regs .x11).toNat k).toBitVec]
    simp only [Rv64mc.Spec.Field.swapBits, bswapR]
  rv_symTH hp stop [448] with [hlim]
  rw [ofNat_shl3 (by omega), ofNat_shl3 (by omega), ← BitVec.ofNat_add]
  have hm0 : midLayer (regs .x11).toNat k 0 = (st (regs .x11).toNat k).2 := by simp [midLayer]
  refine hinner _ _ ⟨rcap, rp, lp, g, X, _, _, _, _, _, _, hk, by omega, hm0 ▸ common_stack hC ?_ ?_, rfl,
    (by show lp = lp + BitVec.ofNat 64 (8 * 0); simp), rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, fun a ha => (itC_congr hmem0 _ _ _ _ a ha).trans (tmp_self _ _ a).symm⟩
  · rv_frameTH
  · simp only [MachineState.code_setMem]

end Rv64mc.ProofF.Whir.SubspaceRoots
