/-
  Rv64mcFaithful.ProofF.Whir.FoldRow

  **`fold_row` is total** (`FoldRowC`, `Whir/Contracts.lean`) over any program holding its template, the image's
  allocator at its `ALLOCATOR` reference and the class mask `0x8888…` at `d_c8_d07a1b83`, from `clmul`'s,
  `deallocate`'s and `assert_failed`'s contracts: the prologue (`pro`), the rounds (`outer`), the assert, the free
  and the return (`exit`). The entry's facts give the parts' hypotheses: the buffer from the row's `EVecAtH`, the
  rounds read through every memory the function's frame keeps (`RoundsAt`, `ProtH`, `OffBlocksH`), their windows
  (`ReadOk`), and the allocator kept up to the free (`allocAt_keep'`).

  ## Main results

  * `total`
-/

import Rv64mcFaithful.ProofF.Whir.FoldRow.Pro
import Rv64mcFaithful.ProofF.Whir.FoldRow.Outer
import Rv64mcFaithful.ProofF.Whir.FoldRow.Exit

namespace Rv64mc.ProofF.Whir.FoldRow

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Proof.Whir.FoldRowW (cur cur_all)
open Rv64mc.GenF.Verifier.Whir.FoldRow (Link tmpl)

theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hae : env.alloc = AllocEnv.image) (hDa : L.d_ALLOCATOR.addr = 0xa0002008#64)
    (hd : (L.d_c8_d07a1b83.addr, 0x8888888888888888#64) ∈ env.data) {needC needD needA need : Nat}
    (hC : Shared.Contracts.ClmulC env p L.clmul.idx needC)
    (hD : Alloc.Deallocate.DeallocSpecTC env p L.deallocate.idx needD)
    (hA : AbortsH env p L.assertFailedUsizeUsize.idx needA) (hn : 0x200 + needC ≤ need)
    (hnD : 0x200 + needD ≤ need) (hnA : 0x200 + needA ≤ need) : FoldRowC env p i need := by
  intro values rs live own τ Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, ⟨hP, hH⟩, hal⟩, hW⟩ := hpre
  obtain ⟨hslot, hEV, h13, hRA, hRO, hPR, hRS⟩ := hP
  obtain ⟨h, hA0, hol, -⟩ := hH
  obtain ⟨cap, P, buf, ebs, hcap, hptr, hlen, hle, hlt, hwP, hbuf, hebl, hel, rfl⟩ := hEV
  simp only [List.length_map] at hle hlen hebl hel
  simp only [GenF.Layouts.E.byteSize] at hwP hbuf
  have hsl := hW.stackLimit_ge
  have hht := hW.heapEnd_le
  have hbot := hW.heap_ge
  have hlim : env.stackLimit.toNat + 0x200 ≤ top.toNat := by omega
  -- the row's blocks: the buffer's alone
  have hebs : ebs.flatten = [] := by
    rw [List.flatten_eq_nil_iff]
    intro l hl
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
    exact (hel k (by omega) hk).2
  rw [hebs, List.append_nil] at hol hstop hk hRS
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, BitVec.add_zero] at hcap hptr hlen
  have hB : BufE m P values := fun t ht => by
    have := (hel t ht (by omega)).1
    simpa only [List.getElem_map] using this
  have hhd : top.toNat ≤ (regs .x10).toNat := by rw [← hsp]; exact hslot.2.1
  have hh24 : (regs .x10).toNat + 24 ≤ 0xc0000000 := hslot.2.2
  have hh8 : (regs .x10).toNat % 8 = 0 := hslot.1
  have hrs : (regs .x12).toNat + 32 * rs.length < 2 ^ 64 := hRA.1
  -- the buffer's block, where the row is not empty
  have hbo : 0 < cap →
      (⟨P.toNat, alignSize (16 * cap)⟩ : Hole) ∈ live ∧ buf = [⟨P.toNat, alignSize (16 * cap)⟩] := fun hpos => by
    rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
    · omega
    · have e : b = ⟨P.toNat, alignSize (16 * cap)⟩ := by cases b; simp_all
      subst e
      exact ⟨hol _ (List.mem_singleton_self _), rfl⟩
  have hPv : 0 < cap →
      P.toNat % 8 = 0 ∧ env.alloc.bottom ≤ P.toNat ∧ P.toNat + 16 * cap ≤ env.alloc.top := fun hpos => by
    have hk' := hA0.1.2.2.1.block _ (hbo hpos).1
    have hb1 := hA0.1.1
    have hb2 := hA0.1.2.1
    have := Shared.le_alignSize (16 * cap)
    simp only [Hole.stop] at hk'
    omega
  -- the rounds
  have hro : 0 < rs.length →
      (regs .x12).toNat + 32 * rs.length ≤ env.stackLimit.toNat ∨ top.toNat ≤ (regs .x12).toNat := fun hpos => by
    by_contra hc
    have hx : max (regs .x12).toNat env.stackLimit.toNat < 2 ^ 64 := by
      have := env.stackLimit.isLt; have := (regs .x12).isLt; omega
    have := (hPR.2 (BitVec.ofNat 64 (max (regs .x12).toNat env.stackLimit.toNat))
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]; omega)
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]; simp only [GenF.Layouts.FoldRound.byteSize]; omega)).1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, hsp] at this
    omega
  have hwin : ∀ k, k < rs.length → ∀ o, o + 8 ≤ 32 →
      inWindow (regs .x12 + BitVec.ofNat 64 (32 * k) + BitVec.ofNat 64 o) 8 = true := fun k hk o ho => by
    rcases hRO with h0 | ⟨hw, -⟩
    · simp only [GenF.Layouts.FoldRound.byteSize] at h0; omega
    have hr8 := (hRS.resolve_left (by rintro rfl; simp at hk)).1
    have e1 : (regs .x12).toNat / 8 * 8 = (regs .x12).toNat := by omega
    simp only [GenF.Layouts.FoldRound.byteSize] at hw
    rw [e1, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hw
    have := inWindow_iff.1 hw
    have e2 : (regs .x12 + BitVec.ofNat 64 (32 * k) + BitVec.ofNat 64 o).toNat = (regs .x12).toNat + 32 * k + o := by
      rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
    rw [inWindow_iff, e2]
    omega
  have hRd : ∀ k (hk : k < rs.length) (M : MachineState), FrameW (BW env top P cap) m M →
      M.getMem (regs .x12 + BitVec.ofNat 64 (32 * k)) = (Model.limbs (rs[k]'hk).alpha).1 ∧
      M.getMem (regs .x12 + BitVec.ofNat 64 (32 * k) + 8#64) = (Model.limbs (rs[k]'hk).alpha).2 ∧
      M.getMem (regs .x12 + BitVec.ofNat 64 (32 * k) + 16#64) = (Model.limbs (rs[k]'hk).beta).1 ∧
      M.getMem (regs .x12 + BitVec.ofNat 64 (32 * k) + 24#64) = (Model.limbs (rs[k]'hk).beta).2 := by
    intro k hk M hF
    have hkp : ∀ o, o < 32 → M.getMem (regs .x12 + BitVec.ofNat 64 (32 * k + o)) =
        m.getMem (regs .x12 + BitVec.ofNat 64 (32 * k + o)) := fun o ho => by
      have e : (regs .x12 + BitVec.ofNat 64 (32 * k + o)).toNat = (regs .x12).toNat + (32 * k + o) :=
        toNat_add_ofNat (by omega)
      refine hF _ fun hbw => ?_
      have hpr := hPR.2 (regs .x12 + BitVec.ofNat 64 (32 * k + o)) (by rw [e]; omega)
        (by rw [e]; simp only [GenF.Layouts.FoldRound.byteSize]; omega)
      rcases hbw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hpr.1 ⟨h1, by rw [hsp]; exact h2⟩
      · rcases Nat.eq_zero_or_pos cap with hz | hpos
        · omega
        · have hob := (hRS.resolve_left (by rintro rfl; simp at hk)).2 _
            (by rw [(hbo hpos).2]; exact List.mem_singleton_self _)
          have := Shared.le_alignSize (16 * cap)
          simp only [Hole.stop, GenF.Layouts.FoldRound.byteSize] at hob
          omega
    obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ := hRA.2 k hk
    simp only [Rv64mc.Layouts.FoldRound.byteSize, Rv64mc.Layouts.FoldRound.alpha, Rv64mc.Layouts.FoldRound.beta,
      Rv64mc.Layouts.E.c0, Rv64mc.Layouts.E.c1, Nat.add_zero, BitVec.add_zero] at a0 a1 b0 b1
    have q8 : regs .x12 + BitVec.ofNat 64 (32 * k) + 8#64 = regs .x12 + BitVec.ofNat 64 (32 * k + 8) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have q16 : regs .x12 + BitVec.ofNat 64 (32 * k) + 16#64 = regs .x12 + BitVec.ofNat 64 (32 * k + 16) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have q24 : regs .x12 + BitVec.ofNat 64 (32 * k) + 24#64 = regs .x12 + BitVec.ofNat 64 (32 * k + 24) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have q24' : regs .x12 + BitVec.ofNat 64 (32 * k + 16) + 8#64 = regs .x12 + BitVec.ofNat 64 (32 * k + 24) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [q24'] at b1
    have q8' : regs .x12 + BitVec.ofNat 64 (32 * k) + 8#64 = regs .x12 + BitVec.ofNat 64 (32 * k + 8) := q8
    rw [q8'] at a1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show regs .x12 + BitVec.ofNat 64 (32 * k) = regs .x12 + BitVec.ofNat 64 (32 * k + 0) by rfl,
        hkp 0 (by omega)]; exact a0
    · rw [q8, hkp 8 (by omega)]; exact a1
    · rw [q16, hkp 16 (by omega)]; exact b0
    · rw [q24, hkp 24 (by omega)]; exact b1
  -- the header and the allocator at the assert
  have hhdr : ∀ M, FrameW (BW env top P cap) m M →
      M.getMem (regs .x10) = BitVec.ofNat 64 cap ∧ M.getMem (regs .x10 + 8#64) = P := fun M hF => by
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have nb : ∀ x : Word, top.toNat ≤ x.toNat → ¬ BW env top P cap x := fun x hx hbw => by
      rcases hbw with ⟨-, h2⟩ | ⟨h1, h2⟩
      · omega
      · rcases Nat.eq_zero_or_pos cap with hz | hpos
        · omega
        · have := (hPv hpos).2.2; omega
    exact ⟨(hF _ (nb _ (by omega))).trans hcap, (hF _ (nb _ (by omega))).trans hptr⟩
  have hAM : ∀ M, FrameW (BW env top P cap) m M → AllocAt env.alloc M h live := fun M hF => by
    refine allocAt_keep' hA0 hF fun a ha => ⟨fun hs => ?_, fun g hg hm => ?_⟩
    · have hss := env.stat_le_stack
      rcases ha with ⟨h1, -⟩ | ⟨h1, h2⟩
      · omega
      · rcases Nat.eq_zero_or_pos cap with hz | hpos
        · omega
        · have := (hPv hpos).2.2
          have := hW.alloc_ge
          omega
    · have hgk := hA0.1.2.2.1.hole g hg
      have hb2 := hA0.1.2.1
      simp only [Hole.Mem, Hole.stop] at hm hgk
      rcases ha with ⟨h1, -⟩ | ⟨h1, h2⟩
      · omega
      · rcases Nat.eq_zero_or_pos cap with hz | hpos
        · omega
        · have hd := (List.pairwise_append.1 hA0.1.2.2.1.disj).2.2 g hg _ (hbo hpos).1
          have := Shared.le_alignSize (16 * cap)
          exact hd.not_mem (by simp only [Hole.Mem, Hole.stop]; omega) (by simp only [Hole.Mem, Hole.stop]; omega)
  have hexit : ∀ R M, ExI env top ret P regs m cap (rs.foldl (Model.foldRowRound (BF64.ofBitVec (regs .x11))) values)
      R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1844, ret, top⟩ :: rest, R, M⟩ := fun R M hE =>
    exit hp hL hae hDa hD hA hnD hnA hstk hal hW (fun fr st r' m' h ha => hstop fr st r' m' h ha)
      (fun r' m' h => hk r' m' h) hE (hhdr M hE.2.2.2.2.2).1 (hhdr M hE.2.2.2.2.2).2 (hAM M hE.2.2.2.2.2)
      (by omega) hle (fun h => hbo (by omega)) (by omega) (fun h => hPv (by omega)) hhd hh24 hh8 hsp le_rfl
  refine pro hp hL hd hlim hal hW hst hra hsp h13 (by omega) hhd hh24 hh8 hptr hlen
    (fun hpos => by have := (hPv (by omega)).2.2; omega) hB (fun R M hO => ?_) hexit
  have hk0 : 0 < rs.length := hO.2.2.2.1
  exact outer hp hL (keepAbove hC) hn hstk hal hW hrs (hro hk0)
    (hRS.resolve_left (by rintro rfl; simp at hk0)).1 hle (fun h => hPv (by omega)) hwin hRd hexit
    rs.length R M
    ⟨0, by simp, hO⟩

end Rv64mc.ProofF.Whir.FoldRow

/-- info: 'Rv64mc.ProofF.Whir.FoldRow.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.FoldRow.total
