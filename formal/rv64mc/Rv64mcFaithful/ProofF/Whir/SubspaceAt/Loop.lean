/-
  Rv64mcFaithful.ProofF.Whir.SubspaceAt.Loop

  `Subspace::at`'s loop (`Total.loop` on the elements left), from its head (index 328, `LoopI k`) to its head again
  (`LoopI (k + 1)`) or to the exit (index 370, `ExitI`). One iteration: `clmul(basis, inverses[k])` and the inlined
  reduction, named by its Model value `basis * inverses[k]` (`baseMul_redW`, `push_bits`) before its store; the push
  never reaches `grow_one` (`k < roots.len()`, the capacity); the square inlined, its words named `sqV`, `sqL` at
  index 274; `clmul(roots[k], basis)` and the reduction, the next basis named `bas (k + 1)` (`step_code`). The heap
  and the frame across the iteration are `iter_heap`'s.

  ## Main results

  * `loop`
-/

import Rv64mcFaithful.ProofF.Whir.SubspaceAt.Step
import Rv64mcFaithful.ProofF.Whir.SubspaceAt.Bits

namespace Rv64mc.ProofF.Whir.SubspaceAt

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters Rv64mc.Spec.Field
open Rv64mc.Proof.Whir.SubspaceAtW (bas)
open Rv64mc.GenF.Verifier.Whir.Subspace.At (Link tmpl)

set_option rv_sym.heap true in
theorem loop {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needC need : Nat}
    (hC : HoldsTH env p L.clmul.idx needC (fun _ _ => True)
      (fun regs m r' m' => Clmul.Post regs m r' m' ∧ ∀ a : Word, regs .x2 ≤ a → m'.getMem a = m.getMem a)
      (fun regs _ a => StackW env (regs .x2) (fun _ => False) a))
    (hn : 0xc0 + needC ≤ need) {s : Model.SubspaceRust} {live : List Hole} {τ : Nat} {Q : State rvIsa → Prop}
    {ret : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ (regs .x2).toNat) (hal : (regs .x2).toNat % 16 = 0)
    (hW : WindowsH env (regs .x2) m) (hx10 : env.alloc.top ≤ (regs .x10).toNat)
    (hexit : ∀ R M, ExitI env s live τ regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 370, ret, regs .x2⟩ :: rest, R, M⟩) :
    ∀ d R M, (∃ k, k + d = min s.roots.length s.inverses.length ∧ LoopI env s live τ regs m k R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 328, ret, regs .x2⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) _ fun d R M hI ih => ?_
  obtain ⟨k, hkd, rp, ip, b, g, hk, hrA, hiA, h2, h9, h19, h20, h21, h22, h24, ⟨X, hsvX, hhX, hmem⟩, hel, hA, hfr,
    hbs, hbst, hb1, hb2, hb3, hF, hS, hcode⟩ := hI
  have hlim : env.stackLimit.toNat + 0xc0 ≤ (regs .x2).toNat := by omega
  simp only [spF, spills] at h2 hmem
  have htop := hW.heapEnd_le
  have hkn : k < s.roots.length := by omega
  have hki : k < s.inverses.length := by omega
  have hl : ∀ c ∈ live, c ∈ b :: live := fun c h => List.mem_cons_of_mem _ h
  obtain ⟨r1, r2, r3⟩ := arr_heap hA hl hrA (by omega)
  obtain ⟨i1, i2, i3⟩ := arr_heap hA hl hiA (by omega)
  have hrk : (rp + BitVec.ofNat 64 (8 * k)).toNat = rp.toNat + 8 * k := toNat_add_ofNat (by omega)
  have hik : (ip + BitVec.ofNat 64 (8 * k)).toNat = ip.toNat + 8 * k := toNat_add_ofNat (by omega)
  have hbn : 8 * s.roots.length ≤ b.size := by rw [hbs]; exact le_alignSize _
  have hb2' : b.addr + b.size ≤ env.alloc.top := hb2
  have hpk : (BitVec.ofNat 64 b.addr + BitVec.ofNat 64 (8 * k)).toNat = b.addr + 8 * k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; simp only [Hole.stop] at hb2; omega
  have hsl := hW.stackLimit_ge
  have hsep : b.addr + 8 * k + 8 ≤ (regs .x2).toNat - 0xc0 := by omega
  have hR := And.intro h2 (And.intro h9 (And.intro h19 (And.intro h20 (And.intro h21 (And.intro h22 h24)))))
  have hiv := arr_read hW hF hA hl hiA hx10 hki
  have hrv := arr_read hW hF hA hl hrA hx10 hkn
  rv_introT hR
  rv_symTH hp stop [188] through [158] with [hL, hlim] using [hC]
  rotate_left
  · exact absurd (ofNat_inj (by omega) (by omega) hc) (by omega)
  refine total_upd .x10 (v := ((bas s.roots (BF64.ofBitVec (regs .x12)) k) * s.inverses[k]).toBitVec) ?_ ?_
  · rv_mem
    rw [hiv, ← Rv64mc.Proof.Whir.SubspaceAtW.push_bits, baseMul_redW]
    simp only [redW]
    ac_rfl
  have c1f := hret1_14
  have c1k := hret1_18
  have c1c := hret1_19
  rv_symTH hp stop [274] with [hL, hlim]
  all_goals try
    have hbot := hW.heap_ge
    have hwin : inWindow (BitVec.ofNat 64 b.addr + BitVec.ofNat 64 (8 * k)) 8 = true :=
      (inWindow_iff (w := 8)).2 (.inl ⟨by rw [hpk]; omega, by rw [hpk]; omega⟩)
    first
      | exact hwin
      | (rw [hpk]; omega)
      | exact WindowsH.noCodeAt_of_code hW (hret1_19.trans hcode) hwin (by decide)
  refine total_upd .x20 (v := sqV (bas s.roots (BF64.ofBitVec (regs .x12)) k).toBitVec) (by rv_mem; rfl) ?_
  refine total_upd .x8 (v := sqL (bas s.roots (BF64.ofBitVec (regs .x12)) k).toBitVec) (by rv_mem; rfl) ?_
  rv_symTH hp stop [328, 370] with [hL, hlim] using [hC]
  all_goals try (rw [hpk]; left; have := env.layout; omega)
  all_goals refine total_upd .x9 (v := (bas s.roots (BF64.ofBitVec (regs .x12)) (k + 1)).toBitVec) ?_ ?_
  all_goals try
    rv_mem
    rw [hrv, Rv64mc.Proof.Whir.SubspaceAtW.bas_succ _ _ _ hkn, ← step_code]
    simp only [redW]
    ac_rfl
  all_goals
    obtain ⟨A3, F3, C3, K3, E3, O3⟩ := iter_heap hA hF hcode hlim
      (e := BitVec.ofNat 64 b.addr + BitVec.ofNat 64 (8 * k))
      ⟨by rw [hpk]; omega, by rw [hpk]; simp only [Hole.stop]; omega⟩ c1f c1k c1c hret1_14 hret1_18 hret1_19
    have hlen : (s.at (BF64.ofBitVec (regs .x12))).length = min s.roots.length s.inverses.length :=
      Rv64mc.Proof.Whir.SubspaceAtW.length_at s.roots s.inverses (BF64.ofBitVec (regs .x12))
    have hels : ∀ j (h : j < k + 1) (h' : j < (s.at (BF64.ofBitVec (regs .x12))).length),
        m1.getMem (BitVec.ofNat 64 b.addr + BitVec.ofNat 64 (8 * j)) =
          (s.at (BF64.ofBitVec (regs .x12)))[j].toBitVec := fun j hj h' => by
      have hpj : (BitVec.ofNat 64 b.addr + BitVec.ofNat 64 (8 * j)).toNat = b.addr + 8 * j := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [O3 _ (by omega) fun he => by have := congrArg BitVec.toNat he; rw [hpj, hpk] at this; omega]
        exact hel j hj h'
      · rw [E3]
        exact congrArg BF64.toBitVec (Rv64mc.Proof.Whir.SubspaceAtW.elt_eq s.roots s.inverses _ j h').symm
    have hcm : 8 * min s.roots.length s.inverses.length < 2 ^ 64 := by omega
    have hk1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by rw [← BitVec.ofNat_add]
  · -- the exit: the zip consumed
    have hc0 : min s.roots.length s.inverses.length = k + 1 := by
      rw [← BitVec.ofNat_add] at hc; have := ofNat_inj hcm (by omega) hc; omega
    have hP : b.addr < 2 ^ 64 := by omega
    refine hexit _ _ ⟨BitVec.ofNat 64 b.addr, [b], g, spills X (regs .x2) (min s.roots.length s.inverses.length)
      ip rp, rfl, spills_saved (by omega) hsvX, spills_hdr (by omega) hhX, fun a ha => ?_,
      .inr ⟨by omega, b, rfl, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hP], hbs⟩,
      by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hP]; omega, fun j h => hels j (by omega) h, A3,
      ⟨fun x hx _ => List.mem_append_right _ hx, fun x hx hn => ?_⟩, by simpa using hfr,
      by simpa using ⟨hb1, hb2⟩,
      F3, hret1_15, C3⟩
    · rw [K3 a ha, hk1, ← hc0]; exact mem_next hmem a ha
    · rcases List.mem_append.1 hx with h | h
      · rw [List.mem_singleton.1 h, atP_eq (by omega)]; exact hbst
      · exact absurd h hn
  · have hc0 : k + 1 < min s.roots.length s.inverses.length := by
      rw [← BitVec.ofNat_add] at hc
      have : 8 * min s.roots.length s.inverses.length ≠ 8 * k + 8 := fun h => hc (by rw [h])
      omega
    refine ih (d - 1) _ _ (by omega) ⟨k + 1, by omega, rp, ip, b, g, hc0, hrA, hiA, rfl, rfl, rfl, rfl, ?_, ?_, rfl,
      ⟨X, hsvX, hhX, fun a ha => ?_⟩, hels, A3, hfr, hbs, hbst, hb1, hb2, hb3, F3, hret1_15, C3⟩
    · show BitVec.ofNat 64 (8 * k) + 8#64 = _
      rw [← BitVec.ofNat_add, show 8 * k + 8 = 8 * (k + 1) by omega]
    · exact hk1
    · rw [K3 a ha, hk1]; exact mem_next hmem a ha

end Rv64mc.ProofF.Whir.SubspaceAt
