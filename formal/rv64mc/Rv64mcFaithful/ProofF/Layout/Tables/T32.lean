/-
  Rv64mcFaithful.ProofF.Layout.Tables.T32

  **T32 of `tables`** (`GT32`, labels 2686 to 2819): the six tables written into the result's buffer, the
  `Vec<Table>` header at `sret`, the epilogue, to the return `CR`. In three runs: `pA` (labels 2686 to 2753, `JUMP`'s
  flushes copied to the frame, `XOR`, `MUL`, `SET` written; to `LA`), `pB` (labels 2754 to 2805, `DEREF`, `JUMP`,
  `KECCAK` and the header written; to `LB`, through `asm`) and `pC` (the saves and `sp` restored).

  ## Main results

  * `pA`, `pB`, `pC`, `gT32`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.T32a

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link)

variable {V : Ent} {L : Link} {need : Nat}

set_option maxHeartbeats 740000 in
-- one executor run of 68 instructions, 34 stores, and the three tables' words read back
set_option rv_sym.heap true in
theorem pA (hO : Ok V L need) (D : Nat) (hk : From V (LA V D) 5508) : From V (V.on CJ5 D) 5372 := by
  intro r M g lv hC
  have hx := buf_bd hO hC
  have hp := hO.fx.hp
  have hfr := hO.fr
  have hC' := hC
  obtain ⟨bK, bT, b3, b4, hB, ⟨h25, h26, -, -⟩, -, -⟩ := hC'
  have h2 := hB.hsp
  have hc := hB.code
  have hWs : WindowsH V.env V.top M := hO.pre.2.after hc
  clear hB
  unfold At
  rv_introT h2
  rv_symTH hp stop [5508]
  refine hk _ _ g lv ?_
  refine ⟨r, M, hC, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · repeat refine FrameW.setMem ?_ ?_
    all_goals first
      | exact FrameW.refl _ _
      | ((with_reducible refine wa_p hx.2.1 ?_); decide)
      | (with_reducible exact wa_p0)
      | ((with_reducible refine wa_sl hO ?_ ?_) <;> decide)
  · simp only [MachineState.code_setMem]
  · intro k hk
    interval_cases k <;>
      simp (disch := decide) only [Nat.reduceMul, Nat.reduceAdd, getMem_sp_p hO hx.2.1, getMem_sp_p0 hO hx.2.1,
        getMem_sl_ne, MachineState.getMem_setMem_eq]
  all_goals refine ⟨?_, ?_, ?_, fun o h1 h2 => ?_, ?_⟩
  all_goals try obtain rfl | rfl | rfl | rfl | rfl | rfl := o48 h1 h2
  all_goals simp (disch := decide) only [Nat.reduceAdd, add_ofNat_zero, getMem_pp_ne, getMem_p0_ne,
    MachineState.getMem_setMem_eq, h25, h26]

set_option maxHeartbeats 680000 in
-- one executor run of 52 instructions, 30 stores, and the other three tables' words read back
set_option rv_sym.heap true in
theorem pB (hO : Ok V L need) (D : Nat) (hk : From V (LB V D) 5612) : From V (LA V D) 5508 := by
  intro r M g lv hLA
  obtain ⟨r0, M0, hC, h2, h8, h18, h19, h20, h21, h22, h24, h10, h12, h13, hF, hc, hst, t0, t1, t2⟩ := hLA
  have hx := buf_bd hO hC
  have hp := hO.fx.hp
  have hfr := hO.fr
  have hC' := hC
  obtain ⟨bK, bT, b3, b4, hB, ⟨-, -, h22', h20'⟩, h24', -⟩ := hC'
  have hWs : WindowsH V.env V.top M := hO.pre.2.after (hc.trans hB.code)
  have hs16 : M.getMem (V.sp + 16#64) = V.R0 .x10 :=
    (slotA hO hx.2.1 hF (by decide) (by decide)).trans hB.sret
  have hsN := sret_bd hO hB.heap.1 fun c hc => hB.heap.2.1.symm.subset (List.mem_append_right _ hc)
  rw [← hs16] at hsN
  have hR := And.intro h2 (And.intro h8 (And.intro h18 (And.intro h19 (And.intro h20 (And.intro h21
    (And.intro h22 (And.intro h24 (And.intro h10 (And.intro h12 h13)))))))))
  have qA : ∀ o, o < 0x600 → (o < 0x120 ∨ 0x150 ≤ o) →
      M.getMem (V.sp + BitVec.ofNat 64 o) = M0.getMem (V.sp + BitVec.ofNat 64 o) :=
    fun o h1 h2 => slotA hO hx.2.1 hF h1 h2
  have qJ : ∀ o, 0x120 ≤ o → o < 0x150 → o % 8 = 0 →
      M.getMem (V.sp + BitVec.ofNat 64 o) = M0.getMem (V.sp + BitVec.ofNat 64 (o + 0x340)) := fun o h1 h2 h3 => by
    have := hst ((o - 0x120) / 8) (by omega)
    rwa [show 0x120 + 8 * ((o - 0x120) / 8) = o by omega, show 0x460 + 8 * ((o - 0x120) / 8) = o + 0x340 by omega]
      at this
  clear hB
  unfold At
  rv_introT hR
  rv_symTH hp stop [5612]
  rw [hs16]
  refine hk _ _ g lv ⟨rfl, asm hO hC (hF.trans (W' := PW (r0 .x21) 240 480) ?hP
    fun a ⟨d, _, h2, he⟩ => he ▸ wa_p hx.2.1 h2) ?_
    (tabW_keep ?hP (fun e he => pw_lo hx.2.1 (by omega) (by decide)) t0)
    (tabW_keep ?hP (fun e he => pw_lo hx.2.1 (by omega) (by decide)) t1)
    (tabW_keep ?hP (fun e he => pw_lo hx.2.1 (by omega) (by decide)) t2) ?_ ?_ ?_⟩
  case hP =>
    repeat refine FrameW.setMem ?_ ⟨_, by decide, by decide, rfl⟩
    exact FrameW.refl _ _
  · simp only [MachineState.code_setMem, hc]
  all_goals refine ⟨?_, ?_, ?_, fun o h1 h2 => ?_, ?_⟩
  all_goals try obtain rfl | rfl | rfl | rfl | rfl | rfl := o48 h1 h2
  all_goals simp (disch := decide) only [Nat.reduceAdd, getMem_pp_ne, MachineState.getMem_setMem_eq, h24', h22',
    h20', qA, qJ]

set_option rv_sym.heap true in
theorem pC (hO : Ok V L need) (D : Nat) (hk : From V (V.on CR D) 5640) : From V (LB V D) 5612 := by
  intro r M g lv hC
  obtain ⟨h2, ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩, bs, hH, hV, hF, hS, hc⟩ := hC
  have hp := hO.fx.hp
  have hfr := hO.fr
  unfold At
  rv_introT h2
  rv_symTH hp stop [5640]
  refine hk _ _ g lv ⟨bs, ?_, ?_, hH, hV, hF, hS, hc⟩
  · rfl
  intro x hx
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13]

theorem gT32 : GT32 := fun _ _ _ hO D hk => pA hO D (pB hO D (pC hO D hk))

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.gT32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.gT32
