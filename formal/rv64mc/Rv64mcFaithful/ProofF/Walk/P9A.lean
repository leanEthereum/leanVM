/-
  Rv64mcFaithful.ProofF.Walk.P9A

  **P9's first segment** (labels 840 to 862): from `C8x`, the evaluations' count checked (`6`, else
  `panic_bounds_check` at 1340), the `KECCAK` row's values checked longer than `KECCAK_OUT + STATE_LANES - 1` (else
  `slice_index_fail` at 1311), the frame words 846 to 852 loaded, `verify_keccak`'s arguments (the slot at
  `sp + 0x418`, the transcript, the layout's shape, the row's point, the values from `KECCAK_OUT`), the call, to label
  863 (`S863`).

  ## Main results

  * `segA9`
-/

import Rv64mcFaithful.ProofF.Walk.P9Vk

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Keccak.VerifyKeccak

variable {V : Ent} {L : Link} {need : Nat}

set_option rv_sym.heap true in
/-- **Labels 840 to 862**: from `C8x` through `verify_keccak`, to label 863. -/
theorem segA9 (hO : Ok V L need) (hK : ∀ v k pv lv r M, S863 V v k pv lv r M → At V 1726 r M)
    {v : Cut.V} {k : Cut.Bk} {lv : List Hole} {r : Reg → Word} {M : MachineState}
    (hC : V.on Cut.C8x lv r M v k) : At V 1680 r M := by
  have hfr := hC.md.fr
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  obtain ⟨nK, hvk, hnK⟩ := hO.callees.vk
  have hpb := hO.callees.panicBoundsCheck
  have hsf := hO.callees.sliceIndexFail
  have h2 : r .x2 = V.sp := hfr.sp.trans hO.sp_eq
  obtain ⟨τ, hτ, hbud⟩ := hC.heap.budget
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  have hWsp : WindowsH V.env V.sp M := hWs.callee (by omega)
  have hst : V.env.Static M := hfr.static
  have hwf := hWs.winFacts
  unfold WinFacts at hwf
  have hwin : 0x10000000 ≤ V.env.alloc.bottom ∧ V.env.alloc.top ≤ 0x78000000 :=
    ⟨hwf.2.2.2.2.1, hwf.2.2.2.2.2.2.1⟩
  have hly := V.env.layout
  have hsl : V.env.alloc.top ≤ V.env.stackLimit.toNat := by omega
  have hpre := hO.fx.pre
  have hblk : ∀ b ∈ V.bbs ++ V.pbs, b ∈ V.live ∧ InHeapB V.env b := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hq13 := hpre.2.2.2.2.2.1
  rw [hO.fx.r0sp] at hq13
  unfold OnCallerStack at hq13
  simp only [GenF.Layouts.Proof.byteSize] at hq13
  have hlvP : ∀ b ∈ V.pbs, b ∈ lv := fun b hb =>
    heapAt_sub hC.heap b (hblk b (List.mem_append_right _ hb)).1
  have hab : ∀ b ∈ V.pbs, (BitVec.ofNat 64 b.addr).toNat + b.size ≤ V.env.alloc.top := fun b hb => by
    have := (hblk b (List.mem_append_right _ hb)).2; unfold InHeapB at this
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have e248 := hO.sl_toNat (o := 248) (by decide)
  have e1048 := hO.sl_toNat (o := 1048) (by decide)
  have etA : Cut.tA V.R0 = V.sp + 248#64 := hO.sl_eq 248
  have htrA : TranscriptAtH V.env M (V.sp + 248#64) v.t6 V.pbs := etA ▸ hC.transcript.at_
  have hq : proofAddr M (V.sp + 248#64) = V.R0 .x13 := etA ▸ hC.transcript.proof
  have hLA : LayoutAtH M (V.sp + 1264#64) v.l (V.R0 .x11) k.bL := by
    have := hC.md.layout; unfold Cut.LayAt at this; rwa [hO.sl_eq] at this
  obtain ⟨-, -, -, hlsl, -, -, -, -, -, hls, hkd, -⟩ := hLA
  simp only [GenF.Layouts.Layout.keccak, GenF.Layouts.KeccakShape.log_steps, GenF.Layouts.KeccakShape.depth,
    addK_addK, Nat.reduceAdd] at hls hkd
  have hdep := hC.model.depth9
  rw [hdep] at hkd
  obtain ⟨pv, hpv, h56, ⟨hPal, hPlo, hPhi⟩, l280, l256, el1, el2, k1, k2⟩ := row9 hO hC
  have h576 : M.getMem (V.sp + 576#64) = V.R0 .x13 := by
    rw [← hq]; unfold proofAddr; rw [BitVec.add_assoc]; rfl
  have hl2 := el2.1
  simp only [GenF.Layouts.E.byteSize, List.length_map] at hl2
  have h65 : Model.keccakOutRust + Model.stateLanesRust = 65 := rfl
  have hlen : ∀ x : Word, 64#64 < x → x = BitVec.ofNat 64 pv.2.length →
      Model.keccakOutRust + Model.stateLanesRust ≤ pv.2.length := fun x hx he => by
    rw [he, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := pv.2.length) (by omega)]
      at hx
    rw [h65]; omega
  unfold At Layout.Frame.At
  have hR := And.intro h2 hC.halvesReg
  -- the facts only the closers read wait here, out of the executor's context
  have hal16 : V.sp.toNat % 16 = 0 := by have := hO.fx.ctx.al; omega
  have stash : True → _ := fun _ => And.intro hO (And.intro hK (And.intro hC (And.intro hfr (And.intro hwf
    (And.intro hpre (And.intro hblk (And.intro hab (And.intro etA (And.intro hq (And.intro hbud (And.intro hdep
    (And.intro hpv (And.intro el2 (And.intro k1 (And.intro k2 (And.intro hl2 (And.intro hlen (And.intro h65
    (And.intro hlsl hls)))))))))))))))))))
  clear hO hK hC hfr hwf hpre hblk hab etA hq hbud hdep hpv el2 k1 k2 hl2 hlen h65 hlsl hls
  rv_introT hR
  rv_symTH hp stop [1726] with [hL, hnK] using [hvk v.t6 V.pbs pv.1 (Cut.out9 pv.2) lv [] τ, hpb, hsf]
  all_goals obtain ⟨hO, hK, hC, hfr, hwf, hpre, hblk, hab, etA, hq, hbud, hdep, hpv, el2, k1, k2, hl2, hlen, h65,
    hlsl, hls⟩ := stash trivial
  -- the row's count is `6`: `panic_bounds_check` at 1340 is not reached
  · exfalso; rw [h56] at hc; exact absurd hc (by decide)
  -- Budget note: `slice_index_fail` at 1311 (the values no longer than `KECCAK_OUT + STATE_LANES - 1`) is
  -- `keccakFail`'s second disjunct, a `walkFail` disjunct past step 5 (`RunP.walkFail_k9`).
  · intro fr st r' m' hs hacc
    refine hO.hstop fr st r' m' ⟨hs, .inr (hC.model.walkFail_k9 (.inr ⟨pv, hpv, .inl ?_⟩))⟩ hacc
    rw [l280, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := pv.2.length) (by omega)]
      at hc
    rw [h65]; omega
  -- the transcript, its proof and the result's slot (`TranscSlotPre`)
  · rw [h576]; simp only [GenF.Layouts.Proof.byteSize]
    refine .inr ⟨inWindow_iff.2 (.inr ⟨?_, ?_⟩), .inr ?_⟩ <;> (try simp only [BitVec.toNat_ofNat]) <;> omega
  · exact fun b hb => .inl (by have := hab b hb; rw [e248]; omega)
  · exact .inr (.inl ⟨.inr (by rw [e248]; omega), .inr (by rw [e248]; omega)⟩)
  · rw [h576]; exact .inr (.inl ⟨.inr (by omega), .inr (by omega)⟩)
  · exact .inr (.inl ⟨.inr (by rw [e1048]; omega), .inr (by rw [e1048]; omega)⟩)
  · exact fun b hb => .inl (by have := hab b hb; rw [e1048]; omega)
  -- `instance`: the row's point
  · exact el1.2
  · rcases eq_or_ne pv.1 [] with h | h
    · exact .inl h
    · obtain ⟨b, hb, hi, ha, hs⟩ := k1 h
      exact .inr (blkFacts5 hb hi (by omega) hs (by rw [← ha]; exact hi.2.2) V.sp hwin hsl).2.2.2
  · rcases eq_or_ne pv.1 [] with h | h
    · exact .inl (by simp [h])
    · obtain ⟨b, hb, hi, ha, hs⟩ := k1 h
      exact .inr (.inr ⟨b, hb, by omega, hs⟩)
  · rcases eq_or_ne pv.1 [] with h | h
    · exact .inl h
    · obtain ⟨b, hb, hi, ha, hs⟩ := k1 h
      have F := blkFacts5 hb hi (by omega) hs (by rw [← ha]; exact hi.2.2) V.sp hwin hsl
      exact .inr ⟨F.2.2.1 _ _ (by rw [e248]; omega), F.2.2.1 _ _ (by rw [e1048]; omega)⟩
  -- `output`: the row's values from `KECCAK_OUT`
  · exact out9_len (hlen _ hc l280)
  · exact (outSlice9 el2 (hlen _ hc l280) k2).2.1.1
  · exact (outSlice9 el2 (hlen _ hc l280) k2).2.1.2
  · obtain ⟨h25, -, b, hb, hi, hlo, hhi, hal⟩ := outSlice9 el2 (hlen _ hc l280) k2
    rw [h25]
    exact .inr (blkFacts5 hb hi hlo hhi hal V.sp hwin hsl).2.2.2
  · obtain ⟨-, -, b, hb, hi, hlo, hhi, -⟩ := outSlice9 el2 (hlen _ hc l280) k2
    exact .inr (.inr ⟨b, hb, hlo, hhi⟩)
  · obtain ⟨-, -, b, hb, hi, hlo, hhi, -⟩ := outSlice9 el2 (hlen _ hc l280) k2
    unfold InHeapB at hi
    exact .inl (by rw [e248]; simp only [GenF.Layouts.E.byteSize]; omega)
  · obtain ⟨-, -, b, hb, hi, hlo, hhi, -⟩ := outSlice9 el2 (hlen _ hc l280) k2
    unfold InHeapB at hi
    exact .inl (by rw [e1048]; simp only [GenF.Layouts.E.byteSize]; omega)
  · exact hτ
  -- Budget note: `verify_keccak`'s stop is `¬ Room` by `Cut.budget_call` at `j = 8` (`RunC.walkCosts_get8`), its
  -- `vkFail` excluded at depth `12` (`vkStop9`).
  · exact vkStop9 hO hC hbud hls hkd hlsl
  · obtain ⟨g', lv', hA', hPR, hpost⟩ := hret3_16
    exact hK v k pv lv' _ m3 (s863_of9 hO hC hpv (hlen _ hc l280) hlsl hτ hbud rfl rfl rfl hls hkd hret3_14
      hret3_15 hret3_17 hA' hPR hpost rfl rfl rfl rfl rfl rfl rfl rfl)

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.segA9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms segA9

end Rv64mc.ProofF.Walk
