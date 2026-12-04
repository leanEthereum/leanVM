/-
  Rv64mcFaithful.ProofF.RingSwitch2.E

  **Part E of `ring_switch`** (labels 190 to 299, `Defs.lean`'s map): samples 8 to 14, each `duplex` and its lanes
  into the challenges' buffer, from `SampAt 8` to `SampAt 15`; sample 8 also sets `x8 = cb + 0x80` (label 198).

  ## Main results

  * `samp8` to `samp14`: `SampAt k` to `SampAt (k + 1)`
  * `partE`
-/

import Rv64mcFaithful.ProofF.RingSwitch2.D

namespace Rv64mc.ProofF.RingSwitch2

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared.Contracts
open Rv64mc.ProofF.Auto (allocFacts)
open Rv64mc.GenF.Verifier.RingSwitch.RingSwitch (Link tmpl)

-- One executor run through `duplex`'s call, the loads and the stores' windows on both arms.
set_option maxHeartbeats 460000 in
set_option rv_sym.heap true in
/-- **Sample 8** (label 190): `duplex`, its lanes into `cb`, to `SampAt 9` (the other arm is dead:
`duplex` leaves no ground challenge). -/
theorem samp8 {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hX : X.Ok need)
    (hDup : DuplexC X.env p L.duplex.idx GenF.Needs.Verifier.Transcript.Sponge.Duplex)
    (hk : ∀ r M, SampAt X 9 r M → At X p i Q rest 414 r M) {R : Reg → Word} {M : MachineState}
    (hS : SampAt X 8 R M) : At X p i Q rest 380 R M := by
  obtain ⟨hF, hI, ⟨h18, h20, h21, h22, h23⟩, -, -, h9, h19, chs, t', cb, ⟨hpre, hT, hFr, hE⟩, h26, -, hH⟩ := hS
  have hR := And.intro hF.2.2.1 (And.intro h9 (And.intro h19 (And.intro h18 (And.intro h20 (And.intro h21
    (And.intro h22 (And.intro h23 h26)))))))
  obtain ⟨g, hAg, -⟩ := id hH
  have hin := live_in hAg fun b hb => List.mem_cons_of_mem _ hb
  have hg : t'.sponge.ground = none := pre_ground (j := 7) hpre
  have hlen := pre_length hpre
  have hn := hX.need_ge
  have hroom := hX.room
  have hal := hX.align
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hW := hX.win
  have hspn : X.sp.toNat = X.top.toNat - 656 := by
    have := at_toNat hX (o := 0) (by omega); simpa [Ctx.at_] using this
  have hcM : M.code = X.m.code := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hs : X.env.Static M := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWM : WindowsH X.env X.top M := hW.after hcM
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts X.env hW
  obtain ⟨ta8, taw, tast⟩ := tr_win hF
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  obtain ⟨-, hsz, c8, clo, chi, -⟩ := id hFr
  have hat : X.env.alloc.top = 0x78000000 := by rw [hX.alloc]; rfl
  have hab : X.env.alloc.bottom = 0x20000000 := by rw [hX.alloc]; rfl
  have hcb : (BitVec.ofNat 64 cb.addr).toNat = cb.addr := by rw [BitVec.toNat_ofNat]; omega
  have e0 : (BitVec.ofNat 64 cb.addr + 128#64).toNat = cb.addr + 128 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e1 : (BitVec.ofNat 64 cb.addr + 136#64).toNat = cb.addr + 136 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e2 : (BitVec.ofNat 64 cb.addr + 144#64).toNat = cb.addr + 144 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e3 : (BitVec.ofNat 64 cb.addr + 152#64).toNat = cb.addr + 152 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have hS0 := TranscriptStep.sponge0 hT.1
  unfold At
  rv_introT hR
  rv_symTH hp stop [414, 446] with [hL, hn] using [hDup t'.sponge]
  all_goals try first
    | (exact hWM.heap (by simp only [e0, e1, e2, e3]; omega) (by simp only [e0, e1, e2, e3]; omega))
    | (simp only [e0, e1, e2, e3]; omega)
    | (refine WindowsH.noCodeAt (hW.after ?_) (hWM.heap (by simp only [e0, e1, e2, e3]; omega)
          (by simp only [e0, e1, e2, e3]; omega)) (by decide)
       try simp only [MachineState.code_setMem]
       exact hret1_17.trans hcM)
  · obtain ⟨h24, h32, hT3, hf3⟩ := dup_post hX hF hin hT hg hret1_14 hret1_16
    rw [h24, h32]
    refine hk _ _ (samp_store hX hF hI hin hf3 hret1_17 (k := 8) (by omega) hpre hlen hT3 hFr
      (elist_dup hX hFr hE (by simp only [List.length_map, hlen]; omega) hret1_14)
      (Hp.keepL hF hH (fun b hb => List.mem_cons_of_mem _ hb) hret1_14 fun a ha => ?_) (by rw [e0]) (by rw [e1]) ?_)
    · rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨h1, by omega⟩
      · simp only [GenF.Layouts.Sponge.byteSize] at h2
        exact .inr (.inl ⟨h1, by simp only [GenF.Layouts.Transcript.byteSize]; omega⟩)
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · exfalso
    obtain ⟨-, -, hT3, -⟩ := dup_post hX hF hin hT hg hret1_14 hret1_16
    rcases hT3.1.ground_cases with ⟨-, h0⟩ | ⟨e, he, -⟩
    · rw [h0] at hc; exact absurd hc (by decide)
    · exact absurd ((sample_ground t'.sponge).symm.trans he) (by simp)

-- One executor run through `duplex`'s call, the loads and the stores' windows on both arms.
set_option maxHeartbeats 415000 in
set_option rv_sym.heap true in
/-- **Sample 9** (label 207): `duplex`, its lanes into `cb`, to `SampAt 10` (the other arm is dead:
`duplex` leaves no ground challenge). -/
theorem samp9 {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hX : X.Ok need)
    (hDup : DuplexC X.env p L.duplex.idx GenF.Needs.Verifier.Transcript.Sponge.Duplex)
    (hk : ∀ r M, SampAt X 10 r M → At X p i Q rest 446 r M) {R : Reg → Word} {M : MachineState}
    (hS : SampAt X 9 R M) : At X p i Q rest 414 R M := by
  obtain ⟨hF, hI, ⟨h18, h20, h21, h22, h23⟩, -, -, h9, h19, chs, t', cb, ⟨hpre, hT, hFr, hE⟩, h26, h8, hH⟩ := hS
  have hR := And.intro hF.2.2.1 (And.intro h9 (And.intro h19 (And.intro h18 (And.intro h20 (And.intro h21
    (And.intro h22 (And.intro h23 h26)))))))
  obtain ⟨g, hAg, -⟩ := id hH
  have hin := live_in hAg fun b hb => List.mem_cons_of_mem _ hb
  have hg : t'.sponge.ground = none := pre_ground (j := 8) hpre
  have hlen := pre_length hpre
  have hn := hX.need_ge
  have hroom := hX.room
  have hal := hX.align
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hW := hX.win
  have hspn : X.sp.toNat = X.top.toNat - 656 := by
    have := at_toNat hX (o := 0) (by omega); simpa [Ctx.at_] using this
  have hcM : M.code = X.m.code := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hs : X.env.Static M := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWM : WindowsH X.env X.top M := hW.after hcM
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts X.env hW
  obtain ⟨ta8, taw, tast⟩ := tr_win hF
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  obtain ⟨-, hsz, c8, clo, chi, -⟩ := id hFr
  have hat : X.env.alloc.top = 0x78000000 := by rw [hX.alloc]; rfl
  have hab : X.env.alloc.bottom = 0x20000000 := by rw [hX.alloc]; rfl
  have hcb : (BitVec.ofNat 64 cb.addr).toNat = cb.addr := by rw [BitVec.toNat_ofNat]; omega
  have e0 : (BitVec.ofNat 64 cb.addr + 144#64).toNat = cb.addr + 144 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e1 : (BitVec.ofNat 64 cb.addr + 152#64).toNat = cb.addr + 152 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e2 : (BitVec.ofNat 64 cb.addr + 160#64).toNat = cb.addr + 160 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e3 : (BitVec.ofNat 64 cb.addr + 168#64).toNat = cb.addr + 168 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have hS0 := TranscriptStep.sponge0 hT.1
  unfold At
  rv_introT hR
  rv_symTH hp stop [446, 478] with [hL, hn] using [hDup t'.sponge]
  all_goals try first
    | (exact hWM.heap (by simp only [e0, e1, e2, e3]; omega) (by simp only [e0, e1, e2, e3]; omega))
    | (simp only [e0, e1, e2, e3]; omega)
    | (refine WindowsH.noCodeAt (hW.after ?_) (hWM.heap (by simp only [e0, e1, e2, e3]; omega)
          (by simp only [e0, e1, e2, e3]; omega)) (by decide)
       try simp only [MachineState.code_setMem]
       exact hret1_17.trans hcM)
  · obtain ⟨h24, h32, hT3, hf3⟩ := dup_post hX hF hin hT hg hret1_14 hret1_16
    rw [h24, h32]
    refine hk _ _ (samp_store hX hF hI hin hf3 hret1_17 (k := 9) (by omega) hpre hlen hT3 hFr
      (elist_dup hX hFr hE (by simp only [List.length_map, hlen]; omega) hret1_14)
      (Hp.keepL hF hH (fun b hb => List.mem_cons_of_mem _ hb) hret1_14 fun a ha => ?_) (by rw [e0]) (by rw [e1]) ?_)
    · rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨h1, by omega⟩
      · simp only [GenF.Layouts.Sponge.byteSize] at h2
        exact .inr (.inl ⟨h1, by simp only [GenF.Layouts.Transcript.byteSize]; omega⟩)
    · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ?_⟩
      show R .x8 = BitVec.ofNat 64 cb.addr + 0x80#64
      rw [h8 (by omega), h26]
  · exfalso
    obtain ⟨-, -, hT3, -⟩ := dup_post hX hF hin hT hg hret1_14 hret1_16
    rcases hT3.1.ground_cases with ⟨-, h0⟩ | ⟨e, he, -⟩
    · rw [h0] at hc; exact absurd hc (by decide)
    · exact absurd ((sample_ground t'.sponge).symm.trans he) (by simp)

-- One executor run through `duplex`'s call, the loads and the stores' windows on both arms.
set_option maxHeartbeats 415000 in
set_option rv_sym.heap true in
/-- **Sample 10** (label 223): `duplex`, its lanes into `cb`, to `SampAt 11` (the other arm is dead:
`duplex` leaves no ground challenge). -/
theorem samp10 {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hX : X.Ok need)
    (hDup : DuplexC X.env p L.duplex.idx GenF.Needs.Verifier.Transcript.Sponge.Duplex)
    (hk : ∀ r M, SampAt X 11 r M → At X p i Q rest 478 r M) {R : Reg → Word} {M : MachineState}
    (hS : SampAt X 10 R M) : At X p i Q rest 446 R M := by
  obtain ⟨hF, hI, ⟨h18, h20, h21, h22, h23⟩, -, -, h9, h19, chs, t', cb, ⟨hpre, hT, hFr, hE⟩, h26, h8, hH⟩ := hS
  have hR := And.intro hF.2.2.1 (And.intro h9 (And.intro h19 (And.intro h18 (And.intro h20 (And.intro h21
    (And.intro h22 (And.intro h23 h26)))))))
  obtain ⟨g, hAg, -⟩ := id hH
  have hin := live_in hAg fun b hb => List.mem_cons_of_mem _ hb
  have hg : t'.sponge.ground = none := pre_ground (j := 9) hpre
  have hlen := pre_length hpre
  have hn := hX.need_ge
  have hroom := hX.room
  have hal := hX.align
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hW := hX.win
  have hspn : X.sp.toNat = X.top.toNat - 656 := by
    have := at_toNat hX (o := 0) (by omega); simpa [Ctx.at_] using this
  have hcM : M.code = X.m.code := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hs : X.env.Static M := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWM : WindowsH X.env X.top M := hW.after hcM
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts X.env hW
  obtain ⟨ta8, taw, tast⟩ := tr_win hF
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  obtain ⟨-, hsz, c8, clo, chi, -⟩ := id hFr
  have hat : X.env.alloc.top = 0x78000000 := by rw [hX.alloc]; rfl
  have hab : X.env.alloc.bottom = 0x20000000 := by rw [hX.alloc]; rfl
  have hcb : (BitVec.ofNat 64 cb.addr).toNat = cb.addr := by rw [BitVec.toNat_ofNat]; omega
  have e0 : (BitVec.ofNat 64 cb.addr + 160#64).toNat = cb.addr + 160 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e1 : (BitVec.ofNat 64 cb.addr + 168#64).toNat = cb.addr + 168 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e2 : (BitVec.ofNat 64 cb.addr + 176#64).toNat = cb.addr + 176 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e3 : (BitVec.ofNat 64 cb.addr + 184#64).toNat = cb.addr + 184 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have hS0 := TranscriptStep.sponge0 hT.1
  unfold At
  rv_introT hR
  rv_symTH hp stop [478, 510] with [hL, hn] using [hDup t'.sponge]
  all_goals try first
    | (exact hWM.heap (by simp only [e0, e1, e2, e3]; omega) (by simp only [e0, e1, e2, e3]; omega))
    | (simp only [e0, e1, e2, e3]; omega)
    | (refine WindowsH.noCodeAt (hW.after ?_) (hWM.heap (by simp only [e0, e1, e2, e3]; omega)
          (by simp only [e0, e1, e2, e3]; omega)) (by decide)
       try simp only [MachineState.code_setMem]
       exact hret1_17.trans hcM)
  · obtain ⟨h24, h32, hT3, hf3⟩ := dup_post hX hF hin hT hg hret1_14 hret1_16
    rw [h24, h32]
    refine hk _ _ (samp_store hX hF hI hin hf3 hret1_17 (k := 10) (by omega) hpre hlen hT3 hFr
      (elist_dup hX hFr hE (by simp only [List.length_map, hlen]; omega) hret1_14)
      (Hp.keepL hF hH (fun b hb => List.mem_cons_of_mem _ hb) hret1_14 fun a ha => ?_) (by rw [e0]) (by rw [e1]) ?_)
    · rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨h1, by omega⟩
      · simp only [GenF.Layouts.Sponge.byteSize] at h2
        exact .inr (.inl ⟨h1, by simp only [GenF.Layouts.Transcript.byteSize]; omega⟩)
    · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ?_⟩
      show R .x8 = BitVec.ofNat 64 cb.addr + 0x80#64
      rw [h8 (by omega), h26]
  · exfalso
    obtain ⟨-, -, hT3, -⟩ := dup_post hX hF hin hT hg hret1_14 hret1_16
    rcases hT3.1.ground_cases with ⟨-, h0⟩ | ⟨e, he, -⟩
    · rw [h0] at hc; exact absurd hc (by decide)
    · exact absurd ((sample_ground t'.sponge).symm.trans he) (by simp)

-- One executor run through `duplex`'s call, the loads and the stores' windows on both arms.
set_option maxHeartbeats 415000 in
set_option rv_sym.heap true in
/-- **Sample 11** (label 239): `duplex`, its lanes into `cb`, to `SampAt 12` (the other arm is dead:
`duplex` leaves no ground challenge). -/
theorem samp11 {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hX : X.Ok need)
    (hDup : DuplexC X.env p L.duplex.idx GenF.Needs.Verifier.Transcript.Sponge.Duplex)
    (hk : ∀ r M, SampAt X 12 r M → At X p i Q rest 510 r M) {R : Reg → Word} {M : MachineState}
    (hS : SampAt X 11 R M) : At X p i Q rest 478 R M := by
  obtain ⟨hF, hI, ⟨h18, h20, h21, h22, h23⟩, -, -, h9, h19, chs, t', cb, ⟨hpre, hT, hFr, hE⟩, h26, h8, hH⟩ := hS
  have hR := And.intro hF.2.2.1 (And.intro h9 (And.intro h19 (And.intro h18 (And.intro h20 (And.intro h21
    (And.intro h22 (And.intro h23 h26)))))))
  obtain ⟨g, hAg, -⟩ := id hH
  have hin := live_in hAg fun b hb => List.mem_cons_of_mem _ hb
  have hg : t'.sponge.ground = none := pre_ground (j := 10) hpre
  have hlen := pre_length hpre
  have hn := hX.need_ge
  have hroom := hX.room
  have hal := hX.align
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hW := hX.win
  have hspn : X.sp.toNat = X.top.toNat - 656 := by
    have := at_toNat hX (o := 0) (by omega); simpa [Ctx.at_] using this
  have hcM : M.code = X.m.code := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hs : X.env.Static M := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWM : WindowsH X.env X.top M := hW.after hcM
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts X.env hW
  obtain ⟨ta8, taw, tast⟩ := tr_win hF
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  obtain ⟨-, hsz, c8, clo, chi, -⟩ := id hFr
  have hat : X.env.alloc.top = 0x78000000 := by rw [hX.alloc]; rfl
  have hab : X.env.alloc.bottom = 0x20000000 := by rw [hX.alloc]; rfl
  have hcb : (BitVec.ofNat 64 cb.addr).toNat = cb.addr := by rw [BitVec.toNat_ofNat]; omega
  have e0 : (BitVec.ofNat 64 cb.addr + 176#64).toNat = cb.addr + 176 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e1 : (BitVec.ofNat 64 cb.addr + 184#64).toNat = cb.addr + 184 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e2 : (BitVec.ofNat 64 cb.addr + 192#64).toNat = cb.addr + 192 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e3 : (BitVec.ofNat 64 cb.addr + 200#64).toNat = cb.addr + 200 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have hS0 := TranscriptStep.sponge0 hT.1
  unfold At
  rv_introT hR
  rv_symTH hp stop [510, 542] with [hL, hn] using [hDup t'.sponge]
  all_goals try first
    | (exact hWM.heap (by simp only [e0, e1, e2, e3]; omega) (by simp only [e0, e1, e2, e3]; omega))
    | (simp only [e0, e1, e2, e3]; omega)
    | (refine WindowsH.noCodeAt (hW.after ?_) (hWM.heap (by simp only [e0, e1, e2, e3]; omega)
          (by simp only [e0, e1, e2, e3]; omega)) (by decide)
       try simp only [MachineState.code_setMem]
       exact hret1_17.trans hcM)
  · obtain ⟨h24, h32, hT3, hf3⟩ := dup_post hX hF hin hT hg hret1_14 hret1_16
    rw [h24, h32]
    refine hk _ _ (samp_store hX hF hI hin hf3 hret1_17 (k := 11) (by omega) hpre hlen hT3 hFr
      (elist_dup hX hFr hE (by simp only [List.length_map, hlen]; omega) hret1_14)
      (Hp.keepL hF hH (fun b hb => List.mem_cons_of_mem _ hb) hret1_14 fun a ha => ?_) (by rw [e0]) (by rw [e1]) ?_)
    · rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨h1, by omega⟩
      · simp only [GenF.Layouts.Sponge.byteSize] at h2
        exact .inr (.inl ⟨h1, by simp only [GenF.Layouts.Transcript.byteSize]; omega⟩)
    · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ?_⟩
      show R .x8 = BitVec.ofNat 64 cb.addr + 0x80#64
      rw [h8 (by omega), h26]
  · exfalso
    obtain ⟨-, -, hT3, -⟩ := dup_post hX hF hin hT hg hret1_14 hret1_16
    rcases hT3.1.ground_cases with ⟨-, h0⟩ | ⟨e, he, -⟩
    · rw [h0] at hc; exact absurd hc (by decide)
    · exact absurd ((sample_ground t'.sponge).symm.trans he) (by simp)

-- One executor run through `duplex`'s call, the loads and the stores' windows on both arms.
set_option maxHeartbeats 415000 in
set_option rv_sym.heap true in
/-- **Sample 12** (label 255): `duplex`, its lanes into `cb`, to `SampAt 13` (the other arm is dead:
`duplex` leaves no ground challenge). -/
theorem samp12 {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hX : X.Ok need)
    (hDup : DuplexC X.env p L.duplex.idx GenF.Needs.Verifier.Transcript.Sponge.Duplex)
    (hk : ∀ r M, SampAt X 13 r M → At X p i Q rest 542 r M) {R : Reg → Word} {M : MachineState}
    (hS : SampAt X 12 R M) : At X p i Q rest 510 R M := by
  obtain ⟨hF, hI, ⟨h18, h20, h21, h22, h23⟩, -, -, h9, h19, chs, t', cb, ⟨hpre, hT, hFr, hE⟩, h26, h8, hH⟩ := hS
  have hR := And.intro hF.2.2.1 (And.intro h9 (And.intro h19 (And.intro h18 (And.intro h20 (And.intro h21
    (And.intro h22 (And.intro h23 h26)))))))
  obtain ⟨g, hAg, -⟩ := id hH
  have hin := live_in hAg fun b hb => List.mem_cons_of_mem _ hb
  have hg : t'.sponge.ground = none := pre_ground (j := 11) hpre
  have hlen := pre_length hpre
  have hn := hX.need_ge
  have hroom := hX.room
  have hal := hX.align
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hW := hX.win
  have hspn : X.sp.toNat = X.top.toNat - 656 := by
    have := at_toNat hX (o := 0) (by omega); simpa [Ctx.at_] using this
  have hcM : M.code = X.m.code := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hs : X.env.Static M := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWM : WindowsH X.env X.top M := hW.after hcM
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts X.env hW
  obtain ⟨ta8, taw, tast⟩ := tr_win hF
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  obtain ⟨-, hsz, c8, clo, chi, -⟩ := id hFr
  have hat : X.env.alloc.top = 0x78000000 := by rw [hX.alloc]; rfl
  have hab : X.env.alloc.bottom = 0x20000000 := by rw [hX.alloc]; rfl
  have hcb : (BitVec.ofNat 64 cb.addr).toNat = cb.addr := by rw [BitVec.toNat_ofNat]; omega
  have e0 : (BitVec.ofNat 64 cb.addr + 192#64).toNat = cb.addr + 192 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e1 : (BitVec.ofNat 64 cb.addr + 200#64).toNat = cb.addr + 200 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e2 : (BitVec.ofNat 64 cb.addr + 208#64).toNat = cb.addr + 208 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e3 : (BitVec.ofNat 64 cb.addr + 216#64).toNat = cb.addr + 216 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have hS0 := TranscriptStep.sponge0 hT.1
  unfold At
  rv_introT hR
  rv_symTH hp stop [542, 574] with [hL, hn] using [hDup t'.sponge]
  all_goals try first
    | (exact hWM.heap (by simp only [e0, e1, e2, e3]; omega) (by simp only [e0, e1, e2, e3]; omega))
    | (simp only [e0, e1, e2, e3]; omega)
    | (refine WindowsH.noCodeAt (hW.after ?_) (hWM.heap (by simp only [e0, e1, e2, e3]; omega)
          (by simp only [e0, e1, e2, e3]; omega)) (by decide)
       try simp only [MachineState.code_setMem]
       exact hret1_17.trans hcM)
  · obtain ⟨h24, h32, hT3, hf3⟩ := dup_post hX hF hin hT hg hret1_14 hret1_16
    rw [h24, h32]
    refine hk _ _ (samp_store hX hF hI hin hf3 hret1_17 (k := 12) (by omega) hpre hlen hT3 hFr
      (elist_dup hX hFr hE (by simp only [List.length_map, hlen]; omega) hret1_14)
      (Hp.keepL hF hH (fun b hb => List.mem_cons_of_mem _ hb) hret1_14 fun a ha => ?_) (by rw [e0]) (by rw [e1]) ?_)
    · rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨h1, by omega⟩
      · simp only [GenF.Layouts.Sponge.byteSize] at h2
        exact .inr (.inl ⟨h1, by simp only [GenF.Layouts.Transcript.byteSize]; omega⟩)
    · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ?_⟩
      show R .x8 = BitVec.ofNat 64 cb.addr + 0x80#64
      rw [h8 (by omega), h26]
  · exfalso
    obtain ⟨-, -, hT3, -⟩ := dup_post hX hF hin hT hg hret1_14 hret1_16
    rcases hT3.1.ground_cases with ⟨-, h0⟩ | ⟨e, he, -⟩
    · rw [h0] at hc; exact absurd hc (by decide)
    · exact absurd ((sample_ground t'.sponge).symm.trans he) (by simp)

-- One executor run through `duplex`'s call, the loads and the stores' windows on both arms.
set_option maxHeartbeats 415000 in
set_option rv_sym.heap true in
/-- **Sample 13** (label 271): `duplex`, its lanes into `cb`, to `SampAt 14` (the other arm is dead:
`duplex` leaves no ground challenge). -/
theorem samp13 {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hX : X.Ok need)
    (hDup : DuplexC X.env p L.duplex.idx GenF.Needs.Verifier.Transcript.Sponge.Duplex)
    (hk : ∀ r M, SampAt X 14 r M → At X p i Q rest 574 r M) {R : Reg → Word} {M : MachineState}
    (hS : SampAt X 13 R M) : At X p i Q rest 542 R M := by
  obtain ⟨hF, hI, ⟨h18, h20, h21, h22, h23⟩, -, -, h9, h19, chs, t', cb, ⟨hpre, hT, hFr, hE⟩, h26, h8, hH⟩ := hS
  have hR := And.intro hF.2.2.1 (And.intro h9 (And.intro h19 (And.intro h18 (And.intro h20 (And.intro h21
    (And.intro h22 (And.intro h23 h26)))))))
  obtain ⟨g, hAg, -⟩ := id hH
  have hin := live_in hAg fun b hb => List.mem_cons_of_mem _ hb
  have hg : t'.sponge.ground = none := pre_ground (j := 12) hpre
  have hlen := pre_length hpre
  have hn := hX.need_ge
  have hroom := hX.room
  have hal := hX.align
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hW := hX.win
  have hspn : X.sp.toNat = X.top.toNat - 656 := by
    have := at_toNat hX (o := 0) (by omega); simpa [Ctx.at_] using this
  have hcM : M.code = X.m.code := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hs : X.env.Static M := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWM : WindowsH X.env X.top M := hW.after hcM
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts X.env hW
  obtain ⟨ta8, taw, tast⟩ := tr_win hF
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  obtain ⟨-, hsz, c8, clo, chi, -⟩ := id hFr
  have hat : X.env.alloc.top = 0x78000000 := by rw [hX.alloc]; rfl
  have hab : X.env.alloc.bottom = 0x20000000 := by rw [hX.alloc]; rfl
  have hcb : (BitVec.ofNat 64 cb.addr).toNat = cb.addr := by rw [BitVec.toNat_ofNat]; omega
  have e0 : (BitVec.ofNat 64 cb.addr + 208#64).toNat = cb.addr + 208 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e1 : (BitVec.ofNat 64 cb.addr + 216#64).toNat = cb.addr + 216 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e2 : (BitVec.ofNat 64 cb.addr + 224#64).toNat = cb.addr + 224 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e3 : (BitVec.ofNat 64 cb.addr + 232#64).toNat = cb.addr + 232 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have hS0 := TranscriptStep.sponge0 hT.1
  unfold At
  rv_introT hR
  rv_symTH hp stop [574, 600] with [hL, hn] using [hDup t'.sponge]
  all_goals try first
    | (exact hWM.heap (by simp only [e0, e1, e2, e3]; omega) (by simp only [e0, e1, e2, e3]; omega))
    | (simp only [e0, e1, e2, e3]; omega)
    | (refine WindowsH.noCodeAt (hW.after ?_) (hWM.heap (by simp only [e0, e1, e2, e3]; omega)
          (by simp only [e0, e1, e2, e3]; omega)) (by decide)
       try simp only [MachineState.code_setMem]
       exact hret1_17.trans hcM)
  · obtain ⟨h24, h32, hT3, hf3⟩ := dup_post hX hF hin hT hg hret1_14 hret1_16
    rw [h24, h32]
    refine hk _ _ (samp_store hX hF hI hin hf3 hret1_17 (k := 13) (by omega) hpre hlen hT3 hFr
      (elist_dup hX hFr hE (by simp only [List.length_map, hlen]; omega) hret1_14)
      (Hp.keepL hF hH (fun b hb => List.mem_cons_of_mem _ hb) hret1_14 fun a ha => ?_) (by rw [e0]) (by rw [e1]) ?_)
    · rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨h1, by omega⟩
      · simp only [GenF.Layouts.Sponge.byteSize] at h2
        exact .inr (.inl ⟨h1, by simp only [GenF.Layouts.Transcript.byteSize]; omega⟩)
    · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ?_⟩
      show R .x8 = BitVec.ofNat 64 cb.addr + 0x80#64
      rw [h8 (by omega), h26]
  · exfalso
    obtain ⟨-, -, hT3, -⟩ := dup_post hX hF hin hT hg hret1_14 hret1_16
    rcases hT3.1.ground_cases with ⟨-, h0⟩ | ⟨e, he, -⟩
    · rw [h0] at hc; exact absurd hc (by decide)
    · exact absurd ((sample_ground t'.sponge).symm.trans he) (by simp)

-- One executor run through `duplex`'s call, the loads and the stores' windows on both arms.
set_option maxHeartbeats 320000 in
set_option rv_sym.heap true in
/-- **Sample 14** (label 287): `duplex`, its lanes into `cb`, to `SampAt 15` (the other arm is dead:
`duplex` leaves no ground challenge). -/
theorem samp14 {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hX : X.Ok need)
    (hDup : DuplexC X.env p L.duplex.idx GenF.Needs.Verifier.Transcript.Sponge.Duplex)
    (hk : ∀ r M, SampAt X 15 r M → At X p i Q rest 600 r M) {R : Reg → Word} {M : MachineState}
    (hS : SampAt X 14 R M) : At X p i Q rest 574 R M := by
  obtain ⟨hF, hI, ⟨h18, h20, h21, h22, h23⟩, -, -, h9, h19, chs, t', cb, ⟨hpre, hT, hFr, hE⟩, h26, h8, hH⟩ := hS
  have hR := And.intro hF.2.2.1 (And.intro h9 (And.intro h19 (And.intro h18 (And.intro h20 (And.intro h21
    (And.intro h22 (And.intro h23 h26)))))))
  obtain ⟨g, hAg, -⟩ := id hH
  have hin := live_in hAg fun b hb => List.mem_cons_of_mem _ hb
  have hg : t'.sponge.ground = none := pre_ground (j := 13) hpre
  have hlen := pre_length hpre
  have hn := hX.need_ge
  have hroom := hX.room
  have hal := hX.align
  simp only [GenF.Needs.Verifier.RingSwitch.RingSwitch] at hn
  have hW := hX.win
  have hspn : X.sp.toNat = X.top.toNat - 656 := by
    have := at_toNat hX (o := 0) (by omega); simpa [Ctx.at_] using this
  have hcM : M.code = X.m.code := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hs : X.env.Static M := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hWM : WindowsH X.env X.top M := hW.after hcM
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts X.env hW
  obtain ⟨ta8, taw, tast⟩ := tr_win hF
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  obtain ⟨-, hsz, c8, clo, chi, -⟩ := id hFr
  have hat : X.env.alloc.top = 0x78000000 := by rw [hX.alloc]; rfl
  have hab : X.env.alloc.bottom = 0x20000000 := by rw [hX.alloc]; rfl
  have hcb : (BitVec.ofNat 64 cb.addr).toNat = cb.addr := by rw [BitVec.toNat_ofNat]; omega
  have e0 : (BitVec.ofNat 64 cb.addr + 224#64).toNat = cb.addr + 224 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e1 : (BitVec.ofNat 64 cb.addr + 232#64).toNat = cb.addr + 232 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have hS0 := TranscriptStep.sponge0 hT.1
  unfold At
  rv_introT hR
  rv_symTH hp stop [600, 610] with [hL, hn] using [hDup t'.sponge]
  all_goals try first
    | (exact hWM.heap (by simp only [e0, e1]; omega) (by simp only [e0, e1]; omega))
    | (simp only [e0, e1]; omega)
    | (refine WindowsH.noCodeAt (hW.after ?_) (hWM.heap (by simp only [e0, e1]; omega)
          (by simp only [e0, e1]; omega)) (by decide)
       try simp only [MachineState.code_setMem]
       exact hret1_17.trans hcM)
  · exfalso
    obtain ⟨-, -, hT3, -⟩ := dup_post hX hF hin hT hg hret1_14 hret1_16
    rcases hT3.1.ground_cases with ⟨-, h0⟩ | ⟨e, he, -⟩
    · rw [h0] at hc; exact hc (by decide)
    · exact absurd ((sample_ground t'.sponge).symm.trans he) (by simp)
  · obtain ⟨h24, h32, hT3, hf3⟩ := dup_post hX hF hin hT hg hret1_14 hret1_16
    rw [h24, h32]
    refine hk _ _ (samp_store hX hF hI hin hf3 hret1_17 (k := 14) (by omega) hpre hlen hT3 hFr
      (elist_dup hX hFr hE (by simp only [List.length_map, hlen]; omega) hret1_14)
      (Hp.keepL hF hH (fun b hb => List.mem_cons_of_mem _ hb) hret1_14 fun a ha => ?_) (by rw [e0]) (by rw [e1]) ?_)
    · rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨h1, by omega⟩
      · simp only [GenF.Layouts.Sponge.byteSize] at h2
        exact .inr (.inl ⟨h1, by simp only [GenF.Layouts.Transcript.byteSize]; omega⟩)
    · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ?_⟩
      show R .x8 = BitVec.ofNat 64 cb.addr + 0x80#64
      rw [h8 (by omega), h26]

/-- **Part E**: from `SampAt 8` at label 190 to `SampAt 15` at label 300. -/
theorem partE {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hX : X.Ok need)
    (hDup : DuplexC X.env p L.duplex.idx GenF.Needs.Verifier.Transcript.Sponge.Duplex)
    (hk : ∀ r M, SampAt X 15 r M → At X p i Q rest 600 r M) {R : Reg → Word} {M : MachineState}
    (hS : SampAt X 8 R M) : At X p i Q rest 380 R M :=
  samp8 hp hL hX hDup (fun _ _ h9 => samp9 hp hL hX hDup (fun _ _ h10 => samp10 hp hL hX hDup (fun _ _ h11 =>
    samp11 hp hL hX hDup (fun _ _ h12 => samp12 hp hL hX hDup (fun _ _ h13 => samp13 hp hL hX hDup (fun _ _ h14 =>
      samp14 hp hL hX hDup hk h14) h13) h12) h11) h10) h9) hS

end Rv64mc.ProofF.RingSwitch2
