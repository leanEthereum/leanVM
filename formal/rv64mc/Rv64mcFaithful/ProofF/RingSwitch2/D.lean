/-
  Rv64mcFaithful.ProofF.RingSwitch2.D

  **Part D of `ring_switch`** (labels 77 to 189, `Defs.lean`'s map): samples 1 to 7, each `duplex` and its lanes
  into the challenges' buffer, from `SampAt 1` to `SampAt 8`.

  ## Main results

  * `pre_length`, `elist_dup`
  * `samp1` to `samp7`: `SampAt k` to `SampAt (k + 1)`
  * `partD`
  * `get_ne`, `blk_notW`, `blk_disj`, `fresh_of'`: store, block and allocation helpers of parts F to O
-/

import Rv64mcFaithful.ProofF.RingSwitch2.C

namespace Rv64mc.ProofF.RingSwitch2

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared.Contracts
open Rv64mc.ProofF.Auto (allocFacts)
open Rv64mc.GenF.Verifier.RingSwitch.RingSwitch (Link tmpl)

/-- The prefix's samples number `k`. -/
theorem pre_length {X : Ctx} {k : Nat} {chs : List LeanVM.Parameters.E} {t : Model.TState}
    (h : pre X k = some (chs, t)) : chs.length = k := by
  rcases hg : (Model.TM.grindCheck 13).run X.t with _ | ⟨⟨⟩, t1⟩
  · simp [pre, hg] at h
  obtain ⟨xs, tk, hj, hl⟩ := Model.samples_some k t1
  have hp : pre X k = some (xs, tk) := by simp [pre, hg, hj]
  rw [hp, Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.1, hl]

/-- **The challenges' buffer kept by `duplex`**, which writes its stack and the sponge. -/
theorem elist_dup {X : Ctx} {need : Nat} (hX : X.Ok need) {M m1 : MachineState} {cb : Hole} (hFr : Fresh X cb 256)
    {xs : List (Word × Word)} (hE : EListAtH M (BitVec.ofNat 64 cb.addr) xs) (hl : xs.length ≤ 16)
    (h14 : ∀ a : Word, ¬StackW X.env X.sp (fun a => (X.regs .x14).toNat ≤ a.toNat ∧
      a.toNat < (X.regs .x14).toNat + GenF.Layouts.Sponge.byteSize) a → m1.getMem a = M.getMem a) :
    EListAtH m1 (BitVec.ofNat 64 cb.addr) xs := by
  obtain ⟨-, hsz, -, hlo, hhi, -, hAT, -⟩ := hFr
  have hat : X.env.alloc.top = 0x78000000 := by rw [hX.alloc]; rfl
  have hcb : (BitVec.ofNat 64 cb.addr).toNat = cb.addr := by rw [BitVec.toNat_ofNat]; omega
  have h256 : alignSize 256 = 256 := alignSize_eq ⟨32, rfl⟩ (by decide)
  rw [h256] at hsz
  have hTa : cb.addr + 256 ≤ (X.regs .x14).toNat ∨ (X.regs .x14).toNat + 360 ≤ cb.addr := by
    rcases hAT with h | h <;> simp only [hcb, hsz, GenF.Layouts.Transcript.byteSize] at h <;> omega
  have hst := hX.win.stackLimit_ge
  refine elistAtH_keep hE h14 fun a h1 h2 hw => ?_
  rw [hcb] at h1 h2
  rcases hw with ⟨h3, -⟩ | ⟨h3, h4⟩
  · omega
  · simp only [GenF.Layouts.Sponge.byteSize] at h4; omega

-- One executor run through `duplex`'s call, the loads and the stores' windows on both arms.
set_option maxHeartbeats 460000 in
set_option rv_sym.heap true in
/-- **Sample 1** (label 77): `duplex`, its lanes into `cb`, to `SampAt 2` (the other arm is dead:
`duplex` leaves no ground challenge). -/
theorem samp1 {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hX : X.Ok need)
    (hDup : DuplexC X.env p L.duplex.idx GenF.Needs.Verifier.Transcript.Sponge.Duplex)
    (hk : ∀ r M, SampAt X 2 r M → At X p i Q rest 186 r M) {R : Reg → Word} {M : MachineState}
    (hS : SampAt X 1 R M) : At X p i Q rest 154 R M := by
  obtain ⟨hF, hI, ⟨h18, h20, h21, h22, h23⟩, -, -, h9, h19, chs, t', cb, ⟨hpre, hT, hFr, hE⟩, h26, -, hH⟩ := hS
  have hR := And.intro hF.2.2.1 (And.intro h9 (And.intro h19 (And.intro h18 (And.intro h20 (And.intro h21
    (And.intro h22 (And.intro h23 h26)))))))
  obtain ⟨g, hAg, -⟩ := id hH
  have hin := live_in hAg fun b hb => List.mem_cons_of_mem _ hb
  have hg : t'.sponge.ground = none := pre_ground (j := 0) hpre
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
  have e0 : (BitVec.ofNat 64 cb.addr + 16#64).toNat = cb.addr + 16 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e1 : (BitVec.ofNat 64 cb.addr + 24#64).toNat = cb.addr + 24 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e2 : (BitVec.ofNat 64 cb.addr + 32#64).toNat = cb.addr + 32 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e3 : (BitVec.ofNat 64 cb.addr + 40#64).toNat = cb.addr + 40 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have hS0 := TranscriptStep.sponge0 hT.1
  unfold At
  rv_introT hR
  rv_symTH hp stop [186, 218] with [hL, hn] using [hDup t'.sponge]
  all_goals try first
    | (exact hWM.heap (by simp only [e0, e1, e2, e3]; omega) (by simp only [e0, e1, e2, e3]; omega))
    | (simp only [e0, e1, e2, e3]; omega)
    | (refine WindowsH.noCodeAt (hW.after ?_) (hWM.heap (by simp only [e0, e1, e2, e3]; omega)
          (by simp only [e0, e1, e2, e3]; omega)) (by decide)
       try simp only [MachineState.code_setMem]
       exact hret1_17.trans hcM)
  · obtain ⟨h24, h32, hT3, hf3⟩ := dup_post hX hF hin hT hg hret1_14 hret1_16
    rw [h24, h32]
    refine hk _ _ (samp_store hX hF hI hin hf3 hret1_17 (k := 1) (by omega) hpre hlen hT3 hFr
      (elist_dup hX hFr hE (by simp only [List.length_map, hlen]; omega) hret1_14)
      (Hp.keepL hF hH (fun b hb => List.mem_cons_of_mem _ hb) hret1_14 fun a ha => ?_) (by rw [e0]) (by rw [e1]) ?_)
    · rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨h1, by omega⟩
      · simp only [GenF.Layouts.Sponge.byteSize] at h2
        exact .inr (.inl ⟨h1, by simp only [GenF.Layouts.Transcript.byteSize]; omega⟩)
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => absurd h (by omega)⟩
  · exfalso
    obtain ⟨-, -, hT3, -⟩ := dup_post hX hF hin hT hg hret1_14 hret1_16
    rcases hT3.1.ground_cases with ⟨-, h0⟩ | ⟨e, he, -⟩
    · rw [h0] at hc; exact absurd hc (by decide)
    · exact absurd ((sample_ground t'.sponge).symm.trans he) (by simp)

-- One executor run through `duplex`'s call, the loads and the stores' windows on both arms.
set_option maxHeartbeats 415000 in
set_option rv_sym.heap true in
/-- **Sample 2** (label 93): `duplex`, its lanes into `cb`, to `SampAt 3` (the other arm is dead:
`duplex` leaves no ground challenge). -/
theorem samp2 {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hX : X.Ok need)
    (hDup : DuplexC X.env p L.duplex.idx GenF.Needs.Verifier.Transcript.Sponge.Duplex)
    (hk : ∀ r M, SampAt X 3 r M → At X p i Q rest 218 r M) {R : Reg → Word} {M : MachineState}
    (hS : SampAt X 2 R M) : At X p i Q rest 186 R M := by
  obtain ⟨hF, hI, ⟨h18, h20, h21, h22, h23⟩, -, -, h9, h19, chs, t', cb, ⟨hpre, hT, hFr, hE⟩, h26, -, hH⟩ := hS
  have hR := And.intro hF.2.2.1 (And.intro h9 (And.intro h19 (And.intro h18 (And.intro h20 (And.intro h21
    (And.intro h22 (And.intro h23 h26)))))))
  obtain ⟨g, hAg, -⟩ := id hH
  have hin := live_in hAg fun b hb => List.mem_cons_of_mem _ hb
  have hg : t'.sponge.ground = none := pre_ground (j := 1) hpre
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
  have e0 : (BitVec.ofNat 64 cb.addr + 32#64).toNat = cb.addr + 32 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e1 : (BitVec.ofNat 64 cb.addr + 40#64).toNat = cb.addr + 40 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e2 : (BitVec.ofNat 64 cb.addr + 48#64).toNat = cb.addr + 48 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e3 : (BitVec.ofNat 64 cb.addr + 56#64).toNat = cb.addr + 56 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have hS0 := TranscriptStep.sponge0 hT.1
  unfold At
  rv_introT hR
  rv_symTH hp stop [218, 250] with [hL, hn] using [hDup t'.sponge]
  all_goals try first
    | (exact hWM.heap (by simp only [e0, e1, e2, e3]; omega) (by simp only [e0, e1, e2, e3]; omega))
    | (simp only [e0, e1, e2, e3]; omega)
    | (refine WindowsH.noCodeAt (hW.after ?_) (hWM.heap (by simp only [e0, e1, e2, e3]; omega)
          (by simp only [e0, e1, e2, e3]; omega)) (by decide)
       try simp only [MachineState.code_setMem]
       exact hret1_17.trans hcM)
  · obtain ⟨h24, h32, hT3, hf3⟩ := dup_post hX hF hin hT hg hret1_14 hret1_16
    rw [h24, h32]
    refine hk _ _ (samp_store hX hF hI hin hf3 hret1_17 (k := 2) (by omega) hpre hlen hT3 hFr
      (elist_dup hX hFr hE (by simp only [List.length_map, hlen]; omega) hret1_14)
      (Hp.keepL hF hH (fun b hb => List.mem_cons_of_mem _ hb) hret1_14 fun a ha => ?_) (by rw [e0]) (by rw [e1]) ?_)
    · rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨h1, by omega⟩
      · simp only [GenF.Layouts.Sponge.byteSize] at h2
        exact .inr (.inl ⟨h1, by simp only [GenF.Layouts.Transcript.byteSize]; omega⟩)
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => absurd h (by omega)⟩
  · exfalso
    obtain ⟨-, -, hT3, -⟩ := dup_post hX hF hin hT hg hret1_14 hret1_16
    rcases hT3.1.ground_cases with ⟨-, h0⟩ | ⟨e, he, -⟩
    · rw [h0] at hc; exact absurd hc (by decide)
    · exact absurd ((sample_ground t'.sponge).symm.trans he) (by simp)

-- One executor run through `duplex`'s call, the loads and the stores' windows on both arms.
set_option maxHeartbeats 415000 in
set_option rv_sym.heap true in
/-- **Sample 3** (label 109): `duplex`, its lanes into `cb`, to `SampAt 4` (the other arm is dead:
`duplex` leaves no ground challenge). -/
theorem samp3 {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hX : X.Ok need)
    (hDup : DuplexC X.env p L.duplex.idx GenF.Needs.Verifier.Transcript.Sponge.Duplex)
    (hk : ∀ r M, SampAt X 4 r M → At X p i Q rest 250 r M) {R : Reg → Word} {M : MachineState}
    (hS : SampAt X 3 R M) : At X p i Q rest 218 R M := by
  obtain ⟨hF, hI, ⟨h18, h20, h21, h22, h23⟩, -, -, h9, h19, chs, t', cb, ⟨hpre, hT, hFr, hE⟩, h26, -, hH⟩ := hS
  have hR := And.intro hF.2.2.1 (And.intro h9 (And.intro h19 (And.intro h18 (And.intro h20 (And.intro h21
    (And.intro h22 (And.intro h23 h26)))))))
  obtain ⟨g, hAg, -⟩ := id hH
  have hin := live_in hAg fun b hb => List.mem_cons_of_mem _ hb
  have hg : t'.sponge.ground = none := pre_ground (j := 2) hpre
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
  have e0 : (BitVec.ofNat 64 cb.addr + 48#64).toNat = cb.addr + 48 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e1 : (BitVec.ofNat 64 cb.addr + 56#64).toNat = cb.addr + 56 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e2 : (BitVec.ofNat 64 cb.addr + 64#64).toNat = cb.addr + 64 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e3 : (BitVec.ofNat 64 cb.addr + 72#64).toNat = cb.addr + 72 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have hS0 := TranscriptStep.sponge0 hT.1
  unfold At
  rv_introT hR
  rv_symTH hp stop [250, 282] with [hL, hn] using [hDup t'.sponge]
  all_goals try first
    | (exact hWM.heap (by simp only [e0, e1, e2, e3]; omega) (by simp only [e0, e1, e2, e3]; omega))
    | (simp only [e0, e1, e2, e3]; omega)
    | (refine WindowsH.noCodeAt (hW.after ?_) (hWM.heap (by simp only [e0, e1, e2, e3]; omega)
          (by simp only [e0, e1, e2, e3]; omega)) (by decide)
       try simp only [MachineState.code_setMem]
       exact hret1_17.trans hcM)
  · obtain ⟨h24, h32, hT3, hf3⟩ := dup_post hX hF hin hT hg hret1_14 hret1_16
    rw [h24, h32]
    refine hk _ _ (samp_store hX hF hI hin hf3 hret1_17 (k := 3) (by omega) hpre hlen hT3 hFr
      (elist_dup hX hFr hE (by simp only [List.length_map, hlen]; omega) hret1_14)
      (Hp.keepL hF hH (fun b hb => List.mem_cons_of_mem _ hb) hret1_14 fun a ha => ?_) (by rw [e0]) (by rw [e1]) ?_)
    · rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨h1, by omega⟩
      · simp only [GenF.Layouts.Sponge.byteSize] at h2
        exact .inr (.inl ⟨h1, by simp only [GenF.Layouts.Transcript.byteSize]; omega⟩)
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => absurd h (by omega)⟩
  · exfalso
    obtain ⟨-, -, hT3, -⟩ := dup_post hX hF hin hT hg hret1_14 hret1_16
    rcases hT3.1.ground_cases with ⟨-, h0⟩ | ⟨e, he, -⟩
    · rw [h0] at hc; exact absurd hc (by decide)
    · exact absurd ((sample_ground t'.sponge).symm.trans he) (by simp)

-- One executor run through `duplex`'s call, the loads and the stores' windows on both arms.
set_option maxHeartbeats 415000 in
set_option rv_sym.heap true in
/-- **Sample 4** (label 125): `duplex`, its lanes into `cb`, to `SampAt 5` (the other arm is dead:
`duplex` leaves no ground challenge). -/
theorem samp4 {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hX : X.Ok need)
    (hDup : DuplexC X.env p L.duplex.idx GenF.Needs.Verifier.Transcript.Sponge.Duplex)
    (hk : ∀ r M, SampAt X 5 r M → At X p i Q rest 282 r M) {R : Reg → Word} {M : MachineState}
    (hS : SampAt X 4 R M) : At X p i Q rest 250 R M := by
  obtain ⟨hF, hI, ⟨h18, h20, h21, h22, h23⟩, -, -, h9, h19, chs, t', cb, ⟨hpre, hT, hFr, hE⟩, h26, -, hH⟩ := hS
  have hR := And.intro hF.2.2.1 (And.intro h9 (And.intro h19 (And.intro h18 (And.intro h20 (And.intro h21
    (And.intro h22 (And.intro h23 h26)))))))
  obtain ⟨g, hAg, -⟩ := id hH
  have hin := live_in hAg fun b hb => List.mem_cons_of_mem _ hb
  have hg : t'.sponge.ground = none := pre_ground (j := 3) hpre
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
  have e0 : (BitVec.ofNat 64 cb.addr + 64#64).toNat = cb.addr + 64 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e1 : (BitVec.ofNat 64 cb.addr + 72#64).toNat = cb.addr + 72 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e2 : (BitVec.ofNat 64 cb.addr + 80#64).toNat = cb.addr + 80 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e3 : (BitVec.ofNat 64 cb.addr + 88#64).toNat = cb.addr + 88 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have hS0 := TranscriptStep.sponge0 hT.1
  unfold At
  rv_introT hR
  rv_symTH hp stop [282, 314] with [hL, hn] using [hDup t'.sponge]
  all_goals try first
    | (exact hWM.heap (by simp only [e0, e1, e2, e3]; omega) (by simp only [e0, e1, e2, e3]; omega))
    | (simp only [e0, e1, e2, e3]; omega)
    | (refine WindowsH.noCodeAt (hW.after ?_) (hWM.heap (by simp only [e0, e1, e2, e3]; omega)
          (by simp only [e0, e1, e2, e3]; omega)) (by decide)
       try simp only [MachineState.code_setMem]
       exact hret1_17.trans hcM)
  · obtain ⟨h24, h32, hT3, hf3⟩ := dup_post hX hF hin hT hg hret1_14 hret1_16
    rw [h24, h32]
    refine hk _ _ (samp_store hX hF hI hin hf3 hret1_17 (k := 4) (by omega) hpre hlen hT3 hFr
      (elist_dup hX hFr hE (by simp only [List.length_map, hlen]; omega) hret1_14)
      (Hp.keepL hF hH (fun b hb => List.mem_cons_of_mem _ hb) hret1_14 fun a ha => ?_) (by rw [e0]) (by rw [e1]) ?_)
    · rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨h1, by omega⟩
      · simp only [GenF.Layouts.Sponge.byteSize] at h2
        exact .inr (.inl ⟨h1, by simp only [GenF.Layouts.Transcript.byteSize]; omega⟩)
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => absurd h (by omega)⟩
  · exfalso
    obtain ⟨-, -, hT3, -⟩ := dup_post hX hF hin hT hg hret1_14 hret1_16
    rcases hT3.1.ground_cases with ⟨-, h0⟩ | ⟨e, he, -⟩
    · rw [h0] at hc; exact absurd hc (by decide)
    · exact absurd ((sample_ground t'.sponge).symm.trans he) (by simp)

-- One executor run through `duplex`'s call, the loads and the stores' windows on both arms.
set_option maxHeartbeats 415000 in
set_option rv_sym.heap true in
/-- **Sample 5** (label 141): `duplex`, its lanes into `cb`, to `SampAt 6` (the other arm is dead:
`duplex` leaves no ground challenge). -/
theorem samp5 {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hX : X.Ok need)
    (hDup : DuplexC X.env p L.duplex.idx GenF.Needs.Verifier.Transcript.Sponge.Duplex)
    (hk : ∀ r M, SampAt X 6 r M → At X p i Q rest 314 r M) {R : Reg → Word} {M : MachineState}
    (hS : SampAt X 5 R M) : At X p i Q rest 282 R M := by
  obtain ⟨hF, hI, ⟨h18, h20, h21, h22, h23⟩, -, -, h9, h19, chs, t', cb, ⟨hpre, hT, hFr, hE⟩, h26, -, hH⟩ := hS
  have hR := And.intro hF.2.2.1 (And.intro h9 (And.intro h19 (And.intro h18 (And.intro h20 (And.intro h21
    (And.intro h22 (And.intro h23 h26)))))))
  obtain ⟨g, hAg, -⟩ := id hH
  have hin := live_in hAg fun b hb => List.mem_cons_of_mem _ hb
  have hg : t'.sponge.ground = none := pre_ground (j := 4) hpre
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
  have e0 : (BitVec.ofNat 64 cb.addr + 80#64).toNat = cb.addr + 80 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e1 : (BitVec.ofNat 64 cb.addr + 88#64).toNat = cb.addr + 88 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e2 : (BitVec.ofNat 64 cb.addr + 96#64).toNat = cb.addr + 96 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e3 : (BitVec.ofNat 64 cb.addr + 104#64).toNat = cb.addr + 104 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have hS0 := TranscriptStep.sponge0 hT.1
  unfold At
  rv_introT hR
  rv_symTH hp stop [314, 346] with [hL, hn] using [hDup t'.sponge]
  all_goals try first
    | (exact hWM.heap (by simp only [e0, e1, e2, e3]; omega) (by simp only [e0, e1, e2, e3]; omega))
    | (simp only [e0, e1, e2, e3]; omega)
    | (refine WindowsH.noCodeAt (hW.after ?_) (hWM.heap (by simp only [e0, e1, e2, e3]; omega)
          (by simp only [e0, e1, e2, e3]; omega)) (by decide)
       try simp only [MachineState.code_setMem]
       exact hret1_17.trans hcM)
  · obtain ⟨h24, h32, hT3, hf3⟩ := dup_post hX hF hin hT hg hret1_14 hret1_16
    rw [h24, h32]
    refine hk _ _ (samp_store hX hF hI hin hf3 hret1_17 (k := 5) (by omega) hpre hlen hT3 hFr
      (elist_dup hX hFr hE (by simp only [List.length_map, hlen]; omega) hret1_14)
      (Hp.keepL hF hH (fun b hb => List.mem_cons_of_mem _ hb) hret1_14 fun a ha => ?_) (by rw [e0]) (by rw [e1]) ?_)
    · rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨h1, by omega⟩
      · simp only [GenF.Layouts.Sponge.byteSize] at h2
        exact .inr (.inl ⟨h1, by simp only [GenF.Layouts.Transcript.byteSize]; omega⟩)
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => absurd h (by omega)⟩
  · exfalso
    obtain ⟨-, -, hT3, -⟩ := dup_post hX hF hin hT hg hret1_14 hret1_16
    rcases hT3.1.ground_cases with ⟨-, h0⟩ | ⟨e, he, -⟩
    · rw [h0] at hc; exact absurd hc (by decide)
    · exact absurd ((sample_ground t'.sponge).symm.trans he) (by simp)

-- One executor run through `duplex`'s call, the loads and the stores' windows on both arms.
set_option maxHeartbeats 415000 in
set_option rv_sym.heap true in
/-- **Sample 6** (label 157): `duplex`, its lanes into `cb`, to `SampAt 7` (the other arm is dead:
`duplex` leaves no ground challenge). -/
theorem samp6 {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hX : X.Ok need)
    (hDup : DuplexC X.env p L.duplex.idx GenF.Needs.Verifier.Transcript.Sponge.Duplex)
    (hk : ∀ r M, SampAt X 7 r M → At X p i Q rest 346 r M) {R : Reg → Word} {M : MachineState}
    (hS : SampAt X 6 R M) : At X p i Q rest 314 R M := by
  obtain ⟨hF, hI, ⟨h18, h20, h21, h22, h23⟩, -, -, h9, h19, chs, t', cb, ⟨hpre, hT, hFr, hE⟩, h26, -, hH⟩ := hS
  have hR := And.intro hF.2.2.1 (And.intro h9 (And.intro h19 (And.intro h18 (And.intro h20 (And.intro h21
    (And.intro h22 (And.intro h23 h26)))))))
  obtain ⟨g, hAg, -⟩ := id hH
  have hin := live_in hAg fun b hb => List.mem_cons_of_mem _ hb
  have hg : t'.sponge.ground = none := pre_ground (j := 5) hpre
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
  have e0 : (BitVec.ofNat 64 cb.addr + 96#64).toNat = cb.addr + 96 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e1 : (BitVec.ofNat 64 cb.addr + 104#64).toNat = cb.addr + 104 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e2 : (BitVec.ofNat 64 cb.addr + 112#64).toNat = cb.addr + 112 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e3 : (BitVec.ofNat 64 cb.addr + 120#64).toNat = cb.addr + 120 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have hS0 := TranscriptStep.sponge0 hT.1
  unfold At
  rv_introT hR
  rv_symTH hp stop [346, 380] with [hL, hn] using [hDup t'.sponge]
  all_goals try first
    | (exact hWM.heap (by simp only [e0, e1, e2, e3]; omega) (by simp only [e0, e1, e2, e3]; omega))
    | (simp only [e0, e1, e2, e3]; omega)
    | (refine WindowsH.noCodeAt (hW.after ?_) (hWM.heap (by simp only [e0, e1, e2, e3]; omega)
          (by simp only [e0, e1, e2, e3]; omega)) (by decide)
       try simp only [MachineState.code_setMem]
       exact hret1_17.trans hcM)
  · obtain ⟨h24, h32, hT3, hf3⟩ := dup_post hX hF hin hT hg hret1_14 hret1_16
    rw [h24, h32]
    refine hk _ _ (samp_store hX hF hI hin hf3 hret1_17 (k := 6) (by omega) hpre hlen hT3 hFr
      (elist_dup hX hFr hE (by simp only [List.length_map, hlen]; omega) hret1_14)
      (Hp.keepL hF hH (fun b hb => List.mem_cons_of_mem _ hb) hret1_14 fun a ha => ?_) (by rw [e0]) (by rw [e1]) ?_)
    · rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨h1, by omega⟩
      · simp only [GenF.Layouts.Sponge.byteSize] at h2
        exact .inr (.inl ⟨h1, by simp only [GenF.Layouts.Transcript.byteSize]; omega⟩)
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => absurd h (by omega)⟩
  · exfalso
    obtain ⟨-, -, hT3, -⟩ := dup_post hX hF hin hT hg hret1_14 hret1_16
    rcases hT3.1.ground_cases with ⟨-, h0⟩ | ⟨e, he, -⟩
    · rw [h0] at hc; exact absurd hc (by decide)
    · exact absurd ((sample_ground t'.sponge).symm.trans he) (by simp)

-- One executor run through `duplex`'s call, the loads and the stores' windows on both arms.
set_option maxHeartbeats 415000 in
set_option rv_sym.heap true in
/-- **Sample 7** (label 173): `duplex`, its lanes into `cb`, to `SampAt 8` (the other arm is dead:
`duplex` leaves no ground challenge). -/
theorem samp7 {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hX : X.Ok need)
    (hDup : DuplexC X.env p L.duplex.idx GenF.Needs.Verifier.Transcript.Sponge.Duplex)
    (hk : ∀ r M, SampAt X 8 r M → At X p i Q rest 380 r M) {R : Reg → Word} {M : MachineState}
    (hS : SampAt X 7 R M) : At X p i Q rest 346 R M := by
  obtain ⟨hF, hI, ⟨h18, h20, h21, h22, h23⟩, -, -, h9, h19, chs, t', cb, ⟨hpre, hT, hFr, hE⟩, h26, -, hH⟩ := hS
  have hR := And.intro hF.2.2.1 (And.intro h9 (And.intro h19 (And.intro h18 (And.intro h20 (And.intro h21
    (And.intro h22 (And.intro h23 h26)))))))
  obtain ⟨g, hAg, -⟩ := id hH
  have hin := live_in hAg fun b hb => List.mem_cons_of_mem _ hb
  have hg : t'.sponge.ground = none := pre_ground (j := 6) hpre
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
  have e0 : (BitVec.ofNat 64 cb.addr + 112#64).toNat = cb.addr + 112 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e1 : (BitVec.ofNat 64 cb.addr + 120#64).toNat = cb.addr + 120 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e2 : (BitVec.ofNat 64 cb.addr + 128#64).toNat = cb.addr + 128 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have e3 : (BitVec.ofNat 64 cb.addr + 136#64).toNat = cb.addr + 136 := by
    rw [BitVec.toNat_add, hcb, BitVec.toNat_ofNat]; omega
  have hS0 := TranscriptStep.sponge0 hT.1
  unfold At
  rv_introT hR
  rv_symTH hp stop [380, 414] with [hL, hn] using [hDup t'.sponge]
  all_goals try first
    | (exact hWM.heap (by simp only [e0, e1, e2, e3]; omega) (by simp only [e0, e1, e2, e3]; omega))
    | (simp only [e0, e1, e2, e3]; omega)
    | (refine WindowsH.noCodeAt (hW.after ?_) (hWM.heap (by simp only [e0, e1, e2, e3]; omega)
          (by simp only [e0, e1, e2, e3]; omega)) (by decide)
       try simp only [MachineState.code_setMem]
       exact hret1_17.trans hcM)
  · obtain ⟨h24, h32, hT3, hf3⟩ := dup_post hX hF hin hT hg hret1_14 hret1_16
    rw [h24, h32]
    refine hk _ _ (samp_store hX hF hI hin hf3 hret1_17 (k := 7) (by omega) hpre hlen hT3 hFr
      (elist_dup hX hFr hE (by simp only [List.length_map, hlen]; omega) hret1_14)
      (Hp.keepL hF hH (fun b hb => List.mem_cons_of_mem _ hb) hret1_14 fun a ha => ?_) (by rw [e0]) (by rw [e1]) ?_)
    · rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨h1, by omega⟩
      · simp only [GenF.Layouts.Sponge.byteSize] at h2
        exact .inr (.inl ⟨h1, by simp only [GenF.Layouts.Transcript.byteSize]; omega⟩)
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h => absurd h (by omega)⟩
  · exfalso
    obtain ⟨-, -, hT3, -⟩ := dup_post hX hF hin hT hg hret1_14 hret1_16
    rcases hT3.1.ground_cases with ⟨-, h0⟩ | ⟨e, he, -⟩
    · rw [h0] at hc; exact absurd hc (by decide)
    · exact absurd ((sample_ground t'.sponge).symm.trans he) (by simp)

/-- **Part D**: from `SampAt 1` at label 77 to `SampAt 8` at label 190. -/
theorem partD {X : Ctx} {need : Nat} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop}
    {rest : List Frame} (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hX : X.Ok need)
    (hDup : DuplexC X.env p L.duplex.idx GenF.Needs.Verifier.Transcript.Sponge.Duplex)
    (hk : ∀ r M, SampAt X 8 r M → At X p i Q rest 380 r M) {R : Reg → Word} {M : MachineState}
    (hS : SampAt X 1 R M) : At X p i Q rest 154 R M :=
  samp1 hp hL hX hDup (fun _ _ h2 => samp2 hp hL hX hDup (fun _ _ h3 => samp3 hp hL hX hDup (fun _ _ h4 =>
    samp4 hp hL hX hDup (fun _ _ h5 => samp5 hp hL hX hDup (fun _ _ h6 => samp6 hp hL hX hDup (fun _ _ h7 =>
      samp7 hp hL hX hDup hk h7) h6) h5) h4) h3) h2) hS

/-! ## Helpers shared by the later parts -/

section

variable {X : Ctx}

/-- A store's word read past other stores. -/
theorem get_ne {M : MachineState} {a b v : Word} (h : a.toNat ≠ b.toNat) : (M.setMem b v).getMem a = M.getMem a :=
  MachineState.getMem_setMem_ne (Tactic.ne_of_toNat h)

/-- **A word of a block in use is in no step's write set** of any live set holding it. -/
theorem blk_notW {M : MachineState} {g : LHeap} {lv lv' : List Hole} (hA : AllocAt X.env.alloc M g lv) {b : Hole}
    (hb : b ∈ lv) (hb' : b ∈ lv') {sp a : Word} (h1 : b.addr ≤ a.toNat) (h2 : a.toNat < b.addr + b.size) :
    ¬ StepW X.env lv' sp a := fun h => by
  have hc := (hA.1.2.2.1.block b hb)
  rw [hA.1.1, hA.1.2.1] at hc
  simp only [Hole.stop] at hc
  have hl := X.env.layout
  have hs := X.env.stat_le_stack
  have ho := X.env.alloc_ok.2.2.1
  rcases h with h | h | h | ⟨-, -, hp⟩
  · omega
  · exact h
  · omega
  · exact hp ⟨b, hb', by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- Two blocks in use, different, are apart. -/
theorem blk_disj {M : MachineState} {g : LHeap} {lv : List Hole} (hA : AllocAt X.env.alloc M g lv) {b c : Hole}
    (hb : b ∈ lv) (hc : c ∈ lv) (hne : b ≠ c) : b.addr + b.size ≤ c.addr ∨ c.addr + c.size ≤ b.addr := by
  have hb' := hA.1.2.2.1.block b hb
  have hc' := hA.1.2.2.1.block c hc
  have hm : minSize = 16 := rfl
  by_contra h
  refine hne (hA.1.2.2.1.eq_of_mem (List.mem_append_right _ hb) (List.mem_append_right _ hc)
    (x := max b.addr c.addr) ?_ ?_) <;> simp only [Hole.Mem, Hole.stop] at * <;> omega

/-- **A block the call allocated is `Fresh`**, `fresh_of` with more blocks in use than the entry's. -/
theorem fresh_of' {r : Reg → Word} {M : MachineState} (hF : Fr X r M) {g g' : LHeap} {lv : List Hole}
    (hl : ∀ b ∈ X.live, b ∈ lv) {τ s al q : Nat} {m : MachineState} (hN : Auto.AllocNew X.env g lv τ s al q g' m)
    {n : Nat} (hn : alignSize s = alignSize n) (hns : n ≤ alignSize s) : Fresh X ⟨q, alignSize s⟩ n := by
  obtain ⟨⟨-, -, -, ⟨-, -, hot, hoq, -, -, hos, -⟩, -⟩, -⟩ := hF
  have hc := hN.mem.1.2.2.1
  have hlo := hN.lo
  have hhi := hN.hi
  have hs := X.env.alloc_ok.2.2.1
  have hq : (BitVec.ofNat 64 q).toNat = q := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := X.env.layout; have := X.env.staticLo.isLt; omega)]
  have ap : ∀ {x : Word} {k : Nat}, 0 < k → OffFree X.env X.live x k → Apart (BitVec.ofNat 64 q) (alignSize s) x k :=
      fun {x k} hk ho => by
    unfold Apart
    rw [hq]
    rcases ho with h0 | ⟨h3, -⟩ | ⟨b, hb, hb1, hb2⟩
    · omega
    · omega
    · have hd := (List.pairwise_cons.1 (List.pairwise_append.1 hc.disj).2.1).1 b (hl b hb)
      unfold Disj Hole.stop at hd
      simp only at hd
      omega
  exact ⟨fun h => hN.fresh (hl _ h), hn, hN.al8, hlo, show q + n ≤ _ by omega, ap (by decide) hos, ap (by decide) hot,
    ap (by decide) hoq⟩

end

end Rv64mc.ProofF.RingSwitch2
