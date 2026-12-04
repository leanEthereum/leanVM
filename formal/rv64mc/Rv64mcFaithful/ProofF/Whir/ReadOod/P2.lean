/-
  Rv64mcFaithful.ProofF.Whir.ReadOod.P2

  **`read_ood`'s part R2** (`R2Goal`, labels 85 to 146, 149 to 153, then the epilogue 21 to 31): the value's inlined
  `next_scalar` from `R2At`. Three executor runs: labels 85 to 97 (`r2_run1`: to `S98`, to `S123`, or `absorb`'s
  assertion at `panic_fmt`), labels 98 to 122 (`r2_run2`: the scalar absorbed into the empty queue, the `Ok` stored,
  the full-queue branches at 101 and 149 closed by `n_pending = 0`), labels 123 to 139 (`r2_run3`: the `Err` stored,
  the samples' buffer freed through `deallocate` unless empty); each return through `epi`.

  ## Main results

  * `r2_run1`, `r2_run2`, `r2_run3`, `r2_proof`
-/

import Rv64mcFaithful.ProofF.Whir.ReadOod.P2Post

namespace Rv64mc.ProofF.Whir.ReadOod

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared.TranscriptStep (elem slot_addr)
open Rv64mc.GenF.Verifier.ReadOod (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

set_option rv_sym.heap true in
/-- **Labels 85 to 97**: the stream exhausted to `S123`; else the scalar read and the cursor stored, a ground
challenge waiting to `absorb`'s panic, else to `S98`. -/
theorem r2_run1 {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    (hH : Hyp env p i L n need X Q ret top) {zs : List E} {t' : Model.TState}
    (k98 : ∀ v r M, S98 X zs t' v r M → AtV p i Q ret top rest 196 r M)
    (k123 : ∀ r M, S123 X zs t' r M → AtV p i Q ret top rest 246 r M) {r : Reg → Word} {M : MachineState}
    (h : R2At X zs t' r M) : AtV p i Q ret top rest 170 r M := by
  obtain ⟨hXe, F, hE, hS⟩ := hH
  subst hXe
  have N := nums_of F hE
  clear hE
  have hp := F.hp
  have hL := F.hL
  have hPF := F.hPF
  have hW := F.win
  have hroom := F.room
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hspn := N.sp
  have hx2 := N.x2
  have hAw := N.aw
  have hA8 := N.a8
  obtain ⟨hFr, ⟨h8, -, h18⟩, -, -, -, -, ⟨hT, hpa⟩, -⟩ := id h
  have h2 : r .x2 = X.sp := hFr.1
  have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcM : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env top M := hW.after hcM
  have hq : M.getMem (X.regs .x11 + 328#64) = proofAddr X.m (X.regs .x11) := hpa
  have hq8 : (M.getMem (X.regs .x11 + 328#64)).toNat % 8 = 0 := hq ▸ N.q8
  have hqw : (0x10000000 ≤ (M.getMem (X.regs .x11 + 328#64)).toNat ∧
      (M.getMem (X.regs .x11 + 328#64)).toNat + 48 ≤ 0x78000000) ∨
      (0xa0000000 ≤ (M.getMem (X.regs .x11 + 328#64)).toNat ∧
        (M.getMem (X.regs .x11 + 328#64)).toNat + 48 ≤ 0xc0000000) := hq ▸ N.qw
  have hAn := hT.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hAn
  have hak : ∀ k, k ≤ 360 → (X.regs .x11 + BitVec.ofNat 64 k).toNat = (X.regs .x11).toNat + k := fun k hk =>
    toNat_add_ofNat (by omega)
  have stash := StashR.mk (And.intro h (And.intro k98 (And.intro k123 (And.intro hS (And.intro N hT)))))
  clear h k98 k123 hS N hFr hpa hq
  have hR := And.intro h2 (And.intro h18 h8)
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [196, 246] with [hL] using [hPF]
  all_goals obtain ⟨h, k98, k123, hS, N, -⟩ := stash.out
  · exact k123 _ _ (s123_of N h hc (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..)
      (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x24 ..)
      (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..))
  all_goals
    obtain ⟨v, hv, hE, hp8, hpb, hpt, -, -⟩ := elem hT (by assumption)
    have hlt := (List.getElem?_eq_some_iff.1 hv).1
    have hE8 : (M.getMem (M.getMem (X.regs .x11 + 328#64) + 8#64) + M.getMem (X.regs .x11 + 336#64) <<< 4 +
        8#64).toNat = (M.getMem (M.getMem (X.regs .x11 + 328#64) + 8#64)).toNat + 16 * t'.streamOffset + 8 := by
      rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat (by omega), hE]
  · rw [inWindow_iff, hE]; omega
  · rw [hE]; omega
  · rw [inWindow_iff, hE8]; omega
  · rw [hE8]; omega
  · intro fr st r' m' h10 ha
    exact hS fr st r' m' ⟨h10, .inr (fail_of h hc_1 hc)⟩ ha
  · obtain ⟨v, hv⟩ := s98_of N h hc_1 hc (Tactic.rf_get_x2 ..) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x9 ..)
      (Tactic.rf_get_x18 ..) (Tactic.rf_get_x19 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x24 ..)
      (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x22 ..)
    exact k98 v _ _ hv

set_option rv_sym.heap true in
/-- **Labels 98 to 122, 21 to 31**: the count read (`0`, so neither `duplex` at 103 nor the bounds check at 153),
`absorb`'s push, the `Ok` stored, the epilogue. -/
theorem r2_run2 {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    (hH : Hyp env p i L n need X Q ret top) (hk : Rets X p Q ret top rest) {zs : List E} {t' : Model.TState}
    {v : E} {r : Reg → Word} {M : MachineState} (h : S98 X zs t' v r M) : AtV p i Q ret top rest 196 r M := by
  obtain ⟨hXe, F, hE, -⟩ := hH
  subst hXe
  have N := nums_of F hE
  have hp := F.hp
  have hL := F.hL
  have hW := F.win
  have hroom := F.room
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hspn := N.sp
  have hx2 := N.x2
  have hAw := N.aw
  have hA8 := N.a8
  have hSw := N.sw
  have hS8 := N.s8
  obtain ⟨hFr, ⟨h8, -, h18⟩, -, -, -, -, -, hnp, -, -, -, ⟨hT, -⟩, -⟩ := id h
  have h2 : r .x2 = X.sp := hFr.1
  have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcM : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env top M := hW.after hcM
  have hcnt : M.getMem (X.regs .x11 + 320#64) = 0#64 := by
    rw [hT.count.1]; simp [hnp]
  have hAn := hT.nowrap
  simp only [GenF.Layouts.Transcript.byteSize] at hAn
  have hak : ∀ k, k ≤ 360 → (X.regs .x11 + BitVec.ofNat 64 k).toNat = (X.regs .x11).toNat + k := fun k hk =>
    toNat_add_ofNat (by omega)
  have hsk : ∀ k, k ≤ 40 → (X.regs .x10 + BitVec.ofNat 64 k).toNat = (X.regs .x10).toNat + k := fun k hk =>
    toNat_add_ofNat (by omega)
  have stash := StashR.mk (And.intro h (And.intro hk (And.intro hE (And.intro F N))))
  clear h hk hE F N hFr hT hnp
  have hR := And.intro h2 (And.intro h18 h8)
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [42, 202, 298] with [hL] using []
  all_goals obtain ⟨h, hk, hE, F, N⟩ := stash.out
  · rw [hcnt] at hc; exact absurd hc (by decide)
  · rw [hcnt, slot_addr, inWindow_iff, hak _ (by decide)]; omega
  · rw [hcnt, slot_addr, hak _ (by decide)]; omega
  · rw [hcnt, slot_addr]
    exact WindowsH.noCodeAt_of_code hW hcM (by rw [inWindow_iff, hak _ (by decide)]; omega) (by decide)
  · rw [hcnt, slot_addr, inWindow_iff, hak _ (by decide)]; omega
  · rw [hcnt, slot_addr, hak _ (by decide)]; omega
  · rw [hcnt, slot_addr _ 0 224, slot_addr _ 0 232]
    exact WindowsH.noCodeAt_of_code hW (by simp only [MachineState.code_setMem, hcM])
      (by rw [inWindow_iff, hak _ (by decide)]; omega) (by decide)
  · rw [hcnt, slot_addr, inWindow_iff, hak _ (by decide)]; omega
  · rw [hcnt, slot_addr, hak _ (by decide)]; omega
  · rw [hcnt, slot_addr _ 0 224, slot_addr _ 0 232, slot_addr _ 0 240]
    exact WindowsH.noCodeAt_of_code hW (by simp only [MachineState.code_setMem, hcM])
      (by rw [inWindow_iff, hak _ (by decide)]; omega) (by decide)
  · obtain ⟨hFr', hHP⟩ := ok_post N h (Tactic.rf_get_x2 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..)
      (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)
    exact epi F hE hk hFr' hHP
  · rw [hcnt] at hc; exact absurd hc (by decide)

set_option rv_sym.heap true in
/-- **Labels 123 to 139, 21 to 31**: the `Err` stored; the samples' buffer freed (`deallocate`, `used` lowered)
unless empty; the epilogue. -/
theorem r2_run3 {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    (hH : Hyp env p i L n need X Q ret top) (hk : Rets X p Q ret top rest) {zs : List E} {t' : Model.TState}
    {r : Reg → Word} {M : MachineState} (h : S123 X zs t' r M) : AtV p i Q ret top rest 246 r M := by
  obtain ⟨hXe, F, hE, -⟩ := hH
  subst hXe
  have N := nums_of F hE
  have hp := F.hp
  have hL := F.hL
  have hae := F.hae
  have hW := F.win
  have hroom := F.room
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  obtain ⟨i1, -⟩ := imgFacts hae
  have hA8 : L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo = 0xa0002008#64 := hL.d_ALLOCATOR_1.trans F.hDA1
  have eA : (L.d_ALLOCATOR_1.hi + L.d_ALLOCATOR_1.lo).toNat = X.env.alloc.heap := by rw [hA8, i1]; rfl
  have hspn := N.sp
  have hx2 := N.x2
  have hSw := N.sw
  have hS8 := N.s8
  obtain ⟨hFr, ⟨h8, h9, -⟩, -, -, bP, ⟨h20, hB⟩, ⟨g, lv, hA, hperm, hfr, hhi⟩, -, -⟩ := id h
  have h2 : r .x2 = X.sp := hFr.1
  have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcM : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hWM : WindowsH X.env top M := hW.after hcM
  have hsk : ∀ k, k ≤ 40 → (X.regs .x10 + BitVec.ofNat 64 k).toNat = (X.regs .x10).toNat + k := fun k hk =>
    toNat_add_ofNat (by omega)
  obtain ⟨hle, hw, hbuf, -⟩ := hB
  rcases hbuf with ⟨hc0, rfl⟩ | ⟨hc0, b, rfl, hba, hbs⟩
  · have hv0 : X.vars = 0 := by simp only [GenF.Layouts.E.byteSize] at hc0; omega
    have stash := StashR.mk (And.intro h (And.intro hk (And.intro hE (And.intro F N))))
    clear h hk hE F N hFr hperm hfr hhi
    have hR := And.intro h2 (And.intro h8 h20)
    unfold AtV
    rv_introT hR
    rv_symTH hp stop [42] with [hL] using []
    · obtain ⟨h, hk, hE, F, N⟩ := stash.out
      obtain ⟨hFr', hHP⟩ := err_post0 N h hv0 (Tactic.rf_get_x2 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..)
        (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)
      exact epi F hE hk hFr' hHP
    · exact (hc (by rw [x12_eq, hv0])).elim
  · have hb : b ∈ lv := hperm.symm.subset (List.mem_append_left _ (List.mem_singleton_self b))
    obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := F.hD.site hae (b := b) (lv := lv) hb rfl hd' eA
    have hl : ∀ c ∈ X.live, c ∈ lv := fun c hc => hperm.symm.subset (List.mem_append_right _ hc)
    have hwa : X.env.alloc.top ≤ 0x78000000 ∧ 0xa0000000 ≤ X.env.alloc.heap := ⟨by omega, by omega⟩
    have K0 : Auto.KeepA X.env g (X.regs .x10) := off_keep hA.1 hl hwa N.oS (Nat.le_refl _) (by omega)
    have K8 : Auto.KeepA X.env g (X.regs .x10 + 8#64) :=
      off_keep hA.1 hl hwa N.oS (by rw [hsk 8 (by decide)]; omega) (by rw [hsk 8 (by decide)]; omega)
    have hal := F.al
    have hvx : X.vars = (X.regs .x12).toNat := rfl
    have stash := StashR.mk (And.intro h (And.intro hk (And.intro hE (And.intro F N))))
    clear h hk hE F N hFr hfr hhi
    have hR := And.intro h2 (And.intro h8 h20)
    unfold AtV
    rv_introT hR
    rv_symTH hp stop [42] with [hL] using [hgD]
    all_goals obtain ⟨h, hk, hE, F, N⟩ := stash.out
    · rw [hvx, hc] at hc0; exact absurd hc0 (by decide)
    · exact ⟨Auto.allocAt_setMem (Auto.allocAt_setMem hA K0) K8⟩
    · show alignSize (X.regs .x12 <<< 4).toNat = b.size
      simp only [GenF.Layouts.E.byteSize] at hw hbs
      have h60 : (X.regs .x12).toNat < 2 ^ 60 := by omega
      rw [show (X.regs .x12 <<< 4).toNat = 16 * (X.regs .x12).toNat by bv_omega, hbs, hvx]
    · obtain ⟨hFr, -, -, hn, -, -, -, hRest, hPR⟩ := h
      obtain ⟨hFr', hHP⟩ := err_postF N hFr hn hRest hPR hperm eA hret1_14 hret1_15 hret1_18 hret1_19
        (Tactic.rf_get_x2 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..)
        (Tactic.rf_get_x27 ..)
      exact epi F hE hk hFr' hHP

/-- **`read_ood`'s part R2**: labels 85 to 146 and 149 to 153, then the epilogue. -/
theorem r2_proof : R2Goal env p i L n need := fun _ _ _ _ _ _ hH hk _ _ _ h =>
  r2_run1 hH (fun _ _ _ h => r2_run2 hH hk h) (fun _ _ h => r2_run3 hH hk h) h

end Rv64mc.ProofF.Whir.ReadOod

/--
info: 'Rv64mc.ProofF.Whir.ReadOod.r2_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.ReadOod.r2_proof
