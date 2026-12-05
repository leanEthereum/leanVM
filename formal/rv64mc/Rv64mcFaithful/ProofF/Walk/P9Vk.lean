/-
  Rv64mcFaithful.ProofF.Walk.P9Vk

  **`verify_keccak`'s call from part P9** (label 862): the peak it is charged at the layout's `log_steps`
  (`vkPR_le9`), its stop as `walk`'s (`vkStop9`: no `Room` by the budget's entry `8`, its `Fail` excluded at depth
  `12`), and the state at label 863 (`S863`) from its post and frame (`s863_of9`).

  ## Main results

  * `vkPR_le9`, `out9_len`, `outSlice9`, `vkStop9`, `s863_of9`
-/

import Rv64mcFaithful.ProofF.Walk.P9Row

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.GenF.Verifier.Walk (Link)
open Rv64mc.ProofF.Keccak.VerifyKeccak
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK evec_move)
open Rv64mc.ProofF.Layout (addN InBlocks)

variable {V : Ent} {L : Link} {need : Nat}

/-- **`verify_keccak`'s peak** at `log_steps = n` (`a2`) is at most `vkP n`. -/
theorem vkPR_le9 {regs : Reg → Word} {M : MachineState} {n : Nat} (h12 : regs .x12 = BitVec.ofNat 64 n)
    (hn : n < 2 ^ 64) : vkPR regs M ≤ vkP n := by
  unfold vkPR
  split
  · rw [h12, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  · exact Nat.zero_le _

/-- **The output lanes' count**: `25`, past the values' length check. -/
theorem out9_len {vs : List E} (h : Model.keccakOutRust + Model.stateLanesRust ≤ vs.length) :
    (Cut.out9 vs).length = 25 := by
  have h40 : Model.keccakOutRust = 40 := rfl
  have h25 : Model.stateLanesRust = 25 := rfl
  simp only [Cut.out9, List.length_take, List.length_drop]
  omega

/-- **The output lanes as a slice** at `values + 0x280`, inside the values' block in use. -/
theorem outSlice9 {env : EnvH} {M : MachineState} {p : Word} {vs : List E} {lv : List Hole}
    (el : EListAtH M p (vs.map Model.limbs)) (hl : Model.keccakOutRust + Model.stateLanesRust ≤ vs.length)
    (hk : vs ≠ [] → ∃ b ∈ lv, InHeapB env b ∧ b.addr = p.toNat ∧ p.toNat + 16 * vs.length ≤ b.addr + b.size) :
    (Cut.out9 vs).length = 25 ∧ EListAtH M (p + 640#64) ((Cut.out9 vs).map Model.limbs) ∧
      ∃ b ∈ lv, InHeapB env b ∧ b.addr ≤ (p + 640#64).toNat ∧ (p + 640#64).toNat + 16 * 25 ≤ b.addr + b.size ∧
        (p + 640#64).toNat % 8 = 0 := by
  have h40 : Model.keccakOutRust = 40 := rfl
  have h25 : Model.stateLanesRust = 25 := rfl
  have hne : vs ≠ [] := by rintro rfl; rw [h40, h25] at hl; simp at hl
  obtain ⟨b, hb, hi, ha, hs⟩ := hk hne
  have hlt := el.1
  simp only [GenF.Layouts.E.byteSize, List.length_map] at hlt
  have e640 : (p + 640#64).toNat = p.toNat + 640 := toNat_add_ofNat (by omega)
  have hs' := Cut.elist_slice9 el (k := 40) (n := 25) (by simp; omega)
  have hi' := hi
  unfold InHeapB at hi'
  refine ⟨out9_len hl, ?_, b, hb, hi, by omega, by omega, by omega⟩
  simpa [Cut.out9, h40, h25, List.map_drop, List.map_take] using hs'

/-- **`verify_keccak`'s stop is `walk`'s**: no `Room` for its peak above `τ` leaves none for `walkP` above the
entry's, and its `Fail` is excluded at depth `12`. -/
theorem vkStop9 (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {lv : List Hole} {r : Reg → Word} {M : MachineState}
    (hC : V.on Cut.C8x lv r M v k) {τ : Nat}
    (hbud : τ + walkOwnP V.bc V.pi V.pf ≤
      V.τ + Cut.spentTo V.bc V.pi V.pf 8 + Cut.ocPub v.bus v.evs v.m0p.variableCount 2 2)
    {regs : Reg → Word} (h12 : regs .x12 = BitVec.ofNat 64 v.l.keccak.logSteps) (h13 : regs .x13 = 12#64)
    (hn : v.l.keccak.logSteps < 2 ^ 64) {inst out : List E} :
    ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room V.env.alloc τ (vkPR regs M) ∨ vkFail (shapeOf regs) inst out v.t6) →
      rvIsa.accept V.p stmtCtx ⟨fr :: st, r', m'⟩ → V.Q ⟨fr :: st, r', m'⟩ := by
  intro fr st r' m' hs hacc
  rcases hs.2 with hR' | hF
  · refine hO.hstop fr st r' m' ⟨hs.1, .inl fun hR => hR' ?_⟩ hacc
    -- Budget note: `verify_keccak`'s `HeapStop` (no `Room` for `vkPR` above `τ`, at most `vkP` at the layout's
    -- `log_steps`) goes to `¬ Room` for `walkP` above the entry's `τ`, by `Cut.budget_call` at `j = 8`
    -- (`RunC.walkCosts_get8`).
    have h8 := hC.model.c.walkCosts_get8
    have hb := Cut.budget_call hbud hC.heap.charged (Cut.walkCosts_lt_length h8)
    rw [Cut.walkCosts_getElem h8] at hb
    have := vkPR_le9 (M := M) h12 hn
    unfold Room at hR ⊢
    omega
  · -- Budget note: `verify_keccak`'s `Fail` does not hold at depth `12` (`not_vkFail`).
    exact absurd hF (not_vkFail (by show (regs .x13).toNat = 12; rw [h13]; rfl))

/-- **Label 863 from `verify_keccak`'s post**: the call's frame within `HeapW` over its slot at `sp + 0x418` and
the transcript at `sp + 0xf8`, the registers `s4`, `s5`, `s7` to `s11` loaded at 846 to 852, at `C8x` past the
row's checks. -/
theorem s863_of9 (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {lv : List Hole} {r : Reg → Word} {M : MachineState}
    (hC : V.on Cut.C8x lv r M v k) {pv : List E × List E} (hpv : v.evs[Model.opKeccakRust]? = some pv)
    (hl : Model.keccakOutRust + Model.stateLanesRust ≤ pv.2.length) (hn : v.l.keccak.logSteps < 2 ^ 64)
    {τ : Nat} (hτ : HeapPre V.env.alloc lv [] τ M)
    (hbud : τ + walkOwnP V.bc V.pi V.pf ≤
      V.τ + Cut.spentTo V.bc V.pi V.pf 8 + Cut.ocPub v.bus v.evs v.m0p.variableCount 2 2)
    {regs r' r1 : Reg → Word} {M' : MachineState} {g' : LHeap} {lv' : List Hole}
    (e2 : regs .x2 = V.sp) (e10 : regs .x10 = V.sp + 1048#64) (e11 : regs .x11 = V.sp + 248#64)
    (e12 : regs .x12 = BitVec.ofNat 64 v.l.keccak.logSteps) (e13 : regs .x13 = 12#64)
    (hf : FrameW (HeapW V.env lv [] VkOut regs M) M M') (hst : V.env.Static M') (hcd : M'.code = M.code)
    (hA' : AllocAt V.env.alloc M' g' lv') (hPR : PostRel lv [] τ (vkPR regs M) lv')
    (hpost : VkPost V.env v.t6 V.pbs pv.1 (Cut.out9 pv.2) lv [] τ regs M r' M' lv')
    (h2 : r1 .x2 = V.sp) (h23 : r1 .x23 = M.getMem (V.sp + 584#64)) (h25 : r1 .x25 = M.getMem (V.sp + 232#64))
    (h20 : r1 .x20 = M.getMem (V.sp + 240#64)) (h26 : r1 .x26 = M.getMem (V.sp + 80#64))
    (h27 : r1 .x27 = M.getMem (V.sp + 72#64)) (h24 : r1 .x24 = M.getMem (V.sp + 136#64))
    (h21 : r1 .x21 = M.getMem (Cut.sl V.R0 88)) :
    S863 V v k pv lv' r1 M' := by
  have hfrn := hO.frn
  have hH := hC.heap
  have e248 := hO.sl_toNat (o := 248) (by decide)
  have e1048 := hO.sl_toNat (o := 1048) (by decide)
  have etA : Cut.tA V.R0 = V.sp + 248#64 := hO.sl_eq 248
  have hf' : FrameW (WS V lv (VkOut regs M)) M M' := fun a ha => hf a (by unfold HeapW; rw [e2]; exact ha)
  have hout : ∀ a, VkOut regs M a → O9 V.sp a := fun a ha => by
    unfold VkOut Rv64mc.ProofF.Keccak.Pending.TrOut at ha
    rw [e10, e11, e1048, e248] at ha
    simp only [GenF.Layouts.ResultKeccakOpenings.byteSize, GenF.Layouts.Transcript.byteSize] at ha
    unfold O9; omega
  have ks : ∀ o, o + 8 ≤ 0x620 → (o + 8 ≤ 0xf8 ∨ (0x260 ≤ o ∧ o + 8 ≤ 0x418) ∨ 0x470 ≤ o) →
      M'.getMem (Cut.sl V.R0 o) = M.getMem (Cut.sl V.R0 o) := fun o h1 h3 => by
    rw [hO.sl_eq]
    refine hf' _ (hO.mw_frame (by rw [hO.sl_toNat (by omega)]; omega) fun ho => ?_)
    unfold VkOut Rv64mc.ProofF.Keccak.Pending.TrOut at ho
    rw [e10, e11, e1048, e248, hO.sl_toNat (by omega)] at ho
    simp only [GenF.Layouts.ResultKeccakOpenings.byteSize, GenF.Layouts.Transcript.byteSize] at ho
    omega
  have hown : ∀ b ∈ k.toM, b ∈ k.toM ++ k.bC ++ k.bP := fun b hb =>
    List.mem_append_left _ (List.mem_append_left _ hb)
  have hlvp : ∀ b ∈ k.toM ++ V.live, b ∈ lv := fun b hb => by
    rcases List.mem_append.1 hb with hb | hb
    · exact heapAt_mem8 hH (hown b hb)
    · exact heapAt_sub hH b hb
  have bk : ∀ bs : List Hole, (∀ b ∈ bs, b ∈ k.toM ++ k.bC ++ k.bP) → BK M M' bs := fun bs hs y ⟨b, hb, hm⟩ =>
    hf' y (hO.mw_blk hH (fun a ha => (O9.out (hout a ha)).1) ⟨b, hs b hb, hm⟩)
  have wk : ∀ o n, o + n ≤ 0x418 → 0x260 ≤ o → n % 8 = 0 → WK M M' (Cut.sl V.R0 o) (Cut.sl V.R0 o) n :=
    fun o n h1 h3 h8 o' h4 h5 => by rw [addN]; exact ks _ (by omega) (by omega)
  have hfix := hO.fix9_keep ⟨hC.md, hC.root, hC.ood⟩ hH hown hf' hout hlvp h2 hst hcd
  have hsh := Cut.shape9 e12 e13 hC.model.depth9 hn
  have hsp : Cut.spentTo V.bc V.pi V.pf 8 + vkPR regs M ≤ Cut.spentTo V.bc V.pi V.pf 9 := by
    rw [Cut.spentTo_succ hC.model.c.walkCosts_get8]
    have := vkPR_le9 (M := M) e12 hn
    omega
  have h584 : M.getMem (V.sp + 584#64) = BitVec.ofNat 64 v.t6.streamOffset := by
    have := hC.transcript.at_.streamOffset
    rw [etA, BitVec.add_assoc] at this
    exact this
  obtain ⟨hpe, hp340, hpc0⟩ := hC.point
  refine ⟨hfix, hC.model, ⟨hpv, hl⟩, ⟨evec_move hpe (wk _ _ (by decide) (by decide) (by decide))
      (bk _ fun b hb => by simp [hb]), by rw [ks 0x340 (by decide) (by decide)]; exact hp340,
      by rw [ks 0xc0 (by decide) (by decide), ks 0x348 (by decide) (by decide)]; exact hpc0⟩,
    ⟨claims_keep8 hC.claims.1 (ks 0x328 (by decide) (by decide)) ?_ ?_ (bk _ fun b hb => by simp [hb]),
      by rw [ks 0x328 (by decide) (by decide)]; exact hC.claims.2⟩,
    ⟨h2, h23.trans h584, by rw [h25, ← hO.sl_eq]; exact hC.md.alloc.1,
      by rw [h20, ← hO.sl_eq]; exact hC.md.alloc.2, by rw [h26, ks 0x50 (by decide) (by decide), hO.sl_eq],
      by rw [h27, ks 0x48 (by decide) (by decide), hO.sl_eq], by rw [h24, ks 0x88 (by decide) (by decide), hO.sl_eq],
      by rw [h21, ks 0x58 (by decide) (by decide)]⟩, ?_⟩
  · rw [Cut.sl, BitVec.add_assoc]; exact ks 0x330 (by decide) (by decide)
  · rw [Cut.sl, BitVec.add_assoc]; exact ks 0x338 (by decide) (by decide)
  unfold VkPost at hpost
  rw [hsh, e10, e11] at hpost
  rcases hk : (Model.verifyKeccakRust v.l.keccak pv.1 (Cut.out9 pv.2)).run v.t6 with _ | ⟨o, t'⟩ <;>
    rw [hk] at hpost <;> dsimp only at hpost ⊢
  · obtain ⟨htag, hperm, -⟩ := hpost
    refine ⟨htag, ?_⟩
    simpa using heapAt_call9 hH hτ hbud hA' hPR (bufs := []) (by simpa using hperm) (by simp) hsp
  · obtain ⟨hne, ⟨bufs, hperm, hnew, hko, hal⟩, htr', hpa⟩ := hpost
    exact ⟨hne, bufs, hko, hal, ⟨etA ▸ htr', by rw [etA, hpa, ← etA]; exact hC.transcript.proof⟩,
      heapAt_call9 hH hτ hbud hA' hPR hperm hnew hsp⟩

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.vkPR_le9' depends on axioms: [propext] -/
#guard_msgs in #print axioms vkPR_le9

/-- info: 'Rv64mc.ProofF.Walk.out9_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms out9_len

/-- info: 'Rv64mc.ProofF.Walk.outSlice9' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms outSlice9

/-- info: 'Rv64mc.ProofF.Walk.vkStop9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vkStop9

/-- info: 'Rv64mc.ProofF.Walk.s863_of9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms s863_of9

end Rv64mc.ProofF.Walk
