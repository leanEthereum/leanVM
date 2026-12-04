/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.ZeroTail

  **`table_sumcheck` with no table, from label 1063 to the return** (`campaign/faithful/maps/table_sumcheck.md`):
  `rw_head`'s zero exit, the empty rows (`zero_join`), the zip's length `0` (`zip_head`), then `Ok` unchecked
  (`ok_tail`) or the terminal `0` compared with the claim (`cmp_tail`). With no table there is no height, so `n = 0`:
  neither the point, the weights nor the rows' buffer was allocated, every free is skipped (`TailB` holds vacuously),
  and the return meets `TableSumcheckPost` (`to_post`, `te_post`) with the blocks in use the caller's.

  ## Main results

  * `zero_mid`: `ok_term`'s zero-table continuation
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.TmkAll
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.RowsNone

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Auto (allocFacts)
open Rv64mc.Spec.Transcript (Apart)
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

theorem ers_zero (b : Hole) (lv : List Hole) : ers 0#64 b lv = lv := by simp [ers]

set_option maxHeartbeats 400000 in -- the zero path's frame words, transcript and both exits in one proof
/-- **No table, from label 1063** (`ok_term`'s `hZ`): with `M5` the memory at label 1063 (the frame's words read at
`M3` or the entry's spills), the transcript after `sumcheck` at its return `M'`, to the return with
`TableSumcheckPost`: `Ok` with no row when unchecked or the claim is `0`, else `Err(TableSumcheckTerminal)`. -/
theorem zero_mid (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA5 : L.d_ALLOCATOR_5.addr = 0xa0002008#64) (hDA10 : L.d_ALLOCATOR_10.addr = 0xa0002008#64)
    (hDA11 : L.d_ALLOCATOR_11.addr = 0xa0002008#64) (hDA12 : L.d_ALLOCATOR_12.addr = 0xa0002008#64)
    (hDA13 : L.d_ALLOCATOR_13.addr = 0xa0002008#64) (hDA14 : L.d_ALLOCATOR_14.addr = 0xa0002008#64)
    (hDA8a : L.d_c48_17b0761f_at8_1.addr = 0xa0002010#64) (hDA8b : L.d_c48_17b0761f_at8_2.addr = 0xa0002010#64)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hH : HaltH env p L.halt.idx) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hroom : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) {regs : Reg → Word} {m : MachineState} (hx2 : regs .x2 = top) {live : List Hole}
    {tables : List Model.TableRust} {heights : List Nat} {busForms : List (List Form)} {cps fps eqp : List E}
    {target : E} {t : Model.TState} {bs : List Hole}
    (hpre : TranscSlotPre env live bs top (trAddr regs m) (regs .x10) GenF.Layouts.ResultTableEvaluations.byteSize t
      m)
    (hAs : Apart top 32 (trAddr regs m) GenF.Layouts.Transcript.byteSize) (h32 : top.toNat + 32 ≤ 0xc0000000)
    (hT : regs .x12 = BitVec.ofNat 64 tables.length) (hx16 : regs .x16 = BitVec.ofNat 64 busForms.length)
    (hF64 : busForms.length < 2 ^ 64) (hle : heights.length ≤ tables.length) {τ0 D : Nat}
    (hkp : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live [] τ0 D
      (TableSumcheckPost env tables heights busForms cps fps eqp target t bs live [] τ0 regs m r' m') m')
      (HeapW env live [] TableSumcheckOut) ret top regs m r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hlnd : live.Nodup) {ch : List E} {c : E} {t₁ : Model.TState}
    (hrun : (Model.TM.sumcheck target 4 (List.replicate (maxHeight heights) none)).run t = some ((ch, c), t₁))
    {M' : MachineState} (hTs : TranscriptAtH env M' (trAddr regs m) t₁ bs)
    (hqs : proofAddr M' (trAddr regs m) = proofAddr m (trAddr regs m)) {τ2 : Nat} :
    tables.length = 0 → ∀ r'' (M3 M5 : MachineState) (lv3 : List Hole),
      r'' .x2 = top + 18446744073709551040#64 → r'' .x8 = BitVec.ofNat 64 (8 * heights.length) →
      r'' .x22 = BitVec.ofNat 64 heights.length →
      Mx env (TrOut regs m) live lv3 τ2 top ret regs m M3 →
      (∀ y, ¬ StepW env live (top + 18446744073709551040#64) y → (y.toNat < top.toNat - 576 ∨ top.toNat ≤ y.toNat) →
        M3.getMem y = M'.getMem y) →
      (∀ y : Word, top.toNat - 536 ≤ y.toNat → y.toNat < top.toNat - 416 → y.toNat ≠ top.toNat - 504 →
        M3.getMem y = (mem1 m top ret regs).getMem y) →
      (∀ b ∈ live, b ∈ lv3) →
      lv3.Perm live → M3.getMem (top + 18446744073709551064#64) = BitVec.ofNat 64 (maxHeight heights) →
      M3.getMem (top + 18446744073709551056#64) = (Model.limbs c).1 →
      M3.getMem (top + 18446744073709551048#64) = (Model.limbs c).2 →
      M3.getMem (top + 18446744073709551112#64) = BitVec.ofNat 64 ch.reverse.length →
      M3.getMem (top + 18446744073709551192#64) = regs .x13 → M3.getMem (top + 18446744073709551184#64) = regs .x31 →
      M5.getMem (top + 18446744073709551096#64) = 8#64 →
      M5.getMem (top + 18446744073709551088#64) = BitVec.ofNat 64 (16 * tables.length) →
      M5.getMem (top + 18446744073709551040#64) = regs .x16 →
      Mx env (TrOut regs m) live lv3 τ2 top ret regs m M5 →
      (∀ y, y.toNat ≠ top.toNat - 528 → y.toNat ≠ top.toNat - 576 → y.toNat ≠ top.toNat - 520 →
        M5.getMem y = M3.getMem y) →
      At p i Q ret top rest 2126 r'' M5 := by
  intro hT0 r'' M3 M5 lv3 e2 _ e22 _ hkT3 hfr3 hl3 hP3 m552 m560 m568 _ _ _ _ w528 w576 hM5 hk5
  have htb : tables = [] := List.eq_nil_of_length_eq_zero hT0
  have hhe : heights = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst htb hhe
  rw [maxHeight_nil] at m552
  have hroom' : env.stackLimit.toNat + 0x240 ≤ top.toNat := by omega
  have hW5 := hM5.2.2.2.2.1
  have hlay := env.layout
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hW5
  have hlim : env.stackLimit.toNat + 104 ≤ top.toNat := by omega
  have hblk : ∀ b ∈ live, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0 :=
    fun b hb => hM5.blk (hl3 b hb)
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have t128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have t120 : (top + 18446744073709551496#64).toNat = top.toNat - 120 := toNat_neg rfl (by omega)
  have t112 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := toNat_neg rfl (by omega)
  have t200 : (top + 18446744073709551416#64).toNat = top.toNat - 200 := toNat_neg rfl (by omega)
  -- the frame's words at `M5`
  have k53 : ∀ {c : Word} {k : Nat}, c.toNat + k = 2 ^ 64 → 416 < k → k ≤ 536 → k ≠ 504 → k ≠ 528 → k ≠ 520 →
      M5.getMem (top + c) = (mem1 m top ret regs).getMem (top + c) := fun hc h1 h2 h3 h4 h5 => by
    have e := toNat_neg (t := top) hc (by omega)
    rw [hk5 _ (by omega) (by omega) (by omega)]
    exact hfr3 _ (by omega) (by omega) (by omega)
  have k55 : ∀ {c : Word} {k : Nat}, c.toNat + k = 2 ^ 64 → k ≤ 576 → k ≠ 528 → k ≠ 576 → k ≠ 520 →
      M5.getMem (top + c) = M3.getMem (top + c) := fun hc h1 h2 h3 h4 => by
    have e := toNat_neg (t := top) hc (by omega)
    exact hk5 _ (by omega) (by omega) (by omega)
  have mr := mem1_read m top ret regs
  have w512 : M5.getMem (top + 18446744073709551104#64) = 0#64 := by
    rw [k53 (c := 18446744073709551104#64) (k := 512) rfl (by omega) (by omega) (by omega) (by omega) (by omega),
      mr.2.2.2.2.2.2.1, hT]; rfl
  have w536 : M5.getMem (top + 18446744073709551080#64) = regs .x10 := by
    rw [k53 (c := 18446744073709551080#64) (k := 536) rfl (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact mr.2.2.2.2.2.2.2.2.1
  have w552 : M5.getMem (top + 18446744073709551064#64) = 0#64 :=
    (k55 (c := 18446744073709551064#64) (k := 552) rfl (by omega) (by omega) (by omega) (by omega)).trans m552
  have w560 := (k55 (c := 18446744073709551056#64) (k := 560) rfl (by omega) (by omega) (by omega) (by omega)).trans
    m560
  have w568 := (k55 (c := 18446744073709551048#64) (k := 568) rfl (by omega) (by omega) (by omega) (by omega)).trans
    m568
  -- the empty rows' memory
  have hz : ∀ {c : Word} {k : Nat}, c.toNat + k = 2 ^ 64 → k ≤ 576 → k ≠ 128 → k ≠ 120 → k ≠ 112 → k ≠ 200 →
      (zM0 top M5).getMem (top + c) = M5.getMem (top + c) := fun hc h1 h2 h3 h4 h5 => by
    have e := toNat_neg (t := top) hc (by omega)
    unfold zM0
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  have z128 : (zM0 top M5).getMem (top + 18446744073709551488#64) = 0#64 := by
    unfold zM0
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  have z120 : (zM0 top M5).getMem (top + 18446744073709551496#64) = 8#64 := by
    unfold zM0
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  have z112 : (zM0 top M5).getMem (top + 18446744073709551504#64) = 0#64 := by
    unfold zM0
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
  have z200 : (zM0 top M5).getMem (top + 18446744073709551416#64) = 0#64 := by
    unfold zM0; rw [MachineState.getMem_setMem_eq]
  have z512 := (hz (c := 18446744073709551104#64) (k := 512) rfl (by omega) (by omega) (by omega) (by omega)
    (by omega)).trans w512
  have z552 := (hz (c := 18446744073709551064#64) (k := 552) rfl (by omega) (by omega) (by omega) (by omega)
    (by omega)).trans w552
  have z536 := (hz (c := 18446744073709551080#64) (k := 536) rfl (by omega) (by omega) (by omega) (by omega)
    (by omega)).trans w536
  -- the transcript, kept from `sumcheck`'s return
  have kT : ∀ y : Word, ¬ MayWriteH env.stackLimit env.alloc live [] top (fun _ => False) y →
      (zM0 top M5).getMem y = M'.getMem y := by
    intro y hy
    have hsy : ¬ (env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat) := fun h => hy (.inl h)
    unfold zM0
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), hk5 y (by omega) (by omega) (by omega)]
    refine hkT3 y (fun h => hy ?_) ?_
    · rcases h with ⟨h1, h2⟩ | h | h | h
      · exact .inl ⟨h1, by omega⟩
      · exact h.elim
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
    · by_contra hc; exact hsy ⟨by omega, by omega⟩
  have hTn := hTs.nowrap
  have hq5 : proofAddr (zM0 top M5) (trAddr regs m) = proofAddr m (trAddr regs m) := by
    unfold proofAddr at hqs ⊢
    have e : (trAddr regs m + BitVec.ofNat 64 GenF.Layouts.Transcript.proof).toNat = (trAddr regs m).toNat + 328 :=
      toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.Transcript.proof] at hTn ⊢; omega)
    have h1 : (trAddr regs m).toNat ≤ (trAddr regs m + BitVec.ofNat 64 GenF.Layouts.Transcript.proof).toNat := by
      rw [e]; omega
    have h2 : (trAddr regs m + BitVec.ofNat 64 GenF.Layouts.Transcript.proof).toNat <
        (trAddr regs m).toNat + GenF.Layouts.Transcript.byteSize := by
      rw [e]; simp only [GenF.Layouts.Transcript.byteSize]; omega
    rw [kT _ (prot_tr hae hpre hW5 hblk _ (.inl ⟨h1, h2⟩)), hqs]
  have hT5 : TranscriptAtH env (zM0 top M5) (trAddr regs m) t₁ bs := by
    refine hTs.keep (W := fun y => MayWriteH env.stackLimit env.alloc live [] top (fun _ => False) y)
      (fun y hy => kT y hy) (fun x h1 h2 => prot_tr hae hpre hW5 hblk x (.inl ⟨h1, h2⟩)) (fun x h1 h2 => ?_)
      fun b hb x h1 h2 => prot_tr hae hpre hW5 hblk x (.inr (.inr ⟨b, hb, h1, h2⟩))
    rw [hqs] at h1 h2
    exact prot_tr hae hpre hW5 hblk x (.inr (.inl ⟨h1, h2⟩))
  -- the output slot and `Out`
  have hOut := out_safe hpre rfl rfl
  have hOs : ∀ y, TableSumcheckOut regs m y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat) ∧
      ¬ (env.alloc.heap ≤ y.toNat ∧ y.toNat < env.alloc.heap + env.alloc.statSize) ∧
      (¬ (env.alloc.bottom ≤ y.toNat ∧ y.toNat < env.alloc.top) ∨ ∃ b ∈ live, b.Mem y.toNat) := by
    intro y hy
    rcases hOut y hy with h | ⟨b, hb, hm⟩
    · exact ⟨by omega, by omega, .inl (by omega)⟩
    · have := hblk b hb
      have hm' := hm
      simp only [Hole.Mem, Hole.stop] at hm'
      exact ⟨by omega, by omega, .inr ⟨b, hb, hm⟩⟩
  have hS := tslot_mk hW5 hroom' hpre
  have hpl : ∀ b, b ∈ lv3 ↔ b ∈ live := fun b => hP3.mem_iff
  -- the `Ok` return with no row
  have okc : Mx env (TrOut regs m) live lv3 τ2 top ret regs m (zM0 top M5) →
      t₁.checked = false ∨ (0 : E) = c → ∀ (r4 : Reg → Word) (M4 : MachineState),
      r4 .x2 = top + 18446744073709551040#64 → Mx env (TableSumcheckOut regs m) live lv3 τ2 top ret regs m M4 →
      M4.getMem (regs .x10) = (zM0 top M5).getMem (top + 18446744073709551488#64) →
      M4.getMem (regs .x10 + 8#64) = (zM0 top M5).getMem (top + 18446744073709551496#64) →
      M4.getMem (regs .x10 + 16#64) = (zM0 top M5).getMem (top + 18446744073709551504#64) →
      (∀ y : Word, top.toNat ≤ y.toNat ∨ (∃ b ∈ lv3, b.Mem y.toNat) → y ≠ regs .x10 → y ≠ regs .x10 + 8#64 →
        y ≠ regs .x10 + 16#64 → M4.getMem y = (zM0 top M5).getMem y) →
      At p i Q ret top rest 3042 r4 M4 := by
    intro hMz hcase r4 M4 f2 hM4 s0 s8 s16 hK4
    have hTx := tr_move hae hpre hW5 hblk hS.sw hT5 hq5 (fun y hy => hMz.2.1 y (by rw [hx2]; exact hy))
      (fun y hy => hM4.2.1 y (by rw [hx2]; exact hy))
      fun y hy n0 n8 n16 => hK4 y (hy.imp id fun ⟨b, hb, hm⟩ => ⟨b, hl3 b hb, hm⟩) n0 n8 n16
    have e0 : M4.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = 0#64 := by
      show M4.getMem (regs .x10 + 0#64) = _
      rw [BitVec.add_zero, s0, z128]
    have hR : RowsAtH M4 (regs .x10) [] [] := by
      refine ⟨0, 8#64, [], [], e0, ?_, ?_, le_refl _, by norm_num, by decide, .inl ⟨rfl, rfl⟩, rfl,
        fun k h => absurd h (Nat.not_lt_zero _), rfl⟩
      · show M4.getMem (regs .x10 + 8#64) = _
        rw [s8, z120]
      · show M4.getMem (regs .x10 + 16#64) = _
        rw [s16, z112]; rfl
    refine to_post (bufs := []) hp hL hroom' h16 hx2 hkp hrun rfl (fun _ h => absurd h List.not_mem_nil) (Nat.zero_le _)
      (hcase.imp id fun h => ⟨by simp [termsFail], by simpa using h⟩) f2 hM4
      ⟨fun b hb _ => (hpl b).2 hb, fun b hb hbl => absurd ((hpl b).1 hb) hbl⟩ hP3
      (fun _ h => absurd h List.not_mem_nil) hR e0 (fun k h => absurd h (Nat.not_lt_zero _))
      (fun k h => absurd h (Nat.not_lt_zero _)) hTx.1 hTx.2
  have wck : inWindow (trAddr regs m + 352#64) 1 = true := by
    obtain ⟨-, ⟨-, hdT, -, -⟩, -⟩ := id hpre
    simp only [DstOk, GenF.Layouts.Transcript.byteSize] at hdT hTn
    have t352 : (trAddr regs m + 352#64).toNat = (trAddr regs m).toNat + 352 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    rcases hdT with h | h | h
    · omega
    · exact hW5.stackObj (by rw [t352]; omega) (by rw [t352]; omega)
    · exact hW5.heap (by rw [t352]; omega) (by rw [t352]; omega)
  have t24 : (top + 24#64).toNat = top.toNat + 24 := by bv_omega
  refine rw_head hp hL hae hDA5 hF hH hroom' h16 hM5 hx2 hl3 (T := 0) (h := 0) (by norm_num) (by norm_num) w512
    (by rw [w528]; rfl) e2 e22 (fun _ _ _ _ ⟨_, h, _⟩ => absurd h (Nat.lt_irrefl 0))
    (fun _ r1 f2 _ f13 => zero_join hp hL hroom' h16 hM5 hx2 f2 f13 fun r2 g2 g11 hMz => ?_)
    fun _ _ _ h => absurd h (Nat.lt_irrefl 0)
  have m258 : (zM0 top M5).getMem (top + 24#64) = trAddr regs m := by
    rw [hMz.up hx2 hlim (by omega) fun h => ?_, trAddr, arg, hx2]
    simp only [TrOut, Apart, GenF.Layouts.Transcript.byteSize] at h hAs; omega
  have hMo := hMz.mono (Out' := TableSumcheckOut regs m) fun _ h => .inr h
  refine zip_head hp hMz.2.2.2.2.1 hroom' h16 (m := 0) (F := busForms.length) (T := 0) (by norm_num) hF64
    (by norm_num) g2 g11 m258 (hW5.stackObj (by omega) (by omega)) hT5.checked wck
    ((hz (c := 18446744073709551088#64) (k := 528) rfl (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans (by rw [w528]; rfl))
    ((hz (c := 18446744073709551040#64) (k := 576) rfl (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans (w576.trans hx16))
    z120 (fun r3 hcf f2 _ _ => ?_) (fun r3 hct _ f2 _ f16 f15 => ?_) fun _ _ h => absurd h (by omega)
  · refine ok_tail hp hL hae hDA10 hDA14 hDA8a hDe hroom h16 hMo hx2 hl3 hOs z536 hS f2
      (fun h => absurd z512 h) (fun h => absurd z552 h) fun r4 M4 f4 hM4 s0 s8 s16 hK4 => ?_
    rw [z552, z512, ers_zero, ers_zero] at hM4 hK4
    exact okc hMz (.inl hcf) r4 M4 f4 hM4 s0 s8 s16 hK4
  · refine cmp_tail hp hL hae hDA10 hDA11 hDA12 hDA13 hDA14 hDA8a hDA8b hDe hroom h16 hMo hx2 hl3 hOs z536 hS
      (n := 0) (by norm_num) z200 z120 (by decide) (by decide) (by decide) (fun k h => absurd h (Nat.not_lt_zero _))
      (by simp [dAll]) (by simp [dAll]) (fun k h => absurd h (Nat.not_lt_zero _))
      (fun k h => absurd h (Nat.not_lt_zero _)) (t := (0#64, 0#64)) (c := Model.limbs c) f2 f16 f15
      ((hz (c := 18446744073709551056#64) (k := 560) rfl (by omega) (by omega) (by omega) (by omega)
        (by omega)).trans w560)
      ((hz (c := 18446744073709551048#64) (k := 568) rfl (by omega) (by omega) (by omega) (by omega)
        (by omega)).trans w568)
      ⟨fun h => absurd z128 h, fun h => absurd z512 h, fun h => absurd z552 h⟩
      (fun he r4 M4 f4 hM4 s0 s8 s16 hK4 => ?_) fun he r4 M4 f4 hM4 s0 s8 => ?_
    · rw [z552, z512, ers_zero, ers_zero] at hM4 hK4
      refine okc hMz (.inr ?_) r4 M4 f4 hM4 s0 s8 s16 hK4
      rw [← Model.ofLimbsW_limbs c, ← he, ← limbs_zero, Model.ofLimbsW_limbs]
    · have eL : tailLv top (zM0 top M5) 8#64 (r3 .x21) ((dAll (zM0 top M5) (8#64 + 32#64) 0).foldl List.erase lv3) =
          lv3 := by
        unfold tailLv; rw [z552, z512, z128, ers_zero, ers_zero, ers_zero]; rfl
      rw [eL] at hM4
      refine te_post hp hL hroom' h16 hx2 hkp hrun rfl hct (fun _ h => absurd h List.not_mem_nil) (Nat.zero_le _)
        (by simp [termsFail]) ?_ f4 hM4 hlnd hpl s0 s8
      simp only [List.zip_nil_left, List.foldl_nil]
      rw [limbs_zero]; exact he

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.zero_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zero_mid

end Rv64mc.ProofF.Bus.TableSumcheck
