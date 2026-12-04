/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.MidJoin

  **`table_sumcheck` from the weights to the rows** (label 1063, `campaign/faithful/maps/table_sumcheck.md`): the
  facts `ok_mid` gives at the weights' end (its continuation `hX`) carried to the memory `M5` at label 1063 and
  handed to `rows_join`.

  ## Main results

  * `k51`, `frm_nStep`, `k51f`, `mid_join`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.RowJoin
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.OkMid

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript (Apart)
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (allocFacts)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- **A word kept from `M3` to `M5`**: outside the weights' allocation's writes (`StepW` with `lv3`), the frame
below the saves and the weights' buffer. -/
theorem k51 (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) {lv3 : List Hole} {wp : Word} {T : Nat}
    {M3 M1 M5 : MachineState}
    (hk1 : ∀ y, ¬ StepW env lv3 (top + 18446744073709551040#64) y → y.toNat ≠ top.toNat - 168 →
      y.toNat ≠ top.toNat - 160 → y.toNat ≠ top.toNat - 152 → y.toNat ≠ top.toNat - 528 →
      y.toNat ≠ top.toNat - 576 → y.toNat ≠ top.toNat - 520 → M1.getMem y = M3.getMem y)
    (hFr : FrW env top wp T M1 M5) {y : Word} (hy : ¬ StepW env lv3 (top + 18446744073709551040#64) y)
    (hys : ¬ (env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat - 104)) (hyw : OffW wp T y) :
    M5.getMem y = M3.getMem y :=
  (hFr.1 y hys hyw).trans (hk1 y hy (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))

/-- **A word of the frame above `sp`** is outside a step's writes. -/
theorem frm_nStep {lv : List Hole} {M : MachineState} (hW : WindowsH env top M)
    (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) {y : Word} (h1 : top.toNat - 576 ≤ y.toNat) :
    ¬ StepW env lv (top + 18446744073709551040#64) y := by
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hW
  have hlay := env.layout
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  rintro (⟨-, h⟩ | h | ⟨-, h⟩ | ⟨-, h, -⟩)
  · omega
  · exact h
  · omega
  · omega

/-- **A frame word kept from `M3` to `M5`**, at `sp + o` for an offset the weights' code keeps. -/
theorem k51f (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) {lv3 : List Hole} {M3 M1 M5 : MachineState}
    (hW : WindowsH env top M1)
    (hk1 : ∀ y, ¬ StepW env lv3 (top + 18446744073709551040#64) y → y.toNat ≠ top.toNat - 168 →
      y.toNat ≠ top.toNat - 160 → y.toNat ≠ top.toNat - 152 → y.toNat ≠ top.toNat - 528 →
      y.toNat ≠ top.toNat - 576 → y.toNat ≠ top.toNat - 520 → M1.getMem y = M3.getMem y)
    (hko : ∀ o : Word, (o.toNat < 0x78 ∨ (0x88 ≤ o.toNat ∧ o.toNat < 0xa0)) →
      M5.getMem (top + 18446744073709551040#64 + o) = M1.getMem (top + 18446744073709551040#64 + o))
    {c : Word} {k : Nat} (hc : c.toNat + k = 2 ^ 64) (hk : k ≤ 0x240) (hk2 : k ≠ 528) (hk3 : k ≠ 576)
    (hk4 : k ≠ 520) (hk5 : 576 - k < 0x78 ∨ (0x88 ≤ 576 - k ∧ 576 - k < 0xa0)) :
    M5.getMem (top + c) = M3.getMem (top + c) := by
  have t := toNat_neg (t := top) hc (by omega)
  have e : top + c = top + 18446744073709551040#64 + BitVec.ofNat 64 (576 - k) := by
    apply BitVec.eq_of_toNat_eq
    rw [t, BitVec.toNat_add, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    omega
  rw [e, hko _ (by rw [BitVec.toNat_ofNat]; omega), ← e]
  exact hk1 _ (frm_nStep hW hroom (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

set_option maxHeartbeats 1000000 in -- `rows_join`'s facts at `M5`, each carried from `M3`, `M1` or sumcheck's return
/-- **From `ok_mid`'s continuation `hX` to `rows_join`**: the weights' block `wb` in use at `M5`, the frame's
words and the point carried from `M3` and `M1`, the transcript from `sumcheck`'s return `M'`. -/
theorem mid_join (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA5 : L.d_ALLOCATOR_5.addr = 0xa0002008#64) (hDA6 : L.d_ALLOCATOR_6.addr = 0xa0002008#64)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hH : HaltH env p L.halt.idx) {nM nN : Nat}
    (hMC : MemcpyGH env p L.memcpy.idx nM) (hNS : NextScalarsC env p L.nextScalars.idx nN)
    (hroomM : env.stackLimit.toNat + 0x240 + nM ≤ top.toNat) (hroomN : env.stackLimit.toNat + 0x240 + nN ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) {live : List Hole} {regs : Reg → Word} {m : MachineState}
    (hx2 : regs .x2 = top)
    (hOs : ∀ y, TrOut regs m y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat) ∧
      ¬ (env.alloc.heap ≤ y.toNat ∧ y.toNat < env.alloc.heap + env.alloc.statSize) ∧
      (¬ (env.alloc.bottom ≤ y.toNat ∧ y.toNat < env.alloc.top) ∨ ∃ b ∈ live, b.Mem y.toNat))
    (hOf : ∀ y, TrOut regs m y → ¬ (env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat))
    {tables : List Model.TableRust} {heights : List Nat} {t : Model.TState} {bs : List Hole} {sl : Word}
    (hpre : TranscSlotPre env live bs top (trAddr regs m) sl GenF.Layouts.ResultTableEvaluations.byteSize t m)
    (hT : tables.length < 2 ^ 58)
    (hU : UsizeSliceH env top (regs .x13) (regs .x14) heights m)
    (hKh : KeptH env live [] top (regs .x13) (usizeBytes * heights.length))
    (hAh : heights = [] ∨ Apart (regs .x13) (usizeBytes * heights.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize)
    (hKt : tables = [] ∨ (regs .x11).toNat % 8 = 0 ∧
      KeptH env live [] top (regs .x11) (GenF.Layouts.Table.byteSize * tables.length))
    (hRt : tables = [] ∨ ReadAtH live top (regs .x11) (GenF.Layouts.Table.byteSize * tables.length))
    (hop : ∀ k (h : k < tables.length), tables[k].opcode < 6 ∧
      m.getMem (regs .x11 + BitVec.ofNat 64 (GenF.Layouts.Table.byteSize * k + GenF.Layouts.Table.opcode)) =
        BitVec.ofNat 64 tables[k].opcode)
    (hAt : tables = [] ∨ Apart (regs .x11) (GenF.Layouts.Table.byteSize * tables.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize)
    (hTr : (regs .x11).toNat + GenF.Layouts.Table.byteSize * tables.length < 2 ^ 64)
    (h32 : top.toNat + 32 ≤ 0xc0000000) (hAs : Apart top 32 (trAddr regs m) GenF.Layouts.Transcript.byteSize)
    (hTW : ∀ k, k < 6 → (L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo + BitVec.ofNat 64 (8 * k),
      BitVec.ofNat 64 (Model.tableWidthsRust.getD k 0)) ∈ env.data ∧
      inWindow (L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo + BitVec.ofNat 64 (8 * k)) 8 = true ∧
      (L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0)
    (hn : maxHeight heights ≤ 0x0555555555555555) {ch : List E} (hch : ch.length = maxHeight heights)
    {t₁ : Model.TState} {M' : MachineState} (hTs : TranscriptAtH env M' (trAddr regs m) t₁ bs)
    (hqs : proofAddr M' (trAddr regs m) = proofAddr m (trAddr regs m)) {τ2 : Nat}
    {pp wp : Word} {r'' : Reg → Word} {M3 M1 M5 : MachineState} {lv3 : List Hole} (hT0 : 0 < tables.length)
    (e2 : r'' .x2 = top + 18446744073709551040#64) (e22 : r'' .x22 = BitVec.ofNat 64 heights.length)
    (hkT : ∀ y, ¬ StepW env live (top + 18446744073709551040#64) y → (y.toNat < top.toNat - 576 ∨ top.toNat ≤ y.toNat) →
      M3.getMem y = M'.getMem y)
    (hfr3 : ∀ y : Word, top.toNat - 536 ≤ y.toNat → y.toNat < top.toNat - 416 → y.toNat ≠ top.toNat - 504 →
      M3.getMem y = (mem1 m top ret regs).getMem y)
    (hM3 : Mx env (TrOut regs m) live lv3 τ2 top ret regs m M3)
    (hl3 : ∀ b ∈ live, b ∈ lv3) (hpp : 0 < maxHeight heights →
      (⟨pp.toNat, alignSize (16 * maxHeight heights)⟩ : Hole) ∈ lv3 ∧
      (⟨pp.toNat, alignSize (16 * maxHeight heights)⟩ : Hole) ∉ live)
    (hpw : ∀ j (h : j < ch.reverse.length), M3.getMem (pp + BitVec.ofNat 64 (16 * j)) = (Model.limbs ch.reverse[j]).1 ∧
      M3.getMem (pp + BitVec.ofNat 64 (16 * j) + 8#64) = (Model.limbs ch.reverse[j]).2)
    (m40 : M3.getMem (top + 18446744073709551104#64) = BitVec.ofNat 64 tables.length)
    (mn : M3.getMem (top + 18446744073709551112#64) = BitVec.ofNat 64 ch.reverse.length)
    (mP : M3.getMem (top + 18446744073709551072#64) = pp)
    (m98 : M3.getMem (top + 18446744073709551192#64) = regs .x13)
    (hwb : env.alloc.bottom ≤ wp.toNat) (hwt : wp.toNat + alignSize (16 * tables.length) ≤ env.alloc.top)
    (hM1 : Mx env (TrOut regs m) live (⟨wp.toNat, alignSize (16 * tables.length)⟩ :: lv3)
      (τ2 + alignSize (16 * tables.length)) top ret regs m M1)
    (hk1 : ∀ y, ¬ StepW env lv3 (top + 18446744073709551040#64) y → y.toNat ≠ top.toNat - 168 →
      y.toNat ≠ top.toNat - 160 → y.toNat ≠ top.toNat - 152 → y.toNat ≠ top.toNat - 528 →
      y.toNat ≠ top.toNat - 576 → y.toNat ≠ top.toNat - 520 → M1.getMem y = M3.getMem y)
    (m30 : M1.getMem (top + 18446744073709551088#64) = BitVec.ofNat 64 (16 * tables.length))
    (hFr : FrW env top wp tables.length M1 M5)
    (hko : ∀ o : Word, (o.toNat < 0x78 ∨ (0x88 ≤ o.toNat ∧ o.toNat < 0xa0)) →
      M5.getMem (top + 18446744073709551040#64 + o) = M1.getMem (top + 18446744073709551040#64 + o))
    (hstopR : ∀ fr st r' m', r' .x10 = 2 ∧ 0 < tables.length ∧
      ¬ Room env.alloc (τ2 + alignSize (16 * tables.length))
      (alignSize (48 * tables.length)) → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstopA : ∀ k (hk : k < (tables.zip heights).length) fr st r' m', r' .x10 = 2 ∧
      0 < (tables.zip heights)[k].2 ∧ ¬ Room env.alloc (τ2 + alignSize (16 * tables.length) +
        alignSize (48 * tables.length) +
        (((tables.zip heights).take k).map rcost).sum) (alignSize (16 * (tables.zip heights)[k].2)) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hstopN : ∀ k (hk : k < (tables.zip heights).length) rows t', rowsK ch.reverse (tables.zip heights) t₁ k =
      some (rows, t') → ∀ fr st r' m', r' .x10 = 2 →
      (¬ Room env.alloc (τ2 + alignSize (16 * tables.length) + alignSize (48 * tables.length) +
        (((tables.zip heights).take k).map rcost).sum + allocP (GenF.Layouts.E.byteSize * (tables.zip heights)[k].2))
        (collectP (tables.zip heights)[k].1.width) ∨ nextScalarsFail (tables.zip heights)[k].1.width t') →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hz : ∀ (rp : Word) r' M', 0 < tables.length → min tables.length heights.length = 0 →
      r' .x2 = top + 18446744073709551040#64 → r' .x26 = rp → r' .x11 = 0#64 →
      HJ env (TrOut regs m) live (⟨wp.toNat, alignSize (16 * tables.length)⟩ :: lv3)
        (τ2 + alignSize (16 * tables.length)) top ret regs m M5 tables.length heights.length rp M' →
      TranscriptAtH env M5 (trAddr regs m) t₁ bs → proofAddr M5 (trAddr regs m) = proofAddr m (trAddr regs m) →
      At p i Q ret top rest 2334 r' M')
    (herr : ∀ (rp : Word) (M0 : MachineState), 0 < min tables.length heights.length →
      HJ env (TrOut regs m) live (⟨wp.toNat, alignSize (16 * tables.length)⟩ :: lv3)
        (τ2 + alignSize (16 * tables.length)) top ret regs m M5 tables.length heights.length rp M0 →
      ∀ k (hk : k < (tables.zip heights).length) r' M' lv' lv t' rows ebs pw pb,
      RE env (TrOut regs m) live top ret regs m (rf0 regs m tables heights rp pp
        (L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo) (L.d_ALLOCATOR_6.hi + L.d_ALLOCATOR_6.lo) ch.reverse t₁ bs
        (⟨rp.toNat, alignSize (48 * tables.length)⟩ :: ⟨wp.toNat, alignSize (16 * tables.length)⟩ :: lv3)
        (τ2 + alignSize (16 * tables.length) + alignSize (48 * tables.length)) M0) k
        (tables.zip heights)[k] r' M' lv' lv t' rows ebs pw pb → At p i Q ret top rest 2756 r' M')
    (hdone : ∀ (rp : Word) (M0 : MachineState), 0 < min tables.length heights.length →
      HJ env (TrOut regs m) live (⟨wp.toNat, alignSize (16 * tables.length)⟩ :: lv3)
        (τ2 + alignSize (16 * tables.length)) top ret regs m M5 tables.length heights.length rp M0 →
      ∀ r' M' lv' t' rows' ebs', r' .x11 = BitVec.ofNat 64 (tables.zip heights).length →
      RW env (TrOut regs m) live top ret regs m (rf0 regs m tables heights rp pp
        (L.d_c48_a47cc263.hi + L.d_c48_a47cc263.lo) (L.d_ALLOCATOR_6.hi + L.d_ALLOCATOR_6.lo) ch.reverse t₁ bs
        (⟨rp.toNat, alignSize (48 * tables.length)⟩ :: ⟨wp.toNat, alignSize (16 * tables.length)⟩ :: lv3)
        (τ2 + alignSize (16 * tables.length) + alignSize (48 * tables.length)) M0)
        (tables.zip heights).length r' M' lv' t' rows' ebs' →
      proofAddr M5 (trAddr regs m) = proofAddr m (trAddr regs m) → At p i Q ret top rest 2334 r' M') :
    At p i Q ret top rest 2126 r'' M5 := by
  have hW1 := hM1.2.2.2.2.1
  have hsl := hW1.stackLimit_ge
  have hlay := env.layout
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hW1
  have hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat := by omega
  have hlim : env.stackLimit.toNat + 104 ≤ top.toNat := by omega
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  set wb : Hole := ⟨wp.toNat, alignSize (16 * tables.length)⟩ with hwbd
  have hle16 := le_alignSize (16 * tables.length)
  have hnd := hM1.nodup
  have hwn : wb ∉ lv3 := (List.nodup_cons.1 hnd).1
  have hwl : wb ∉ live := fun h => hwn (hl3 _ h)
  obtain ⟨⟨g1, hA1, -⟩, -⟩ := id hM1
  have hl5 : ∀ b ∈ live, b ∈ wb :: lv3 := fun b hb => List.mem_cons_of_mem _ (hl3 b hb)
  have hblk : ∀ b ∈ live, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0 :=
    fun b hb => hM1.blk (hl5 b hb)
  -- the weights' block, apart from the other blocks in use
  have dW : ∀ b ∈ lv3, ∀ y : Word, b.Mem y.toNat → OffW wp tables.length y := fun b hb y hy => by
    have hd := Layout.live_disj hA1 (List.mem_cons_self ..) (List.mem_cons_of_mem _ hb)
      (fun e => hwn (e ▸ hb))
    simp only [Disj, Hole.stop, Hole.Mem, hwbd] at hd hy
    unfold OffW; omega
  have hM5 : Mx env (TrOut regs m) live (wb :: lv3) (τ2 + alignSize (16 * tables.length)) top ret regs m M5 := by
    refine hM1.write hx2 hlim hl5 hOs (W := fun a => (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 104) ∨
      ¬ OffW wp tables.length a) (fun y hy => ?_) (fun a ha => hFr.1 a (fun h => ha (.inl h))
        (by_contra fun h => ha (.inr h))) hFr.2.1 hFr.2.2
    rcases hy with h | h
    · exact .inl h
    · refine .inr (.inr ⟨wb, List.mem_cons_self .., hwl, ?_⟩)
      simp only [OffW] at h
      simp only [Hole.Mem, Hole.stop, hwbd]; omega
  -- words kept from `M3` to `M5`
  have kH : ∀ y : Word, ¬ StepW env lv3 (top + 18446744073709551040#64) y →
      ¬ (env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat - 104) → OffW wp tables.length y →
      M5.getMem y = M3.getMem y := fun y => k51 hroom hk1 hFr
  have kS : ∀ {c : Word} {k : Nat}, c.toNat + k = 2 ^ 64 → k ≤ 0x240 → k ≠ 528 → k ≠ 576 → k ≠ 520 →
      (576 - k < 0x78 ∨ (0x88 ≤ 576 - k ∧ 576 - k < 0xa0)) → M5.getMem (top + c) = M3.getMem (top + c) :=
    fun hc hk hk2 hk3 hk4 hk5 => k51f hroom hW1 hk1 hko hc hk hk2 hk3 hk4 hk5
  have m40' := (kS (c := 18446744073709551104#64) (k := 512) rfl (by omega) (by omega) (by omega) (by omega)
    (by omega)).trans m40
  have mn' := (kS (c := 18446744073709551112#64) (k := 504) rfl (by omega) (by omega) (by omega) (by omega)
    (by omega)).trans mn
  have mP' := (kS (c := 18446744073709551072#64) (k := 544) rfl (by omega) (by omega) (by omega) (by omega)
    (by omega)).trans mP
  have m98' := (kS (c := 18446744073709551192#64) (k := 424) rfl (by omega) (by omega) (by omega) (by omega)
    (by omega)).trans m98
  have t440 : (top + 18446744073709551176#64).toNat = top.toNat - 440 := toNat_neg rfl (by omega)
  have m88' : M5.getMem (top + 18446744073709551176#64) = regs .x11 :=
    (kS (c := 18446744073709551176#64) (k := 440) rfl (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans ((hfr3 _ (by omega) (by omega) (by omega)).trans (mem1_read m top ret regs).2.2.2.2.2.2.2.1)
  have t528 : (top + 18446744073709551088#64).toNat = top.toNat - 528 := toNat_neg rfl (by omega)
  have m30' : M5.getMem (top + 18446744073709551088#64) = BitVec.ofNat 64 (16 * tables.length) := by
    have e : top + 18446744073709551088#64 = top + 18446744073709551040#64 + BitVec.ofNat 64 0x30 := by
      rw [BitVec.add_assoc]; rfl
    rw [e, hko _ (by rw [BitVec.toNat_ofNat]; omega), ← e]; exact m30
  -- the point
  have hlen : ch.reverse.length = maxHeight heights := by rw [List.length_reverse, hch]
  have hpp' : 0 < ch.reverse.length → (⟨pp.toNat, alignSize (16 * ch.reverse.length)⟩ : Hole) ∈ lv3 ∧
      (⟨pp.toNat, alignSize (16 * ch.reverse.length)⟩ : Hole) ∉ live := by
    rw [hlen]; exact hpp
  have hpt : ∀ j, j < ch.reverse.length →
      EAtH M5 (pp + BitVec.ofNat 64 (16 * j)) (Model.limbs (ch.reverse.getD j 0)) := by
    intro j hj
    obtain ⟨hpb, -⟩ := hpp' (by omega)
    have hpbh := hM3.blk hpb
    simp only at hpbh
    have hle := le_alignSize (16 * ch.reverse.length)
    obtain ⟨p0, p1⟩ := hpw j hj
    rw [List.getD_eq_getElem _ _ hj]
    simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1]
    have e0 : (pp + BitVec.ofNat 64 (16 * j)).toNat = pp.toNat + 16 * j := toNat_add_ofNat (by omega)
    have e1 : (pp + BitVec.ofNat 64 (16 * j) + 8#64).toNat = pp.toNat + 16 * j + 8 := by
      rw [BitVec.toNat_add, e0]; simp only [BitVec.toNat_ofNat]; omega
    have hk : ∀ y : Word, pp.toNat ≤ y.toNat → y.toNat < pp.toNat + alignSize (16 * ch.reverse.length) →
        M5.getMem y = M3.getMem y := fun y h1 h2 => by
      have hm : (⟨pp.toNat, alignSize (16 * ch.reverse.length)⟩ : Hole).Mem y.toNat := by
        simp only [Hole.Mem, Hole.stop]; omega
      refine kH y (fun h => ?_) (by omega) (dW _ hpb y hm)
      rcases h with ⟨h3, -⟩ | h | ⟨h3, h4⟩ | ⟨-, -, hp⟩
      · omega
      · exact h
      · omega
      · exact hp ⟨_, hpb, List.not_mem_nil, hm⟩
    refine ⟨?_, ?_⟩
    · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hk _ (by omega) (by omega)]; exact p0
    · rw [show BitVec.ofNat 64 8 = 8#64 from rfl, hk _ (by omega) (by omega)]; exact p1
  -- the transcript
  have kT : ∀ y : Word, ¬ MayWriteH env.stackLimit env.alloc live [] top (fun _ => False) y →
      M5.getMem y = M'.getMem y := by
    intro y hy
    have hsy : ¬ (env.stackLimit.toNat ≤ y.toNat ∧ y.toNat < top.toNat) := fun h => hy (.inl h)
    refine (kH y (fun h => hy ?_) (fun h => hsy ⟨h.1, by omega⟩) ?_).trans (hkT y (fun h => hy ?_) ?_)
    · rcases stepW_lv h hl3 with ⟨h1, h2⟩ | h | h | h
      · exact .inl ⟨h1, by omega⟩
      · exact h.elim
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
    · by_cases hh : env.alloc.bottom ≤ y.toNat ∧ y.toNat < env.alloc.top
      · have : ∃ b ∈ live, b.Mem y.toNat := by
          by_contra hn
          exact hy (.inr (.inr (.inr ⟨hh.1, hh.2, fun ⟨b, hb, _, hm⟩ => hn ⟨b, hb, hm⟩⟩)))
        obtain ⟨b, hb, hm⟩ := this
        exact dW b (hl3 b hb) y hm
      · unfold OffW; omega
    · rcases h with ⟨h1, h2⟩ | h | h | h
      · exact .inl ⟨h1, by omega⟩
      · exact h.elim
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
    · by_contra hc; exact hsy ⟨by omega, by omega⟩
  have hTn := hTs.nowrap
  have hq5 : proofAddr M5 (trAddr regs m) = proofAddr m (trAddr regs m) := by
    unfold proofAddr at hqs ⊢
    have e : (trAddr regs m + BitVec.ofNat 64 GenF.Layouts.Transcript.proof).toNat = (trAddr regs m).toNat + 328 :=
      toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.Transcript.proof] at hTn ⊢; omega)
    have h1 : (trAddr regs m).toNat ≤ (trAddr regs m + BitVec.ofNat 64 GenF.Layouts.Transcript.proof).toNat := by
      rw [e]; omega
    have h2 : (trAddr regs m + BitVec.ofNat 64 GenF.Layouts.Transcript.proof).toNat <
        (trAddr regs m).toNat + GenF.Layouts.Transcript.byteSize := by
      rw [e]; simp only [GenF.Layouts.Transcript.byteSize]; omega
    rw [kT _ (prot_tr hae hpre hW1 hblk _ (.inl ⟨h1, h2⟩)), hqs]
  have hT5 : TranscriptAtH env M5 (trAddr regs m) t₁ bs := by
    refine hTs.keep (W := fun y => MayWriteH env.stackLimit env.alloc live [] top (fun _ => False) y)
      (fun y hy => kT y hy) (fun x h1 h2 => prot_tr hae hpre hW1 hblk x (.inl ⟨h1, h2⟩)) (fun x h1 h2 => ?_)
      fun b hb x h1 h2 => prot_tr hae hpre hW1 hblk x (.inr (.inr ⟨b, hb, h1, h2⟩))
    rw [hqs] at h1 h2
    exact prot_tr hae hpre hW1 hblk x (.inr (.inl ⟨h1, h2⟩))
  have hzn : ∀ h ∈ heights, h ≤ ch.reverse.length := fun h hh => hlen ▸ le_maxHeight hh
  exact rows_join hp hL hae hDA5 hDA6 hF hH hMC hNS hroomM hroomN h16 hx2 hOs hOf hpre hT hU hKh hAh hKt hRt hop
    hAt hTr h32 hAs hTW hM5 hl3 m40' m30' mn' mP' m98' m88' (by omega) hzn hpp' hpt hT5 hq5 e2 e22 hstopR hstopA
    hstopN (fun h _ _ _ _ => absurd h (by omega))
    (fun rp r' M' a b c d e f => hz rp r' M' a b c d e f hT5 hq5) herr
    fun rp M0 a b r' M' lv' t' rows' ebs' c d => hdone rp M0 a b r' M' lv' t' rows' ebs' c d hq5

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.mid_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mid_join

end Rv64mc.ProofF.Bus.TableSumcheck
