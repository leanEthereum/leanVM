/-
  Rv64mcFaithful.ProofF.RingSwitch2.Parts

  **What the parts of `ring_switch`'s proof share** (the map is `Defs.lean`'s docstring, the cuts `Cuts.lean`). Each
  part is a theorem in the continuation form of the executor: from its source cut at its label, given that every
  target cut it reaches is total at its label (`At`), and the contract's two exits (`Ret`, the return with
  `RingSwitchC`'s post; `Stp`, its exact stop), its own label is total. The frame's return address is the entry's
  `ra` (`X.regs .x1`), which `HoldsTH.pre`'s `Entry` gives the composition.

  **What the parts' writes miss.** Every write of parts A to C is on the stack below the entry's top, in the
  allocator's static, in the heap outside the entry's blocks in use (`StepW X.env X.live X.top`), in the transcript or
  the result's slot, or in a block the call allocated. `Away` names the regions no write of the first kind meets: a
  region at or above the top or below the stack limit, and outside the heap and the static or inside a block in use
  (what `ReadOk`, `DstOk` and `OffFree` give the inputs).

  ## Main definitions

  * `At`, `Ret`, `Stp`, `Away`

  ## Main results

  * `Away.not_stepW`, `elistAtH_keep`, `Fr.pre`, `away_blk`, `away_read`, `away_dst`, `live_in`
  * `Tr.keep`, `Inp.keep`, `Hp.keep`
-/

import Rv64mcFaithful.ProofF.RingSwitch2.Cuts
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitDefs
import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs
import Rv64mcFaithful.ProofF.Shared.Lemmas.TranscriptStep
import Rv64mcFaithful.ProofF.Auto.Site
import Rv64mc.GenF.Link.Verifier.RingSwitch

namespace Rv64mc.ProofF.RingSwitch2

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared.Contracts

/-- **The state at instruction `pc` of `ring_switch`** (label `pc / 2`), the frame returning to the entry's `ra`. -/
abbrev At (X : Ctx) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (rest : List Frame) (pc : Nat)
    (r : Reg → Word) (M : MachineState) : Prop :=
  rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, X.regs .x1, X.top⟩ :: rest, r, M⟩

/-- **The contract's return**: `RingSwitchC`'s post at drift `ringSwitchD`, its write set, from the entry. -/
def Ret (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) (rest : List Frame) : Prop :=
  ∀ r' m', HoldsTH.post X.env (fun regs m r' m' => HeapPost X.env.alloc X.live X.bp X.τ ringSwitchD
      (RingSwitchPost X.env X.t X.bs X.point X.s X.bp X.live X.bp X.τ regs m r' m') m')
      (HeapW X.env X.live X.bp RingSwitchOut) (X.regs .x1) X.top X.regs X.m r' m' →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩

/-- **The contract's exact stop**: `a0 = 2`, without `Room` for `ringSwitchP |s|` or at `grind_check`'s panic. -/
def Stp (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) : Prop :=
  ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room X.env.alloc X.τ (ringSwitchP (X.regs .x13).toNat) ∨ grindFail 13 X.t) →
    rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩

/-- **`n` bytes at `x` away from the parts' low writes**: off the stack below the entry's top, and outside the heap
and the allocator's static or inside a block in use at the entry. -/
def Away (X : Ctx) (x n : Nat) : Prop :=
  (x + n ≤ X.env.stackLimit.toNat ∨ X.top.toNat ≤ x) ∧ x + n ≤ 0xc0000000 ∧
    ((x + n ≤ X.env.alloc.bottom ∨ X.env.alloc.top ≤ x) ∧
      (x + n ≤ X.env.alloc.heap ∨ X.env.alloc.heap + X.env.alloc.statSize ≤ x) ∨
      ∃ b ∈ X.live, b.addr ≤ x ∧ x + n ≤ b.addr + b.size)

/-- **No low write meets a region away from them**, given that the blocks in use lie in the heap. -/
theorem Away.not_stepW {X : Ctx} {x n : Nat} (h : Away X x n) (hin : ∀ b ∈ X.live, InHeapB X.env b) {a : Word}
    (h1 : x ≤ a.toNat) (h2 : a.toNat < x + n) : ¬ StepW X.env X.live X.top a := by
  have hs := X.env.stat_le_stack
  have hok := X.env.alloc_ok.2.2.1
  have hl := X.env.layout
  intro hw
  obtain ⟨hst, -, hb⟩ := h
  rcases hw with ⟨w1, w2⟩ | hf | ⟨w1, w2⟩ | ⟨w1, w2, w3⟩
  · omega
  · exact hf
  · rcases hb with ⟨-, hb⟩ | ⟨b, hbl, hb1, hb2⟩
    · omega
    · have := hin b hbl; unfold InHeapB at this; omega
  · rcases hb with ⟨hb, -⟩ | ⟨b, hbl, hb1, hb2⟩
    · omega
    · exact w3 ⟨b, hbl, List.not_mem_nil, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **A list of `E`s kept** where a frame misses its bytes. -/
theorem elistAtH_keep {W : Word → Prop} {M M' : MachineState} {p : Word} {xs : List (Word × Word)}
    (h : EListAtH M p xs) (hf : FrameW W M M')
    (hw : ∀ a : Word, p.toNat ≤ a.toNat → a.toNat < p.toNat + 16 * xs.length → ¬ W a) : EListAtH M' p xs := by
  have h1 := h.1
  simp only [GenF.Layouts.E.byteSize] at h1
  refine ⟨h.1, fun k hk => ?_⟩
  obtain ⟨e0, e1⟩ := h.2 k hk
  simp only [GenF.Layouts.E.byteSize] at e0 e1 ⊢
  refine ⟨(hf _ (hw _ ?_ ?_)).trans e0, (hf _ (hw _ ?_ ?_)).trans e1⟩ <;>
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, GenF.Layouts.E.c0, GenF.Layouts.E.c1] <;> omega

/-- The entry's precondition, from any cut's `Fr`. -/
theorem Fr.pre {X : Ctx} {r : Reg → Word} {M : MachineState} (h : Fr X r M) :
    RingSwitchPre X.env X.t X.bs X.point X.s X.bp X.live X.bp X.τ X.regs X.m := h.1

/-! ## The entry's regions, away from the low writes -/

section Away

variable {X : Ctx} {need : Nat}

/-- The windows' facts at the entry, as numbers. -/
theorem Ctx.Ok.facts (hX : X.Ok need) : WinFacts X.env X.top := hX.win.winFacts

/-- A block in use at the entry is away from the low writes. -/
theorem away_blk (hX : X.Ok need) {b : Hole} (hb : b ∈ X.live) (hin : InHeapB X.env b) :
    Away X b.addr b.size := by
  have hf := hX.facts
  unfold WinFacts at hf
  unfold InHeapB at hin
  exact ⟨.inl (by omega), by omega, .inr ⟨b, hb, le_refl _, le_refl _⟩⟩

/-- `n` bytes at an 8-aligned `x` readable at the entry (`ReadOk` at the top) and off the free heap. -/
theorem away_read (hsp : X.regs .x2 = X.top) {x : Word} {n : Nat} (hn : 0 < n)
    (hr : ReadOk X.env (X.regs .x2) x n) (ho : OffFree X.env X.live x n) (ha : x.toNat % 8 = 0) :
    Away X x.toNat n := by
  rw [hsp] at hr
  unfold ReadOk at hr
  refine ⟨?_, ?_, ?_⟩
  · rcases hr with h | ⟨-, h | h⟩ <;> omega
  · rcases hr with h | ⟨h, -⟩
    · omega
    · rw [inWindow_iff, BitVec.toNat_ofNat] at h; omega
  · rcases ho with h | h | h
    · omega
    · exact .inl h
    · exact .inr h

/-- `n` bytes at an 8-aligned `x` writable at the entry (`DstOk` at the top) and off the free heap. -/
theorem away_dst (hX : X.Ok need) (hsp : X.regs .x2 = X.top) {x : Word} {n : Nat} (hn : 0 < n)
    (hr : DstOk X.env (X.regs .x2) x n) (ho : OffFree X.env X.live x n) (ha : x.toNat % 8 = 0) :
    Away X x.toNat n := by
  have hf := hX.facts
  unfold WinFacts at hf
  rw [hsp] at hr
  unfold DstOk at hr
  refine ⟨?_, ?_, ?_⟩
  · rcases hr with h | h | h <;> omega
  · rcases hr with h | h | h <;> omega
  · rcases ho with h | h | h
    · omega
    · exact .inl h
    · exact .inr h

end Away

/-! ## The point's header, and the Model on `grind_check`'s failure -/

/-- **The point's buffer from its header**: the capacity word `cap`, the pointer word `ptr`; no block when `cap` is
`0`, else the one block of `16 cap` bytes at `ptr`. -/
theorem evec_buf {M : MachineState} {a : Word} {xs : List (Word × Word)} {bs : List Hole} (h : EVecAtH M a xs bs) :
    ∃ cap : Nat, M.getMem a = BitVec.ofNat 64 cap ∧ cap < 2 ^ 64 ∧
      (M.getMem (a + 8#64)).toNat + 16 * cap < 2 ^ 64 ∧
      (cap = 0 → bs = []) ∧ (cap ≠ 0 → bs = [⟨(M.getMem (a + 8#64)).toNat, alignSize (16 * cap)⟩]) := by
  obtain ⟨cap, ptr, buf, ebs, h0, h1, -, hl, hc, hp, hB, he, hE, rfl⟩ := h
  have hnil : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun l hl => by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hl
    exact (hE k (by omega) hk).2
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, BitVec.add_zero] at h0 h1
  simp only [GenF.Layouts.E.byteSize] at hp hB
  rw [hnil, List.append_nil, h1]
  refine ⟨cap, h0, hc, hp, fun h => ?_, fun h => ?_⟩
  · rcases hB with ⟨-, hb⟩ | ⟨hb, -⟩
    · exact hb
    · omega
  · rcases hB with ⟨hb, -⟩ | ⟨-, b, rfl, h1, h2⟩
    · omega
    · rw [← h1, ← h2]

/-- **`ring_switch`'s Model fails where `grind_check` does.** -/
theorem ringSwitch_none {t : Model.TState} {point s : List LeanVM.Parameters.E}
    (h : (Model.TM.grindCheck 13).run t = none) :
    (Model.ringSwitchRust point s).run t = none := by
  unfold Model.ringSwitchRust
  simp only [StateT.run_bind, h, Option.bind_eq_bind, Option.bind_none]

/-! ## Words a free's write set misses -/

/-- **A word at or above `sp` and the stack limit** is in no step's write set. -/
theorem not_stepW_hi {env : EnvH} {lv : List Hole} {sp a : Word} (h1 : sp.toNat ≤ a.toNat)
    (h2 : env.stackLimit.toNat ≤ a.toNat) : ¬ StepW env lv sp a := fun h => by
  have hl := env.layout
  obtain ⟨-, -, -, ho, -⟩ := env.alloc_ok
  rcases h with h | h | h | ⟨-, h, -⟩
  · omega
  · exact h
  · omega
  · omega

/-- **The result's slot is in no write set of a free of the point's block** `b` (`b` apart from the slot). -/
theorem slot_not_stepW {X : Ctx} {need : Nat} (hX : X.Ok need)
    (hP : RingSwitchPre X.env X.t X.bs X.point X.s X.bp X.live X.bp X.τ X.regs X.m) (hsp : X.regs .x2 = X.top)
    {b : Hole} (hb : b ∈ X.bp) (hin : InHeapB X.env b) {sp a : Word} (hsp' : sp.toNat ≤ X.top.toNat)
    (h1 : (X.regs .x10).toNat ≤ a.toNat)
    (h2 : a.toNat < (X.regs .x10).toNat + 64) : ¬ StepW X.env (X.live.erase b) sp a := fun h => by
  obtain ⟨-, -, -, ⟨-, -, -, -, hds, hs8, hos, -⟩, -, -, -, -, -, -, hbp, -⟩ := hP
  have hab := (hbp b hb).2.1
  unfold Apart at hab
  unfold InHeapB at hin
  have hfa := hX.facts
  unfold WinFacts at hfa
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hab
  rw [hsp] at hds
  simp only [GenF.Layouts.ResultERingWeight.byteSize] at hds hos hab
  have hl := X.env.layout
  obtain ⟨-, -, ho1, ho2, -⟩ := X.env.alloc_ok
  have hr := hX.room
  unfold DstOk at hds
  rcases h with h | h | h | ⟨h3, h4, hp⟩
  · omega
  · exact h
  · omega
  · rcases hos with h0 | h0 | ⟨c, hc, hc1, hc2⟩
    · omega
    · omega
    · refine hp ⟨c, (List.mem_erase_of_ne fun e => ?_).2 hc, by simp, ?_⟩
      · subst e; omega
      · simp only [Hole.Mem, Hole.stop]; omega

/-! ## The inputs, the transcript and the allocator kept -/

section Keep

variable {X : Ctx} {need : Nat} {M M' : MachineState} {W : Word → Prop}

/-- The blocks in use at the entry lie in the heap, from a ghost allocator holding them. -/
theorem live_in {h : LHeap} {lv : List Hole} (hA : AllocAt X.env.alloc M h lv) (hl : ∀ b ∈ X.live, b ∈ lv) :
    ∀ b ∈ X.live, InHeapB X.env b := fun b hb => InHeapB.of_canon hA (hl b hb)

/-- **The transcript at a cut kept** by writes that are low (`StepW` at the entry's top). -/
theorem Tr.keep (hX : X.Ok need) (hP : RingSwitchPre X.env X.t X.bs X.point X.s X.bp X.live X.bp X.τ X.regs X.m)
    (hsp : X.regs .x2 = X.top) (hin : ∀ b ∈ X.live, InHeapB X.env b) {t' : Model.TState}
    (hT : Tr X t' M) (hf : FrameW W M M') (hW : ∀ a, W a → StepW X.env X.live X.top a) : Tr X t' M' := by
  obtain ⟨-, -, -, ⟨hbl, ⟨-, hd, hrq, -⟩, hot, hoq, -⟩, -⟩ := hP
  obtain ⟨hT1, hq⟩ := hT
  have hta := hT1.aligned
  have hqa := hT1.proof.aligned
  rw [hq] at hqa
  have aT := away_dst hX hsp (by decide) hd hot hta
  have aQ := away_read hsp (by decide) hrq hoq hqa
  have hn := hT1.nowrap
  simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.Proof.byteSize] at aT aQ hn
  have e : (X.regs .x14 + BitVec.ofNat 64 GenF.Layouts.Transcript.proof).toNat = (X.regs .x14).toNat + 328 := by
    rw [toNat_add_ofNat (by simp only [GenF.Layouts.Transcript.proof]; omega)]
  have hq' : proofAddr M' (X.regs .x14) = proofAddr M (X.regs .x14) :=
    hf _ fun hw => aT.not_stepW hin (by omega) (by omega) (hW _ hw)
  refine ⟨hT1.keep hf (fun x h1 h2 hw => aT.not_stepW hin h1 h2 (hW x hw)) (fun x h1 h2 hw => ?_)
    (fun b hb x h1 h2 hw => ?_), hq'.trans hq⟩
  · rw [hq] at h1 h2
    exact aQ.not_stepW hin (by omega) h2 (hW x hw)
  · have hib := hin b (hbl b hb)
    have hb8 : b.addr % 8 = 0 := hib.2.2
    exact (away_blk hX (hbl b hb) hib).not_stepW hin (by omega) h2 (hW x hw)

/-- **The inputs kept** by writes that are low or in the transcript. -/
theorem Inp.keep (hX : X.Ok need) (hP : RingSwitchPre X.env X.t X.bs X.point X.s X.bp X.live X.bp X.τ X.regs X.m)
    (hsp : X.regs .x2 = X.top) (hin : ∀ b ∈ X.live, InHeapB X.env b) (hI : Inp X M)
    (hf : FrameW W M M') (hW : ∀ a, W a → StepW X.env X.live X.top a ∨
      ((X.regs .x14).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x14).toNat + GenF.Layouts.Transcript.byteSize)) :
    Inp X M' := by
  obtain ⟨-, -, hbpl, -, -, h8, hrh, hoh, -, aHT, hbp, -, ⟨hrs, hos, aST⟩, hsa, -⟩ := hP
  have aH := away_read hsp (by decide) hrh hoh h8
  simp only [GenF.Layouts.Vec.byteSize, GenF.Layouts.Transcript.byteSize] at aH aHT hW
  obtain ⟨hV, hE⟩ := hI
  have hl1 := hE.1
  simp only [GenF.Layouts.E.byteSize, List.length_map] at hl1
  refine ⟨hV.keep hf ?_ fun b hb x h1 h2 hw => ?_, elistAtH_keep hE hf fun a h1 h2 hw => ?_⟩
  · have hx := (X.regs .x11).isLt
    refine ⟨fun hw => ?_, fun hw => ?_, fun hw => ?_⟩ <;>
    · rcases hW _ hw with hw | hw
      · refine aH.not_stepW hin ?_ ?_ hw <;>
          simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len] <;>
          rw [toNat_add_ofNat (by have := aH.2.1; omega)] <;> omega
      · unfold Apart at aHT
        simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len] at hw
        rw [toNat_add_ofNat (by have := aH.2.1; omega)] at hw
        omega
  · rcases hW _ hw with hw | hw
    · exact (away_blk hX (hbpl b hb) (hin b (hbpl b hb))).not_stepW hin h1 h2 hw
    · have := (hbp b hb).2.2
      unfold Apart at this
      simp only [GenF.Layouts.Transcript.byteSize] at this
      have hib := hin b (hbpl b hb)
      have hfa := hX.facts
      unfold InHeapB at hib
      unfold WinFacts at hfa
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      omega
  · simp only [List.length_map] at h2
    have hne : X.s ≠ [] := fun e => by simp [e] at h2; omega
    have h8s := hsa.resolve_left hne
    have hn0 : 0 < GenF.Layouts.E.byteSize * X.s.length := by
      simp only [GenF.Layouts.E.byteSize]; exact Nat.mul_pos (by decide) (List.length_pos_of_ne_nil hne)
    have aS := away_read hsp hn0 hrs hos h8s
    simp only [GenF.Layouts.E.byteSize] at aS aST
    rcases hW _ hw with hw | hw
    · exact aS.not_stepW hin h1 h2 hw
    · rcases aST with h0 | h0
      · omega
      · unfold Apart at h0
        simp only [GenF.Layouts.Transcript.byteSize] at h0
        omega

/-- **The ghost allocator kept** by writes on the stack below the entry's top or in a region `[x, x + n)` off the
free heap at the entry (`OffFree`: the transcript, the result's slot). -/
theorem Hp.keep (hX : X.Ok need) {lv : List Hole} {δ : Nat} (hH : Hp X M lv δ) (hl : ∀ b ∈ X.live, b ∈ lv)
    {x : Word} {n : Nat} (hot : OffFree X.env X.live x n) (hf : FrameW W M M')
    (hW : ∀ a, W a → (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.top.toNat) ∨
      (x.toNat ≤ a.toNat ∧ a.toNat < x.toNat + n)) :
    Hp X M' lv δ := by
  obtain ⟨h, hA, hhi⟩ := hH
  have hfa := hX.facts
  unfold WinFacts at hfa
  have hok := X.env.alloc_ok.2.2.1
  refine ⟨h, allocAt_keep' hA hf fun a ha => ?_, hhi⟩
  rcases hW a ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨by omega, fun g hg hm => by have := hole_free hA.1 hg hm; omega⟩
  · rcases hot with h0 | h0 | ⟨b, hb, hb1, hb2⟩
    · omega
    · exact ⟨by omega, fun g hg hm => by have := hole_free hA.1 hg hm; omega⟩
    · have hib := InHeapB.of_canon hA (hl b hb)
      unfold InHeapB at hib
      exact ⟨by omega, fun g hg hm => (hole_free hA.1 hg hm).2.2 b (hl b hb)
        (by simp only [Hole.Mem, Hole.stop]; omega)⟩

end Keep

/-- info: 'Rv64mc.ProofF.RingSwitch2.Tr.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tr.keep

/-- info: 'Rv64mc.ProofF.RingSwitch2.Inp.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Inp.keep

/-- info: 'Rv64mc.ProofF.RingSwitch2.Hp.keep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hp.keep

end Rv64mc.ProofF.RingSwitch2
