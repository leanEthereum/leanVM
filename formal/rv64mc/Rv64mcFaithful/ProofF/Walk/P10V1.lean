/-
  Rv64mcFaithful.ProofF.Walk.P10V1

  **`verify_stacked_opening`'s arguments from part P10** (labels 993 to 997): at `S993`, the transcript at
  `sp + 0xf8` (`a0`), the root's copy at `sp + 0x260` (`a1`), the stack's log (`a2`) and the stack claims' slice
  (`a4`, `a5`) meet `VsoPre`, the claims' blocks `cb` their elements' (`pre10`); the stack claims' count
  (`scs_len10`) and every placed ring weight fitting the stack (`fits10`).

  ## Main results

  * `scs_len10`, `fits10`, `pre10`
-/

import Rv64mcFaithful.ProofF.Walk.P10P
import Rv64mcFaithful.ProofF.Walk.P11Model

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Whir Rv64mc.ProofF.Whir.StackedOpening
open Rv64mc.GenF.Verifier.Walk (Link tmpl)

variable {V : Ent} {L : Link} {need : Nat}

/-- **The stack claims' count**: the ring claim, the claims on the stack, the OOD claim. -/
theorem scs_len10 (v : Cut.V) : v.scs.length = Cut.nStack v + 1 := by
  simp only [Cut.V.scs, stackClaimsOf, Cut.nStack, List.length_cons, List.length_append, List.length_nil]
  omega

/-- **Every placed ring weight of the stack claims fits the stack**: the ring claim's is `QKECCAK`'s placement,
which `build_layout` made (`Model.placements_le_stackLog`); the claims on the stack and the OOD claim are `Eq`. -/
theorem fits10 {v : Cut.V} (h : Cut.RunR V.bc V.pi V.pf v) : PlacedFits v.l.stackLog v.scs := by
  intro c hc pl w hpl
  simp only [Cut.V.scs, stackClaimsOf, List.cons_append, List.mem_cons, List.mem_append, List.mem_filterMap]
    at hc
  rcases hc with rfl | ⟨x, -, hx⟩ | rfl | hc
  · simp only [Model.StackWeightRust.placedRing.injEq] at hpl
    obtain ⟨rfl, -⟩ := hpl
    have hq := h.q
    simp only [Model.LayoutRust.committed, List.getD_eq_getElem?_getD] at hq
    cases hp : v.l.placements[4]? with
    | none => rw [hp] at hq; cases hq
    | some op =>
      rw [hp] at hq
      simp only [Option.getD_some] at hq
      exact Rv64mc.Model.placements_le_stackLog h.k.p.c.g.b.a.built op (List.mem_of_getElem? hp) _ hq
  · simp only [Model.onStackRust, Option.map_eq_some_iff] at hx
    obtain ⟨p, -, rfl⟩ := hx
    cases hpl
  · cases hpl
  · cases hc

/-- **`verify_stacked_opening`'s arguments at label 997**, from `S993`: the stack claims' element blocks `cb`, for
which `VsoPre` holds at every register file holding the call's arguments. -/
theorem pre10 (hO : Ok V L need) {v : Cut.V} {k : Cut.Bk} {lv : List Hole} {r : Reg → Word} {M : MachineState}
    (hS : S993 V v k lv r M) (τ : Nat) : ∃ cb : List Hole, ∀ regs : Reg → Word, regs .x2 = V.sp →
      regs .x10 = V.sp + 248#64 → regs .x11 = V.sp + 608#64 → regs .x12 = BitVec.ofNat 64 v.l.stackLog →
      regs .x14 = M.getMem (V.sp + 864#64) → regs .x15 = BitVec.ofNat 64 (Cut.nStack v + 1) →
      VsoPre V.env v.t8 V.pbs v.root v.scs cb lv τ regs M := by
  have hfrn := hO.frn
  have hly := V.env.layout
  have hao := V.env.alloc_ok
  unfold AllocEnv.Ok at hao
  have hfr := hS.fix.md.fr
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  have hwf := hWs.winFacts
  unfold WinFacts at hwf
  have hsl : V.env.alloc.top ≤ V.env.stackLimit.toNat := by omega
  have hpre := hO.fx.pre
  have hblk : ∀ b ∈ V.bbs ++ V.pbs, b ∈ V.live ∧ InHeapB V.env b := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hq13 := hpre.2.2.2.2.2.1
  rw [hO.fx.r0sp] at hq13
  unfold OnCallerStack at hq13
  simp only [GenF.Layouts.Proof.byteSize] at hq13
  obtain ⟨bufs, hSC, -, hH⟩ := hS.stk
  have hlvP : ∀ b ∈ V.pbs, b ∈ lv := fun b hb => heapAt_sub hH b (hblk b (List.mem_append_right _ hb)).1
  have hab : ∀ b ∈ V.pbs, (BitVec.ofNat 64 b.addr).toNat + b.size ≤ V.env.alloc.top := fun b hb => by
    have := (hblk b (List.mem_append_right _ hb)).2; unfold InHeapB at this
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have e248 := hO.sl_toNat (o := 248) (by decide)
  have e608 := hO.sl_toNat (o := 608) (by decide)
  have etA : Cut.tA V.R0 = V.sp + 248#64 := hO.sl_eq 248
  have htrA : TranscriptAtH V.env M (V.sp + 248#64) v.t8 V.pbs := etA ▸ hS.tr.at_
  have hq : proofAddr M (V.sp + 248#64) = V.R0 .x13 := etA ▸ hS.tr.proof
  have hal16 : V.sp.toNat % 16 = 0 := by have := hO.fx.ctx.al; omega
  have hroot : DigestAtH M (V.sp + 608#64) v.root := by have := hS.fix.root; rwa [hO.sl_eq] at this
  -- the stack claims' buffer and elements
  obtain ⟨cap, ptr, buf, ebs, h0, h8, h16, hle, hlt, hov, hbuf, hlen, hel, hbs⟩ := hSC
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, BitVec.add_zero,
    BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.reduceAdd] at h0 h8 h16
  rw [scs_len10] at hle hlen
  simp only [GenF.Layouts.StackClaim.byteSize] at hov hbuf
  rcases hbuf with ⟨hz, -⟩ | ⟨-, bb, rfl, hba, hbsz⟩
  · omega
  have hown : ∀ x ∈ bufs ++ k.bO, x ∈ k.toM ++ k.bC ++ k.bP ++ k.bK ++ bufs := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact List.mem_append_right _ hx
    · simp [Cut.Bk.toM, Cut.Bk.toB, hx]
  have hin : ∀ x ∈ bufs ++ k.bO, x ∈ lv ∧ InHeapB V.env x := fun x hx =>
    ⟨heapAt_mem8 hH (hown x hx), (hH.fresh x (hown x hx)).2⟩
  obtain ⟨hbl, hbi⟩ := hin bb (by rw [hbs]; simp)
  have hbi' := hbi
  unfold InHeapB at hbi'
  have hal := le_alignSize (80 * cap)
  have eT : GenF.Layouts.Transcript.byteSize = 360 := rfl
  have eP : GenF.Layouts.Proof.byteSize = 48 := rfl
  have eD : GenF.Layouts.Digest.byteSize = 32 := rfl
  have eS : GenF.Layouts.StackClaim.byteSize = 80 := rfl
  refine ⟨ebs.flatten, fun regs e2 e10 e11 e12 e14 e15 => ?_⟩
  unfold VsoPre
  rw [e2, e10, e11, e12, e14, e15, hq, h8, ← scs_len10]
  simp only [GenF.Layouts.Transcript.byteSize, GenF.Layouts.Digest.byteSize, GenF.Layouts.Proof.byteSize,
    GenF.Layouts.StackClaim.byteSize]
  have hn80 : ptr.toNat + 80 * v.scs.length ≤ bb.addr + bb.size := by rw [scs_len10]; omega
  refine ⟨⟨htrA, .inr (.inl ⟨by rw [e248]; omega, by rw [e248]; omega⟩), ?_,
      fun b hb => .inl (by have := hab b hb; rw [e248]; omega)⟩, hlvP,
    .inr (.inl ⟨.inr (by rw [e248]; omega), .inr (by rw [e248]; omega)⟩),
    .inr (.inl ⟨.inr (by omega), .inr (by omega)⟩), hroot, by rw [e608]; omega,
    hO.readOk (by decide) (by decide), .inr (.inl ⟨by rw [e608]; omega, by rw [e608]; omega⟩),
    .inr (.inl ⟨.inr (by rw [e608]; omega), .inr (by rw [e608]; omega)⟩),
    .inr (by have := e608; have := e248; omega), .inl (by rw [e608]; omega),
    fun b hb => .inl (by have := hab b hb; rw [e608]; omega), trivial,
    ⟨by rw [scs_len10, eS]; omega, ebs, hlen.trans (scs_len10 v).symm, rfl, fun j hj hj' => ?_⟩, .inr ?_,
    fun b hb => ?_, ?_⟩
  · rw [hq]
    refine .inr ⟨inWindow_iff.2 (.inr ⟨?_, ?_⟩), .inr ?_⟩ <;> (try simp only [BitVec.toNat_ofNat]) <;> omega
  · have := hel j (by rw [scs_len10]; omega) hj'
    simp only [GenF.Layouts.StackClaim.byteSize, GenF.Layouts.StackClaim.f0, GenF.Layouts.StackClaim.f1,
      BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.add_zero] at this ⊢
    exact this
  · have hw : inWindow ptr (80 * v.scs.length) = true := hWs.heap (by omega) (by omega)
    exact ⟨by omega, readOk9r (by omega) (by omega) hw (.inl (by omega)),
      .inr (.inr ⟨bb, hbl, by omega, by omega⟩),
      .inl (by rw [e248]; omega), .inl (by rw [e608]; omega)⟩
  · obtain ⟨h1, h3⟩ := hin b (by rw [hbs]; exact List.mem_append_right _ hb)
    have h3' := h3
    unfold InHeapB at h3'
    have e : (BitVec.ofNat 64 b.addr).toNat = b.addr := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact ⟨h1, h3, .inl (by rw [e, e248]; omega), .inl (by rw [e, e608]; omega)⟩
  · have hs64 : v.l.stackLog < 2 ^ 64 := by
      have := hS.model.k.p.c.g.b.a.stk.2; omega
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs64]
    exact fits10 hS.model

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.scs_len10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.scs_len10

/-- info: 'Rv64mc.ProofF.Walk.fits10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.fits10

/-- info: 'Rv64mc.ProofF.Walk.pre10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.pre10

end Rv64mc.ProofF.Walk
