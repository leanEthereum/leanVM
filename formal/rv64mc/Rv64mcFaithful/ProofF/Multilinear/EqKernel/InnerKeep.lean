/-
  Rv64mcFaithful.ProofF.Multilinear.EqKernel.InnerKeep

  **The end of one step of a plain pass** (`InnerGoal`), as facts the executor's run leaves: the memory changed only
  in the loop's scratch words and the buffer's entries `j` and `2^k + j` (`InnerW`), those entries `v + v · r` and
  `v · r`. `step_keep` gives what the next step's head (`InAt X bO k (j + 1)`) and the pass latch (`LtAt X bO k`)
  share: the pass's words with the buffer `stepAt pt k (j + 1)`, the pieces and the masks, the allocator.

  ## Main definitions

  * `InnerW`

  ## Main results

  * `step_elist`, `step_keep`, `inner_cond`, `inner_next`, `inner_last`
-/

import Rv64mcFaithful.ProofF.Multilinear.EqKernel.InnerModel
import Rv64mcFaithful.ProofF.Shared.Lemmas.Layout
import Rv64mcFaithful.ProofF.Shared.Lemmas.Block
import Rv64mcFaithful.ProofF.Shared.Lemmas.Move

namespace Rv64mc.ProofF.Multilinear.EqKernel

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Shared.Contracts (EListAtH ESliceH eqKernelD)
open Rv64mc.ProofF.Heap (allocAt_keep' hole_free)

/-- **What one step stores into**: the loop's scratch words `sp + 0x120 .. 0x150` and `sp + 0x168`, and the buffer's
entries `j` and `2^k + j`. -/
def InnerW (X : Ctx) (bO : Hole) (k j : Nat) (a : Word) : Prop :=
  (X.sp.toNat + 0x120 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x158) ∨
    (X.sp.toNat + 0x168 ≤ a.toNat ∧ a.toNat < X.sp.toNat + 0x170) ∨
    (bO.addr + 16 * j ≤ a.toNat ∧ a.toNat < bO.addr + 16 * j + 16) ∨
    (bO.addr + 16 * (2 ^ k + j) ≤ a.toNat ∧ a.toNat < bO.addr + 16 * (2 ^ k + j) + 16)

/-- A list in memory with two elements replaced: the others kept, the new ones at their places. -/
theorem elistAtH_update2 {M M' : MachineState} {p : Word} {xs : List (Word × Word)} {a b : Nat} {u v : Word × Word}
    (h : EListAtH M p xs) (ha : a < xs.length) (hb : b < xs.length) (hab : a ≠ b)
    (hu : EAtH M' (p + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * a)) u)
    (hv : EAtH M' (p + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * b)) v)
    (hj : ∀ j (hj : j < xs.length), j ≠ a → j ≠ b →
      EAtH M' (p + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * j)) xs[j]) :
    EListAtH M' p ((xs.set a u).set b v) := by
  refine ⟨by rw [List.length_set, List.length_set]; exact h.1, fun j hj' => ?_⟩
  rw [List.length_set, List.length_set] at hj'
  by_cases eb : j = b
  · subst eb; rw [List.getElem_set_self]; exact hv
  · rw [List.getElem_set_ne (Ne.symm eb)]
    by_cases ea : j = a
    · subst ea; rw [List.getElem_set_self]; exact hu
    · rw [List.getElem_set_ne (Ne.symm ea)]; exact hj j hj' ea eb

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Multilinear.EqKernel.Link}
  {nN nM need : Nat} {X : Ctx} {ret : Word} {bO : Hole} {k j : Nat} {r R : Reg → Word} {M M' : MachineState}

/-- **One step's buffer**: `out[j + 2^k] = v · r`, `out[j] = v + v · r`, the other entries kept. -/
theorem step_elist (hE : Entry X need ret) (hI : InAt X bO k j r M) (hb : X.env.alloc.top ≤ 0x78000000)
    (hv0 : EAtH M' (pw bO + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * j))
      (Model.limbs ((stepAt X.pt k j).getD j 0 + (stepAt X.pt k j).getD j 0 * X.pt.getD k 0)))
    (hv1 : EAtH M' (pw bO + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * (j + 2 ^ k)))
      (Model.limbs ((stepAt X.pt k j).getD j 0 * X.pt.getD k 0)))
    (hkeep : ∀ a : Word, bO.addr ≤ a.toNat → a.toNat < bO.addr + 16 * X.N →
      ¬ (bO.addr + 16 * j ≤ a.toNat ∧ a.toNat < bO.addr + 16 * j + 16) →
      ¬ (bO.addr + 16 * (2 ^ k + j) ≤ a.toNat ∧ a.toNat < bO.addr + 16 * (2 ^ k + j) + 16) →
      M'.getMem a = M.getMem a) :
    EListAtH M' (pw bO) ((stepAt X.pt k (j + 1)).map Model.limbs) := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  obtain ⟨⟨-, -, -, hOb, -, hkn, -, -, hel⟩, -, hj, -⟩ := hI
  obtain ⟨-, -, -, -, -, o6, -, -, -⟩ := hOb
  have hn := hE.n_lt
  have hlen : (stepAt X.pt k j).length = X.N := by
    rw [stepAt_len, Nat.mod_eq_of_lt (show X.pt.length < 64 from hn)]; rfl
  have hN : 2 ^ k + j + 1 ≤ X.N := by
    have : 2 ^ (k + 1) ≤ 2 ^ X.n := Nat.pow_le_pow_right (by norm_num) hkn
    unfold Ctx.N; rw [Nat.pow_succ] at this; omega
  have hpw : (pw bO).toNat = bO.addr := by
    unfold pw; rw [BitVec.toNat_ofNat]; simp only [GenF.Layouts.E.byteSize] at o6; omega
  have hjl : j < (stepAt X.pt k j).length := by omega
  rw [stepAt_succ, step_plain _ _ _ _ _ hjl, List.map_set, List.map_set]
  have eg : (stepAt X.pt k j).getD j 0 = (stepAt X.pt k j)[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some]
  rw [eg] at hv0 hv1
  refine elistAtH_update2 hel (by simp; omega) (by simp; omega) (by omega) hv1 hv0 fun j' hj' h1 h2 => ?_
  have hj64 : j' < X.N := by simpa [hlen] using hj'
  simp only [GenF.Layouts.E.byteSize] at o6
  refine EAtH.keep (fun y hy1 hy2 => ?_) (hel.2 j' hj') ?_
  · simp only [GenF.Layouts.E.byteSize, BitVec.toNat_add, BitVec.toNat_ofNat, hpw, h64] at hy1 hy2
    exact hkeep y (by omega) (by omega) (by omega) (by omega)
  · simp only [GenF.Layouts.E.byteSize, BitVec.toNat_add, BitVec.toNat_ofNat, hpw, h64]
    omega

/-- **What the next step's head and the pass latch share**, from the run's facts: the stores in `InnerW` only,
entries `j` and `j + 2^k` the step's new values, `sp` and the masks in the registers. -/
theorem step_keep (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) (hE : Entry X need ret)
    (hI : InAt X bO k j r M) (hF : FrameW (InnerW X bO k j) M M') (hc : M'.code = M.code) (h2 : R .x2 = X.sp)
    (hm : Masks R)
    (hv0 : EAtH M' (pw bO + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * j))
      (Model.limbs ((stepAt X.pt k j).getD j 0 + (stepAt X.pt k j).getD j 0 * X.pt.getD k 0)))
    (hv1 : EAtH M' (pw bO + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * (j + 2 ^ k)))
      (Model.limbs ((stepAt X.pt k j).getD j 0 * X.pt.getD k 0))) :
    Pass X bO k (stepAt X.pt k (j + 1)) R M' ∧ Pieces X M' (X.pt.getD k 0) ∧
      M'.getMem (X.at_ 0x158) = 0x0f0f0f0f0f0f0f0f#64 ∧ M'.getMem (X.at_ 0x108) = 0x3333333333333333#64 ∧
      M'.getMem (X.at_ 0x160) = 0x5555555555555555#64 ∧
      M'.getMem (X.at_ 0x68) = pw bO + BitVec.ofNat 64 (8 + 32 * 2 ^ k) ∧ Hp X M' (bO :: X.live) X.D := by
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  have hI0 := hI
  obtain ⟨⟨hFr, hIn, hFix, hOb, -, hkn, h40, h48, -⟩, -, hj, hPc, h158, h108, h160, h68, -, -, -, -, hH⟩ := hI
  obtain ⟨-, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, hFW, hSt, hcode⟩ := hFr
  obtain ⟨o1, o2, o3, o4, o5, o6, c1, c2, c3⟩ := hOb
  obtain ⟨g, hA, hhi⟩ := hH
  have hwin : WindowsH X.env X.top X.m := he ▸ F.win
  have hwf := hwin.winFacts
  unfold WinFacts at hwf
  have hroom := F.roomD
  rw [← he] at hroom
  have htop : 0x220 ≤ X.top.toNat := top_ge F
  have hspN := sp_toNat htop
  have hx2 := hE.x2
  have hN : 2 ^ k + j + 1 ≤ X.N := by
    have : 2 ^ (k + 1) ≤ 2 ^ X.n := Nat.pow_le_pow_right (by norm_num) hkn
    unfold Ctx.N; rw [Nat.pow_succ] at this; omega
  have hD : 16 * X.N ≤ bO.size := by
    rw [o1]; unfold Ctx.D eqKernelD alignSize
    exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))
  simp only [GenF.Layouts.E.byteSize] at o6
  -- the step's entries: in `bO`, in no other block in use
  have hfree : ∀ a : Word, bO.addr ≤ a.toNat → a.toNat < bO.addr + 16 * X.N →
      ∀ b ∈ X.live, ¬ b.Mem a.toNat := by
    intro a h1 h2 b hb hm
    have hne : bO ≠ b := fun e => o2 (e ▸ hb)
    have hdj := Layout.live_disj hA (List.mem_cons_self ..) (List.mem_cons_of_mem _ hb) hne
    simp only [Disj, Hole.Mem, Hole.stop] at hm hdj
    omega
  have kA : ∀ o, (o < 0x120 ∨ (0x158 ≤ o ∧ o < 0x168) ∨ (0x170 ≤ o ∧ o < 0x220)) →
      M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => hF _ fun hw => by
    unfold InnerW Ctx.at_ at hw
    rw [fr_toNat htop (by omega)] at hw
    omega
  have hWr : ∀ a, InnerW X bO k j a →
      (X.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < X.top.toNat) ∨
        (bO.addr ≤ a.toNat ∧ a.toNat < bO.addr + 16 * X.N) := fun a ha => by
    unfold InnerW at ha; omega
  refine ⟨⟨⟨h2, (kA _ (by omega)).trans f1, (kA _ (by omega)).trans f2, (kA _ (by omega)).trans f3,
    (kA _ (by omega)).trans f4, (kA _ (by omega)).trans f5, (kA _ (by omega)).trans f6, (kA _ (by omega)).trans f7,
    (kA _ (by omega)).trans f8, (kA _ (by omega)).trans f9, (kA _ (by omega)).trans f10,
    (kA _ (by omega)).trans f11, (kA _ (by omega)).trans f12, (kA _ (by omega)).trans f13,
    FrameW.trans hFW hF fun a ha => ?_, EnvH.static_frameW hSt hF fun a ha => ?_, hc.trans hcode⟩, ?_, ?_, ?_, hm,
    hkn, (kA _ (by omega)).trans h40, (kA _ (by omega)).trans h48,
    step_elist hE hI0 hwf.2.2.2.2.2.2.1 hv0 hv1 fun a h1 h2 h3 h4 => hF a fun hw => ?_⟩, ?_,
    (kA _ (by omega)).trans h158, (kA _ (by omega)).trans h108, (kA _ (by omega)).trans h160,
    (kA _ (by omega)).trans h68, g, allocAt_keep' hA hF fun a ha => ⟨?_, fun g' hg' hm => ?_⟩, hhi⟩
  · -- the write set: the stack, or the heap outside the blocks in use
    rcases hWr a ha with ⟨h1, h1'⟩ | ⟨h1, h1'⟩
    · exact HeapW.stack h1 (by rw [hx2]; exact h1')
    · exact HeapW.free (by omega) (by omega) (hfree a h1 h1')
  · rcases hWr a ha with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> omega
  · -- the point, kept by the call
    obtain ⟨hlen, hpt, hne⟩ := hIn
    have hK := hE.pre.2.2.2.1
    refine ⟨hlen, elistAtH_keep hpt fun a h1 h2' => hF a fun hw => ?_, hne⟩
    simp only [List.length_map] at h2'
    refine hK a h1 (by simpa [GenF.Layouts.E.byteSize] using h2') ?_
    rcases hWr a hw with ⟨g1, g1'⟩ | ⟨g1, g1'⟩
    · exact Or.inl ⟨g1, by rw [hx2]; exact g1'⟩
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, fun ⟨b, hb, _, hm⟩ => hfree a g1 g1' b hb hm⟩))
  · obtain ⟨f0, f8', f10', f18, f20, f28, f30, f38, f170, f178, f180, f188, f190, f198⟩ := hFix
    exact ⟨(kA _ (by omega)).trans f0, (kA _ (by omega)).trans f8', (kA _ (by omega)).trans f10',
      (kA _ (by omega)).trans f18, (kA _ (by omega)).trans f20, (kA _ (by omega)).trans f28,
      (kA _ (by omega)).trans f30, (kA _ (by omega)).trans f38, (kA _ (by omega)).trans f170,
      (kA _ (by omega)).trans f178, (kA _ (by omega)).trans f180, (kA _ (by omega)).trans f188,
      (kA _ (by omega)).trans f190, (kA _ (by omega)).trans f198⟩
  · -- the header: in the caller's stack or in a block in use
    obtain ⟨-, hslot, -, -, -, -⟩ := hE.pre
    obtain ⟨-, hw, hloc⟩ := hslot
    have hw' := inWindow_iff.1 hw
    simp only [GenF.Layouts.Vec.byteSize] at hw' hloc
    have kS : ∀ c, c < 24 → M'.getMem (X.regs .x10 + BitVec.ofNat 64 c) =
        M.getMem (X.regs .x10 + BitVec.ofNat 64 c) := fun c hc' => hF _ fun hw2 => by
      rw [hx2] at hloc
      have e : (X.regs .x10 + BitVec.ofNat 64 c).toNat = (X.regs .x10).toNat + c := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, h64]; omega
      rcases hWr _ hw2 with ⟨g1, g1'⟩ | ⟨g1, g1'⟩ <;> rw [e] at g1 g1'
      · rcases hloc with ⟨l1, -⟩ | ⟨b, hb, -, l1, l2⟩
        · omega
        · have := allocAt_block hA (List.mem_cons_of_mem _ hb); simp only [Hole.stop] at l2; omega
      · rcases hloc with ⟨l1, -⟩ | ⟨b, hb, -, l1, l2⟩
        · omega
        · refine hfree (X.regs .x10 + BitVec.ofNat 64 c) (by rw [e]; exact g1) (by rw [e]; exact g1') b hb ?_
          simp only [Hole.Mem, Hole.stop] at l2 ⊢; rw [e]; omega
    exact ⟨o1, o2, o3, o4, o5, by simpa [GenF.Layouts.E.byteSize] using o6, (kS _ (by decide)).trans c1,
      (kS _ (by decide)).trans c2, (kS _ (by decide)).trans c3⟩
  · -- the buffer's other entries
    rcases hWr a hw with ⟨g1, g1'⟩ | ⟨g1, g1'⟩
    · omega
    · unfold InnerW at hw; omega
  · obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22,
      p23⟩ := hPc
    exact ⟨(kA _ (by omega)).trans p0, (kA _ (by omega)).trans p1, (kA _ (by omega)).trans p2,
      (kA _ (by omega)).trans p3, (kA _ (by omega)).trans p4, (kA _ (by omega)).trans p5,
      (kA _ (by omega)).trans p6, (kA _ (by omega)).trans p7, (kA _ (by omega)).trans p8,
      (kA _ (by omega)).trans p9, (kA _ (by omega)).trans p10, (kA _ (by omega)).trans p11,
      (kA _ (by omega)).trans p12, (kA _ (by omega)).trans p13, (kA _ (by omega)).trans p14,
      (kA _ (by omega)).trans p15, (kA _ (by omega)).trans p16, (kA _ (by omega)).trans p17,
      (kA _ (by omega)).trans p18, (kA _ (by omega)).trans p19, (kA _ (by omega)).trans p20,
      (kA _ (by omega)).trans p21, (kA _ (by omega)).trans p22, (kA _ (by omega)).trans p23⟩
  · -- the allocator's static
    rcases hWr a ha with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> omega
  · -- the free holes
    have := hole_free hA.1 hg' hm
    rcases hWr a ha with ⟨h1, h1'⟩ | ⟨h1, h1'⟩
    · omega
    · exact this.2.2 bO (List.mem_cons_self ..) (by simp only [Hole.Mem, Hole.stop]; omega)

/-- **The loop's test**: the step cursor past the entry `2^k + j` meets the end `8 + 32 · 2^k` exactly at the
pass's last step. -/
theorem inner_cond {bO : Hole} {k j : Nat} (hk8 : k < 8) (hj : j < 2 ^ k) (hpw : (pw bO).toNat = bO.addr) :
    pw bO + BitVec.ofNat 64 (8 + 16 * (2 ^ k + j)) + 16#64 = pw bO + BitVec.ofNat 64 (8 + 32 * 2 ^ k) ↔
      j + 1 = 2 ^ k := by
  have hk : 2 ^ k < 2 ^ 8 := Nat.pow_lt_pow_right (by norm_num) hk8
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hpw, h64] at this
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hpw, h64]
    omega

/-- **To the next step's head**: `step_keep`, with the cursors moved and the step counted. -/
theorem inner_next (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) (hE : Entry X need ret)
    (hI : InAt X bO k j r M) (hF : FrameW (InnerW X bO k j) M M') (hc : M'.code = M.code) (h2 : R .x2 = X.sp)
    (hm : Masks R)
    (hv0 : EAtH M' (pw bO + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * j))
      (Model.limbs ((stepAt X.pt k j).getD j 0 + (stepAt X.pt k j).getD j 0 * X.pt.getD k 0)))
    (hv1 : EAtH M' (pw bO + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * (j + 2 ^ k)))
      (Model.limbs ((stepAt X.pt k j).getD j 0 * X.pt.getD k 0)))
    (hj1 : j + 1 < 2 ^ k) (h11 : R .x11 = pw bO + BitVec.ofNat 64 (8 + 16 * (j + 1)))
    (h6 : R .x6 = pw bO + BitVec.ofNat 64 (8 + 16 * (2 ^ k + (j + 1)))) (h9 : R .x9 = 0xff00#64)
    (h25 : R .x25 = 0xff000000#64) : InAt X bO k (j + 1) R M' := by
  obtain ⟨hP, hPc, h158, h108, h160, h68, hH⟩ := step_keep he F hE hI hF hc h2 hm hv0 hv1
  exact ⟨hP, hI.2.1, hj1, hPc, h158, h108, h160, h68, h11, h6, h9, h25, hH⟩

/-- **To the pass latch** after the pass's last step: `step_keep`, the buffer the pass's. -/
theorem inner_last (he : X.env = env) (F : Fx env p i L nN nM X.top X.m) (hE : Entry X need ret)
    (hI : InAt X bO k j r M) (hF : FrameW (InnerW X bO k j) M M') (hc : M'.code = M.code) (h2 : R .x2 = X.sp)
    (hm : Masks R)
    (hv0 : EAtH M' (pw bO + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * j))
      (Model.limbs ((stepAt X.pt k j).getD j 0 + (stepAt X.pt k j).getD j 0 * X.pt.getD k 0)))
    (hv1 : EAtH M' (pw bO + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * (j + 2 ^ k)))
      (Model.limbs ((stepAt X.pt k j).getD j 0 * X.pt.getD k 0)))
    (hj1 : j + 1 = 2 ^ k) : LtAt X bO k R M' := by
  obtain ⟨hP, -, -, -, -, -, hH⟩ := step_keep he F hE hI hF hc h2 hm hv0 hv1
  rw [hj1, stepAt_last X.pt hI.1.2.2.2.2.2.1] at hP
  exact ⟨hP, hH⟩

end Rv64mc.ProofF.Multilinear.EqKernel
