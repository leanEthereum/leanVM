/-
  Rv64mcFaithful.ProofF.Whir.Closure1.P2k

  **Closure 1's loop body, the shared part** (`evaluate_basis`, B2, labels 47 to 147): what every variant of claim
  `k`'s weight (`Eq`, `Ring`, `PlacedRing`) uses on the faithful image. A callee's frame keeps CL's memory facts (the
  claims, the scales, the point, the loop's slots, the weights' buffer); the tag word's decode (labels 59 to 67) sends
  CL to the variant's arm; the tail (labels 53 to 58, 143 to 147) stores the weight at `wp + 16 k` and goes to CL at
  `k + 1` or to CT. A variant's run goes from CL at its arm's label to `S53`, the state at label 53 with the weight's
  limbs in `a0`, `a1`. `B2PRGoal` is B2 restricted to a `PlacedRing` claim, and `b2_pr_of` reduces it to the arm's run
  from label 74 to `S53`.

  ## Main definitions

  * `B2.Sp`, `B2.LoopW`, `B2.S53`, `B2PRGoal`

  ## Main results

  * `B2.cl_keep`, `B2.cl_frame`, `B2.cl_frame_stack`, `B2.hp_scoped`: a callee's frame and heap post keep CL
  * `B2.cl_store`: the store of claim `k`'s weight
  * `B2.claim_at`, `B2.tag_of`, `B2.claim_word`, `B2.claim_rd`, `B2.pt_slice`: the claim's facts
  * `B2.b2_dec`: the decode; `B2.b2_tail`: the tail
  * `b2_pr_of`: `B2PRGoal` from the `PlacedRing` arm's run
-/

import Rv64mcFaithful.ProofF.Whir.Closure1.Lemmas
import Rv64mcFaithful.ProofF.Heap.Step
import Rv64mcFaithful.ProofF.Multilinear.ExtendClaims.Basic
import Rv64mcFaithful.ProofF.Shared.Lemmas.MultilinearArgs
import Rv64mcFaithful.ProofF.Shared.Lemmas.Transcript
import Rv64mcFaithful.ProofF.Shared.Lemmas.Block
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Whir.Closure1

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir Rv64mc.ProofF.Heap
open Rv64mc.GenF.Verifier.VerifyStackedOpening.Closure1 (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (stackWeight_move)

namespace B2

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

/-- **The numbers of a call**: the entry's `sp = top`, the frame of `0xc0` bytes below it, the stack limit below the
frame and the deepest callee's `n` bytes, the windows' facts. -/
def Sp (X : Ctx) (top : Word) (n : Nat) : Prop :=
  X.regs .x2 = top ∧ X.sp.toNat + 0xc0 = top.toNat ∧ X.env.stackLimit.toNat + 0xc0 + n ≤ top.toNat ∧
    top.toNat % 16 = 0 ∧ WinFacts X.env top

theorem hyp_sp {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} (h : Hyp env p i L n need X Q ret top) :
    Sp X top n := by
  obtain ⟨hXe, F, hE, -⟩ := h
  have hx2 : X.regs .x2 = top := hE.1.1.2
  have hroom := F.room
  have hwf := F.win.winFacts
  unfold WinFacts at hwf
  subst hXe
  refine ⟨hx2, ?_, by omega, F.al, F.win.winFacts⟩
  unfold Ctx.sp; rw [hx2, toNat_neg (k := 0xc0) rfl (by omega)]; omega

theorem Sp.at {X : Ctx} {top : Word} (hs : Sp X top n) {o : Nat} (ho : o < 0xc0) :
    (X.at_ o).toNat = X.sp.toNat + o := by
  have := hs.2.1; have := top.isLt
  exact toNat_add_ofNat (by omega)

/-- `sp` is the frame's base, `0xc0` below the entry's. -/
theorem Sp.sp_le {X : Ctx} {top : Word} (hs : Sp X top n) : X.sp.toNat ≤ (X.regs .x2).toNat := by
  rw [hs.1]; have := hs.2.1; omega

/-! ## Keeping words -/

/-- **`es` kept** by a memory agreeing on its `16 |es|` bytes. -/
theorem elist_keep {M M' : MachineState} {ptr : Word} {es : List (Word × Word)} (h : EListAtH M ptr es)
    (hk : ∀ x : Word, ptr.toNat ≤ x.toNat → x.toNat < ptr.toNat + GenF.Layouts.E.byteSize * es.length →
      M'.getMem x = M.getMem x) : EListAtH M' ptr es := by
  refine ⟨h.1, fun j hj => ?_⟩
  have h1 := h.1
  obtain ⟨e0, e1⟩ := h.2 j hj
  simp only [GenF.Layouts.E.byteSize, EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1] at h1 e0 e1 hk ⊢
  have a0 : (ptr + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 0).toNat = ptr.toNat + 16 * j := by
    rw [BitVec.add_zero, toNat_add_ofNat (by omega)]
  have a1 : (ptr + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8).toNat = ptr.toNat + 16 * j + 8 := by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  exact ⟨(hk _ (by omega) (by omega)).trans e0, (hk _ (by omega) (by omega)).trans e1⟩

/-- **The claims kept** by a memory agreeing on their `80 n` bytes and on their blocks. -/
theorem claims_keep {M M' : MachineState} {ptr : Word} {cs : List (Model.StackWeightRust × E)} {bs : List Hole}
    (h : StackClaimsSliceH M ptr cs bs)
    (hk : ∀ x : Word, ptr.toNat ≤ x.toNat → x.toNat < ptr.toNat + GenF.Layouts.StackClaim.byteSize * cs.length →
      M'.getMem x = M.getMem x) (hb : ∀ b ∈ bs, ∀ x : Word, b.Mem x.toNat → M'.getMem x = M.getMem x) :
    StackClaimsSliceH M' ptr cs bs := by
  obtain ⟨hlt, ebs, hlen, rfl, hel⟩ := h
  refine ⟨hlt, ebs, hlen, rfl, fun j h h' => ?_⟩
  obtain ⟨hw, e0, e1⟩ := hel j h h'
  simp only [GenF.Layouts.StackClaim.byteSize, GenF.Layouts.StackClaim.f0, GenF.Layouts.StackClaim.f1,
    GenF.Layouts.E.c0, GenF.Layouts.E.c1] at hw e0 e1 hlt hk ⊢
  have ad : ∀ o, o ≤ 80 → (ptr + BitVec.ofNat 64 (80 * j + o)).toNat = ptr.toNat + 80 * j + o :=
    fun o ho => by rw [toNat_add_ofNat (by nlinarith)]; omega
  have hk' : ∀ o, o < 80 → M'.getMem (ptr + BitVec.ofNat 64 (80 * j + o)) =
      M.getMem (ptr + BitVec.ofNat 64 (80 * j + o)) := fun o ho =>
    hk _ (by rw [ad o (by omega)]; omega) (by rw [ad o (by omega)]; nlinarith)
  have ab : ∀ o o', ptr + BitVec.ofNat 64 (80 * j + o) + BitVec.ofNat 64 o' =
      ptr + BitVec.ofNat 64 (80 * j + (o + o')) := fun o o' => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  rw [show ptr + BitVec.ofNat 64 (80 * j + 64) + 0#64 = ptr + BitVec.ofNat 64 (80 * j + (64 + 0)) from
    (ab 64 0).symm ▸ rfl] at e0
  rw [ab] at e1
  refine ⟨stackWeight_move hw (fun o ho _ => by rw [ab]; exact hk' _ (by omega))
    fun y ⟨b, hbm, hm⟩ => hb b (List.mem_flatten.2 ⟨_, List.getElem_mem h', hbm⟩) y hm, ?_, ?_⟩
  · show M'.getMem (ptr + BitVec.ofNat 64 (80 * j + 64) + BitVec.ofNat 64 0) = _
    rw [ab, hk' _ (by omega)]; exact e0
  · show M'.getMem (ptr + BitVec.ofNat 64 (80 * j + 64) + BitVec.ofNat 64 8) = _
    rw [ab, hk' _ (by omega)]; exact e1

/-- The end of `n > 0` readable bytes is in a window. -/
theorem readOk_end {e : EnvH} {sp a : Word} {k : Nat} (h : ReadOk e sp a k) (hk : 0 < k) :
    a.toNat + k ≤ 0xc0000000 := by
  rcases h with h | ⟨hw, -⟩
  · omega
  have hlt : (a.toNat / 8 * 8) < 2 ^ 64 := by have := a.isLt; omega
  have := inWindow_iff.1 hw
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
  omega

/-- A word of a block in use at the entry, in the heap, is outside the call's write set. -/
theorem live_nW {X : Ctx} {b : Hole} (hbl : b ∈ X.live) (hb : InHeapB X.env b) {x : Word} (hm : b.Mem x.toNat) :
    ¬ X.Wr x := by
  have hk : KeptH X.env X.live [] (X.regs .x2) x 1 := by
    simp only [Hole.Mem, Hole.stop] at hm
    exact KeptH.of_block hbl List.not_mem_nil hm.1 (by simp only [Hole.stop]; omega) hb.1 hb.2.1
  exact hk x le_rfl (by omega)

/-- **What a step of the loop may write** without disturbing CL's facts: inside the call's write set `X.Wr`, outside
the frame `[sp, top)` and the first `k` weights from `wp`. -/
def LoopW (X : Ctx) (top wp : Word) (k : Nat) (a : Word) : Prop :=
  X.Wr a ∧ ¬ (X.sp.toNat ≤ a.toNat ∧ a.toNat < top.toNat) ∧
    ¬ (wp.toNat ≤ a.toNat ∧ a.toNat < wp.toNat + GenF.Layouts.E.byteSize * k)

/-- **CL's memory facts kept** by a frame inside `LoopW`. -/
theorem cl_keep {X : Ctx} {top : Word} (hs : Sp X top n)
    (hP : Closure1Pre X.env X.cs X.scales X.pt X.live X.τ X.regs X.m) {wp : Word} {ws : List E} {bW : List Hole}
    {r r' : Reg → Word} {M M' : MachineState} {W : Word → Prop} (hFr : Fr X r M) (hKp : Kp X M)
    (hSl : Sl X wp M) (hWb : Wb X M wp ws bW) (hf : FrameW W M M') (hW : ∀ a, W a → LoopW X top wp ws.length a)
    (hst : X.env.Static M') (hcd : M'.code = X.m.code) (h2 : r' .x2 = X.sp) :
    Fr X r' M' ∧ Kp X M' ∧ Sl X wp M' ∧ Wb X M' wp ws bW := by
  have nw : ∀ x, ¬ X.Wr x → M'.getMem x = M.getMem x := fun x hx => hf x fun hw => hx (hW x hw).1
  have sl : ∀ o, o < 0xc0 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho =>
    hf _ fun hw => (hW _ hw).2.1 ⟨by rw [hs.at ho]; omega, by rw [hs.at ho]; have := hs.2.1; omega⟩
  obtain ⟨-, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, hFW, -, -⟩ := hFr
  obtain ⟨k0, k1, k2, kc, k3, k4, kS, kX⟩ := hKp
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hSl
  obtain ⟨-, hR10, hK10, -, hcl, -, hRsh, hKsh, -, hKs, -, hKpt, -⟩ := hP
  have e10 := readOk_end hR10 (by omega)
  replace hKsh : KeptH X.env X.live [] (X.regs .x2) X.sh 24 := hKsh
  have esh : X.sh.toNat + 24 ≤ 0xc0000000 := readOk_end hRsh (by omega)
  have w10 : ∀ o, o < 24 → ¬ X.Wr (X.regs .x10 + BitVec.ofNat 64 o) := fun o ho =>
    hK10 _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  have wsh : ∀ o, o < 24 → ¬ X.Wr (X.sh + BitVec.ofNat 64 o) := fun o ho =>
    hKsh _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  refine ⟨⟨h2, (sl _ (by norm_num)).trans f1, (sl _ (by norm_num)).trans f2, (sl _ (by norm_num)).trans f3,
    (sl _ (by norm_num)).trans f4, (sl _ (by norm_num)).trans f5, (sl _ (by norm_num)).trans f6,
    (sl _ (by norm_num)).trans f7, (sl _ (by norm_num)).trans f8, (sl _ (by norm_num)).trans f9,
    (sl _ (by norm_num)).trans f10, (sl _ (by norm_num)).trans f11, (sl _ (by norm_num)).trans f12,
    (sl _ (by norm_num)).trans f13, hFW.trans hf fun a h => (hW a h).1, hst, hcd⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨(sl _ (by norm_num)).trans s1, (sl _ (by norm_num)).trans s2,
    (sl _ (by norm_num)).trans s3, (sl _ (by norm_num)).trans s4, (sl _ (by norm_num)).trans s5,
    (sl _ (by norm_num)).trans s6, (sl _ (by norm_num)).trans s7⟩,
    ⟨hWb.1, hWb.2.1, elist_keep hWb.2.2 fun x h1 h2 => hf x fun hw => (hW x hw).2.2 ⟨h1, by simpa using h2⟩⟩⟩
  · have := w10 0 (by omega); rw [BitVec.add_zero] at this; rw [nw _ this]; exact k0
  · rw [nw _ (w10 8 (by omega))]; exact k1
  · rw [nw _ (w10 16 (by omega))]; exact k2
  · rcases kc with h0 | ⟨hsc, hcb⟩
    · exact .inl h0
    rcases hcl with h0 | ⟨-, -, hKc, -⟩
    · exact .inl h0
    refine .inr ⟨claims_keep hsc (fun x h1 h2 => nw x (hKc x h1 h2)) fun b hb x hm => ?_, hcb⟩
    exact nw x (live_nW (hcb b hb).1 (hcb b hb).2 hm)
  · rw [nw _ (wsh 8 (by omega))]; exact k3
  · rw [nw _ (wsh 16 (by omega))]; exact k4
  · refine elist_keep kS fun x h1 h2 => nw x (hKs x h1 ?_)
    simp only [List.length_map] at h2; exact h2
  · refine elist_keep kX fun x h1 h2 => nw x (hKpt x h1 ?_)
    simpa using h2

/-! ## The buffer and the blocks in use -/

/-- **The buffer's first `c` elements lie in its block**, for `c` at most the claims' count. -/
theorem buf_mem {X : Ctx} {wp : Word} {bW : List Hole} (hB : BufH wp (GenF.Layouts.E.byteSize * X.cs.length) bW)
    {c : Nat} (hk : c ≤ X.cs.length) {x : Nat} (h1 : wp.toNat ≤ x) (h2 : x < wp.toNat + GenF.Layouts.E.byteSize * c) :
    ∃ b ∈ bW, b.Mem x := by
  rcases hB with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · simp only [GenF.Layouts.E.byteSize] at h0 h2; omega
  · have := le_alignSize (GenF.Layouts.E.byteSize * X.cs.length)
    simp only [GenF.Layouts.E.byteSize] at this h2 hbs
    exact ⟨b, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **Two blocks in use are disjoint.** -/
theorem blk_disj {ae : AllocEnv} {M : MachineState} {g : LHeap} {lv : List Hole} (hA : AllocAt ae M g lv) {b c : Hole}
    (hb : b ∈ lv) (hc : c ∈ lv) (hne : b ≠ c) : Disj b c := by
  have : Std.Symm Disj := ⟨fun _ _ h => Disj.symm h⟩
  exact (List.pairwise_append.1 hA.1.2.2.1.disj).2.1.forall hb hc hne

/-- **A callee's frame keeps the loop's facts**: entered at `sp` with the blocks `lv` in use, the buffer's among
them, it writes inside `LoopW`. -/
theorem heapW_loop {X : Ctx} {top : Word} (hs : Sp X top n) {M : MachineState} {g : LHeap} {lv : List Hole}
    {wp : Word} {ws : List E} {bW : List Hole} (hA : AllocAt X.env.alloc M g lv) (hpm : lv.Perm (bW ++ X.live))
    (hWb : Wb X M wp ws bW) (hk : ws.length ≤ X.cs.length) {regs : Reg → Word} (h2 : regs .x2 = X.sp) :
    ∀ a, HeapW X.env lv [] (fun _ _ _ => False) regs M a → LoopW X top wp ws.length a := by
  intro a hw
  have hwf := hs.2.2.2.2
  unfold WinFacts at hwf
  have hsp := hs.2.1
  have hlim := hs.2.2.1
  have hle := hs.sp_le
  have hl := X.env.layout
  have hbuf : ∀ x, wp.toNat ≤ x → x < wp.toNat + GenF.Layouts.E.byteSize * ws.length →
      X.env.alloc.bottom ≤ x ∧ x < X.env.alloc.top ∧ Prot lv [] x := fun x h1 h2 => by
    obtain ⟨b, hb, hm⟩ := buf_mem hWb.1 hk h1 h2
    have hbl : b ∈ lv := hpm.symm.subset (List.mem_append_left _ hb)
    have := allocAt_block hA hbl
    simp only [Hole.Mem, Hole.stop] at hm
    exact ⟨by omega, by omega, b, hbl, List.not_mem_nil, by simp only [Hole.Mem, Hole.stop]; omega⟩
  unfold HeapW MayWriteH at hw
  rw [h2] at hw
  rcases hw with h | h | h | ⟨h1, h3, hp⟩
  · refine ⟨.inl ⟨h.1, by omega⟩, by omega, fun hb => ?_⟩
    have := hbuf _ hb.1 hb.2; omega
  · exact h.elim
  · refine ⟨.inr (.inr (.inl h)), by omega, fun hb => ?_⟩
    have := hbuf _ hb.1 hb.2; omega
  · refine ⟨.inr (.inr (.inr ⟨h1, h3, fun ⟨b, hb, _, hm⟩ => hp ⟨b, ?_, List.not_mem_nil, hm⟩⟩)), by omega,
      fun hb => hp (hbuf _ hb.1 hb.2).2.2⟩
    exact hpm.symm.subset (List.mem_append_right _ hb)

/-- A callee touching only its stack below `sp` writes inside a heap callee's write set. -/
theorem stackW_heapW {X : Ctx} {lv : List Hole} {regs : Reg → Word} {M : MachineState} (h2 : regs .x2 = X.sp)
    {a : Word} (h : StackW X.env X.sp (fun _ => False) a) : HeapW X.env lv [] (fun _ _ _ => False) regs M a := by
  rcases h with h | h
  · exact .inl (by rw [h2]; exact h)
  · exact h.elim

/-- **The allocator kept by a callee touching only its stack.** -/
theorem allocAt_stack {X : Ctx} {top : Word} (hs : Sp X top n) {M M' : MachineState} {g : LHeap}
    {lv : List Hole} (hA : AllocAt X.env.alloc M g lv) (hf : FrameW (StackW X.env X.sp (fun _ => False)) M M') :
    AllocAt X.env.alloc M' g lv := by
  have hwf := hs.2.2.2.2
  unfold WinFacts at hwf
  refine allocAt_keep hA hf fun a h => ?_
  rcases h with h | h
  · omega
  · exact h.elim

/-! ## Claim `k`'s weight stored -/

/-- **The store of claim `k`'s weight** `v` at `a0 = wp + 16 k`, `a1 = a0 + 8`: CL's memory facts with `ws ++ [v]`,
the allocator kept. -/
theorem cl_store {X : Ctx} {top : Word} (hs : Sp X top n)
    (hP : Closure1Pre X.env X.cs X.scales X.pt X.live X.τ X.regs X.m) {wp : Word} {ws : List E} {bW : List Hole}
    {r r' : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hFr : Fr X r M) (hKp : Kp X M)
    (hSl : Sl X wp M) (hWb : Wb X M wp ws bW) (hk : ws.length < X.cs.length) (hA : AllocAt X.env.alloc M g lv)
    (hpm : lv.Perm (bW ++ X.live)) (hfr : ∀ b ∈ bW, b ∉ X.live) (h2 : r' .x2 = X.sp) {a0 a1 : Word} {v : E}
    (e0 : a0.toNat = wp.toNat + GenF.Layouts.E.byteSize * ws.length) (e1 : a1.toNat = a0.toNat + 8) :
    Fr X r' ((M.setMem a0 (Model.limbs v).1).setMem a1 (Model.limbs v).2) ∧
      Kp X ((M.setMem a0 (Model.limbs v).1).setMem a1 (Model.limbs v).2) ∧
      Sl X wp ((M.setMem a0 (Model.limbs v).1).setMem a1 (Model.limbs v).2) ∧
      Wb X ((M.setMem a0 (Model.limbs v).1).setMem a1 (Model.limbs v).2) wp (ws ++ [v]) bW ∧
      AllocAt X.env.alloc ((M.setMem a0 (Model.limbs v).1).setMem a1 (Model.limbs v).2) g lv := by
  have hwf := hs.2.2.2.2
  unfold WinFacts at hwf
  have hsp := hs.2.1
  have hlim := hs.2.2.1
  have hl := X.env.layout
  have hb16 := hWb.2.1
  simp only [GenF.Layouts.E.byteSize] at e0 hb16
  have hst := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcd := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  -- both words in the buffer's block, a block in use the entry did not have
  have hin : ∀ a : Word, a = a0 ∨ a = a1 → wp.toNat + 16 * ws.length ≤ a.toNat ∧
      ∃ b ∈ bW, b ∈ lv ∧ b.Mem a.toNat ∧ X.env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ X.env.alloc.top := by
    rintro a (rfl | rfl)
    all_goals
      obtain ⟨b, hb, hm⟩ := buf_mem hWb.1 (c := ws.length + 1) (by omega) (x := a.toNat) (by omega)
        (by simp only [GenF.Layouts.E.byteSize]; omega)
      have hbl : b ∈ lv := hpm.symm.subset (List.mem_append_left _ hb)
      have := allocAt_block hA hbl
      exact ⟨by omega, b, hb, hbl, hm, this.1, this.2.1⟩
  have hW : ∀ a, (a = a0 ∨ a = a1) → LoopW X top wp ws.length a := fun a ha => by
    obtain ⟨hge, b, hb, hbl, hm, hb1, hb2⟩ := hin a ha
    simp only [Hole.Mem, Hole.stop] at hm
    refine ⟨.inr (.inr (.inr ⟨by omega, by omega, fun ⟨c, hc, _, hmc⟩ => ?_⟩)), by omega,
      by simp only [GenF.Layouts.E.byteSize]; omega⟩
    have hcl : c ∈ lv := hpm.symm.subset (List.mem_append_right _ hc)
    exact (blk_disj hA hbl hcl fun e => hfr b hb (e ▸ hc)).not_mem (by simp only [Hole.Mem, Hole.stop]; omega) hmc
  have hf : FrameW (fun a => a = a0 ∨ a = a1) M ((M.setMem a0 (Model.limbs v).1).setMem a1 (Model.limbs v).2) :=
    ((FrameW.refl _ M).setMem (.inl rfl)).setMem (.inr rfl)
  have hlo : ∀ a, (a = a0 ∨ a = a1) → a.toNat < X.env.staticLo.toNat := fun a ha => by
    obtain ⟨-, b, -, -, hm, -, hb2⟩ := hin a ha
    simp only [Hole.Mem, Hole.stop] at hm; omega
  have hst2 : X.env.Static ((M.setMem a0 (Model.limbs v).1).setMem a1 (Model.limbs v).2) :=
    EnvH.static_setMem (EnvH.static_setMem hst (.inl (hlo a0 (.inl rfl)))) (.inl (hlo a1 (.inr rfl)))
  obtain ⟨hFr', hKp', hSl', hWb'⟩ := cl_keep hs hP hFr hKp hSl hWb hf hW hst2 (by simp [hcd]) h2
  refine ⟨hFr', hKp', hSl', ⟨hWb.1, hWb.2.1, ?_, fun j hj => ?_⟩, allocAt_keep' hA hf fun a ha => ⟨?_, ?_⟩⟩
  · simp only [List.length_map, List.length_append, List.length_singleton, GenF.Layouts.E.byteSize]; omega
  · simp only [List.length_map, List.length_append, List.length_singleton] at hj
    rcases Nat.lt_or_ge j ws.length with hj' | hj'
    · have h := hWb'.2.2.2 j (by simpa using hj')
      simpa only [List.map_append, List.getElem_append, List.length_map, hj', dite_true] using h
    · have hjk : j = ws.length := by omega
      subst hjk
      simp only [List.map_append, List.map_cons, List.map_nil, List.length_map, le_refl,
        List.getElem_append_right, Nat.sub_self, List.getElem_cons_zero, EAtH, GenF.Layouts.E.c0,
        GenF.Layouts.E.c1]
      have hk16 : wp.toNat + 16 * ws.length + 16 < 2 ^ 64 := by omega
      have t0 : (wp + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * ws.length)).toNat = wp.toNat + 16 * ws.length :=
        toNat_add_ofNat (by simp only [GenF.Layouts.E.byteSize]; omega)
      have q0 : wp + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * ws.length) + BitVec.ofNat 64 0 = a0 := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.add_zero, t0, e0]
      have q1 : wp + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * ws.length) + BitVec.ofNat 64 8 = a1 := by
        apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat (by rw [t0]; omega), t0, e1, e0]
      have ne : a0 ≠ a1 := fun e => by rw [e] at e1; omega
      rw [q0, q1, MachineState.getMem_setMem_ne ne, MachineState.getMem_setMem_eq, MachineState.getMem_setMem_eq]
      exact ⟨rfl, rfl⟩
  · obtain ⟨-, b, -, -, hm, -, hb2⟩ := hin a ha
    simp only [Hole.Mem, Hole.stop] at hm; omega
  · intro gh hg hmg
    obtain ⟨-, b, -, hbl, hm, -, -⟩ := hin a ha
    exact (Canon.hole_live hA.1.2.2.1 hg hbl).not_mem hmg hm

/-- **CL kept by new registers** agreeing on those it states. -/
theorem clAt_regs {X : Ctx} {k : Nat} {wp : Word} {ws : List E} {bW : List Hole} {r r' : Reg → Word}
    {M : MachineState} (h : CLAt X k wp ws bW r M) (e2 : r' .x2 = r .x2) (e8 : r' .x8 = r .x8)
    (e9 : r' .x9 = r .x9) (e18 : r' .x18 = r .x18) (e20 : r' .x20 = r .x20) (e21 : r' .x21 = r .x21)
    (e22 : r' .x22 = r .x22) : CLAt X k wp ws bW r' M := by
  obtain ⟨⟨h2, hF⟩, h1, h3, h4, h5, h6, h8, h9, h18, h20, h21, h22, hp⟩ := h
  exact ⟨⟨e2.trans h2, hF⟩, h1, h3, h4, h5, h6, e8.trans h8, e9.trans h9, e18.trans h18, e20.trans h20,
    e21.trans h21, e22.trans h22, hp⟩

/-- A word of claim `k`, `o` bytes in, is in a window and as a number `cp + 80 k + o`. -/
theorem claim_word {X : Ctx} (hP : Closure1Pre X.env X.cs X.scales X.pt X.live X.τ X.regs X.m) {k : Nat}
    (hk : k < X.cs.length) {o : Nat} (ho : o + 8 ≤ GenF.Layouts.StackClaim.byteSize) :
    (X.cp + BitVec.ofNat 64 (GenF.Layouts.StackClaim.byteSize * k) + BitVec.ofNat 64 o).toNat =
      X.cp.toNat + GenF.Layouts.StackClaim.byteSize * k + o ∧
    inWindow (X.cp + BitVec.ofNat 64 (GenF.Layouts.StackClaim.byteSize * k) + BitVec.ofNat 64 o) 8 = true ∧
    X.cp.toNat % 8 = 0 := by
  obtain ⟨-, -, -, -, hcl, -⟩ := hP
  rcases hcl with h0 | ⟨ha, hR, -⟩
  · rw [h0] at hk; simp at hk
  replace hR : ReadOk X.env (X.regs .x2) X.cp (GenF.Layouts.StackClaim.byteSize * X.cs.length) := hR
  replace ha : X.cp.toNat % 8 = 0 := ha
  have he := readOk_end hR (by simp only [GenF.Layouts.StackClaim.byteSize]; omega)
  simp only [GenF.Layouts.StackClaim.byteSize] at he ho hR ⊢
  have hn : 80 * k + 80 ≤ 80 * X.cs.length := by omega
  have e : (X.cp + BitVec.ofNat 64 (80 * k) + BitVec.ofNat 64 o).toNat = X.cp.toNat + 80 * k + o := by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  refine ⟨e, ?_, ha⟩
  rcases hR with h | ⟨hw, -⟩
  · omega
  have hlt : (X.cp.toNat / 8 * 8) < 2 ^ 64 := by have := X.cp.isLt; omega
  have := inWindow_iff.1 hw
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
  exact inWindow_iff.2 (by rw [e]; omega)

/-- Facts an executor run does not read, kept out of its closers' context. -/
@[irreducible] def Stash (p : Prop) : Prop := p

theorem Stash.mk {p : Prop} (h : p) : Stash p := by unfold Stash; exact h

theorem Stash.out {p : Prop} (h : Stash p) : p := by unfold Stash at h; exact h

/-- **Claim `k`'s weight** at `cp + 80 k`, owning blocks in use at the entry, in the heap. -/
theorem claim_at {X : Ctx} {M : MachineState} (hKp : Kp X M) {k : Nat} (hk : k < X.cs.length) :
    ∃ eb, StackWeightAtH M (X.cp + BitVec.ofNat 64 (GenF.Layouts.StackClaim.byteSize * k)) X.cs[k].1 eb ∧
      ∀ b ∈ eb, b ∈ X.live ∧ InHeapB X.env b := by
  rcases hKp.2.2.2.1 with h0 | ⟨⟨-, ebs, hlen, he, hel⟩, hcb⟩
  · rw [h0] at hk; simp at hk
  obtain ⟨hw, -⟩ := hel k hk (by omega)
  refine ⟨ebs[k], by simpa only [GenF.Layouts.StackClaim.f0, Nat.add_zero] using hw, fun b hb => hcb b ?_⟩
  rw [he]; exact List.mem_flatten.2 ⟨_, List.getElem_mem (by omega), hb⟩

/-- **The niche's tag word** (word 0) of each variant: `2^63` for `Eq`, `2^63 + 1` for `Ring`, at least `2^63 + 2`
(modulo `2^64`) for `PlacedRing`. -/
theorem tag_of {M : MachineState} {a : Word} {c : Model.StackWeightRust} {eb : List Hole}
    (h : StackWeightAtH M a c eb) :
    (∀ pt, c = .eq pt → M.getMem a = 0x8000000000000000#64) ∧
      (∀ w, c = .ring w → M.getMem a = 0x8000000000000001#64) ∧
      (∀ pl w, c = .placedRing pl w → 2 ≤ (M.getMem a - 0x8000000000000000#64).toNat) := by
  have e : a + BitVec.ofNat 64 GenF.Layouts.StackWeight.tagOffset = a := BitVec.add_zero a
  refine ⟨fun pt hc => ?_, fun w hc => ?_, fun pl w hc => ?_⟩ <;> subst hc
  · obtain ⟨ht, -⟩ := h; rw [e] at ht; exact ht
  · obtain ⟨ht, -⟩ := h; rw [e] at ht; exact ht
  · obtain ⟨ht, -⟩ := h; rw [e] at ht; exact ht

set_option rv_sym.heap true in
/-- **The variant's decode** (labels 59 to 67): to `Eq` (label 47), `Ring` (68) or `PlacedRing` (74), by claim `k`'s
weight, CL unchanged but `x10`, `x11`. -/
theorem b2_dec {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {wp : Word}
    {bW : List Hole} {k : Nat} {ws : List E} (hH : Hyp env p i L n need X Q ret top) (hk : k < X.cs.length)
    (kE : ∀ pt, X.cs[k].1 = .eq pt → ∀ r M, CLAt X k wp ws bW r M → AtV p i Q ret top rest 94 r M)
    (kR : ∀ w, X.cs[k].1 = .ring w → ∀ r M, CLAt X k wp ws bW r M → AtV p i Q ret top rest 136 r M)
    (kP : ∀ pl w, X.cs[k].1 = .placedRing pl w → ∀ r M, CLAt X k wp ws bW r M → AtV p i Q ret top rest 148 r M)
    {r : Reg → Word} {M : MachineState} (h : CLAt X k wp ws bW r M) : AtV p i Q ret top rest 118 r M := by
  have hs := hyp_sp hH
  obtain ⟨hXe, Fx, hEn, hS⟩ := hH
  subst hXe
  have hp := Fx.hp
  have hL := Fx.hL
  have hW := Fx.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hsp := hs.2.1
  have hlim := hs.2.2.1
  have hP : Closure1Pre X.env X.cs X.scales X.pt X.live X.τ X.regs X.m := hEn.1.2.2.2.1.1.2
  obtain ⟨hFr, hKp, hSl, -, -, -, r8, r9, r18, r20, r21, r22, -⟩ := id h
  have h2 := hFr.1
  obtain ⟨c0, c1, c2⟩ := claim_word hP hk (o := 0) (by decide)
  rw [BitVec.add_zero] at c0 c1
  have w38 : M.getMem (X.sp + 56#64) = 0x8000000000000000#64 := hSl.2.2.2.2.2.2
  obtain ⟨eb, hsw, -⟩ := claim_at hKp hk
  obtain ⟨tE, tR, tP⟩ := tag_of hsw
  have stash := Stash.mk (And.intro h (And.intro kE (And.intro kR (And.intro kP (And.intro tE (And.intro tR tP))))))
  have hR := And.intro h2 (And.intro r8 r22)
  clear hFr hKp hEn hS hSl hP r9 r18 r20 r21 h kE kR kP tE tR tP hsw
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [94, 136, 148] with [hL]
  all_goals obtain ⟨h, kE, kR, kP, tE, tR, tP⟩ := stash.out
  · exact c1
  · -- `Eq`: the tag is the niche's start
    rw [w38, BitVec.xor_eq_zero_iff] at hc
    cases hcl : X.cs[k].1 with
    | eq pt => exact kE pt hcl _ _ (clAt_regs h ((Tactic.rf_get_x2 ..).trans h2.symm)
        ((Tactic.rf_get_x8 ..).trans r8.symm) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x20 ..)
        (Tactic.rf_get_x21 ..) ((Tactic.rf_get_x22 ..).trans r22.symm))
    | ring w => exact absurd ((tR w hcl).symm.trans hc) (by decide)
    | placedRing pl w => have := tP pl w hcl; rw [hc] at this; exact absurd this (by decide)
  · -- `PlacedRing`, a negative word other than the two tags
    rw [w38] at hc hc_2
    cases hcl : X.cs[k].1 with
    | eq pt => rw [tE pt hcl] at hc_2; exact absurd rfl hc_2
    | ring w => rw [tR w hcl] at hc; exact absurd rfl hc
    | placedRing pl w => exact kP pl w hcl _ _ (clAt_regs h ((Tactic.rf_get_x2 ..).trans h2.symm)
        ((Tactic.rf_get_x8 ..).trans r8.symm) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x20 ..)
        (Tactic.rf_get_x21 ..) ((Tactic.rf_get_x22 ..).trans r22.symm))
  · -- `Ring`: the tag is the niche's start plus one
    rw [w38] at hc hc_2
    cases hcl : X.cs[k].1 with
    | eq pt => rw [tE pt hcl] at hc; exact absurd hc (by decide)
    | ring w => exact kR w hcl _ _ (clAt_regs h ((Tactic.rf_get_x2 ..).trans h2.symm)
        ((Tactic.rf_get_x8 ..).trans r8.symm) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x20 ..)
        (Tactic.rf_get_x21 ..) ((Tactic.rf_get_x22 ..).trans r22.symm))
    | placedRing pl w =>
      have ht := tP pl w hcl
      have e : M.getMem (X.cp + BitVec.ofNat 64 (GenF.Layouts.StackClaim.byteSize * k)) =
          1#64 ^^^ 0x8000000000000000#64 := by
        rw [← hc, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
      rw [e] at ht; exact absurd ht (by decide)
  · -- `PlacedRing`, a nonnegative word
    cases hcl : X.cs[k].1 with
    | eq pt => rw [tE pt hcl] at hc_1; exact absurd hc_1 (by decide)
    | ring w => rw [tR w hcl] at hc_1; exact absurd hc_1 (by decide)
    | placedRing pl w => exact kP pl w hcl _ _ (clAt_regs h ((Tactic.rf_get_x2 ..).trans h2.symm)
        ((Tactic.rf_get_x8 ..).trans r8.symm) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x18 ..) (Tactic.rf_get_x20 ..)
        (Tactic.rf_get_x21 ..) ((Tactic.rf_get_x22 ..).trans r22.symm))

/-- **At label 53, claim `k`'s weight `v` computed**: CL's facts but the Model's, which has `ws ++ [v]` as the first
`k + 1` weights, and `v`'s limbs in `x10`, `x11`. -/
def S53 (X : Ctx) (k : Nat) (wp : Word) (ws : List E) (bW : List Hole) (v : E) (r : Reg → Word) (M : MachineState) :
    Prop :=
  Fr X r M ∧ Kp X M ∧ Sl X wp M ∧ k < X.cs.length ∧ wsOf X.cs X.pt (k + 1) = some (ws ++ [v]) ∧ Wb X M wp ws bW ∧
    r .x8 = 1#64 ∧ r .x9 = wp + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * k + 8) ∧
    r .x18 = BitVec.ofNat 64 (X.cs.length - k) ∧ r .x20 = X.regs .x11 ∧ r .x21 = X.regs .x12 ∧
    r .x22 = X.cp + BitVec.ofNat 64 (GenF.Layouts.StackClaim.byteSize * k) ∧
    r .x10 = (Model.limbs v).1 ∧ r .x11 = (Model.limbs v).2 ∧ Hp X M bW (wδ X.cs.length)

/-- The claims' count is below `2^64`. -/
theorem len_lt {X : Ctx} {M : MachineState} (hKp : Kp X M) (hk : 0 < X.cs.length) : X.cs.length < 2 ^ 64 := by
  rcases hKp.2.2.2.1 with h0 | ⟨⟨hlt, -⟩, -⟩
  · rw [h0] at hk; simp at hk
  · simp only [GenF.Layouts.StackClaim.byteSize] at hlt; omega

/-- **The buffer in the heap**: with a claim, the buffer's block is in use, so its `16 n` bytes from `wp` lie in the
heap, `wp` 8-aligned. -/
theorem wb_heap {X : Ctx} {M : MachineState} {wp : Word} {ws : List E} {bW : List Hole} {g : LHeap}
    {lv : List Hole} (hWb : Wb X M wp ws bW) (hA : AllocAt X.env.alloc M g lv) (hpm : lv.Perm (bW ++ X.live))
    (hk : 0 < X.cs.length) : X.env.alloc.bottom ≤ wp.toNat ∧
      wp.toNat + GenF.Layouts.E.byteSize * X.cs.length ≤ X.env.alloc.top ∧ wp.toNat % 8 = 0 := by
  rcases hWb.1 with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
  · simp only [GenF.Layouts.E.byteSize] at h0; omega
  have := allocAt_block hA (b := b) (hpm.symm.subset (by simp))
  have := le_alignSize (GenF.Layouts.E.byteSize * X.cs.length)
  simp only [GenF.Layouts.E.byteSize] at this hbs ⊢
  omega

/-- `x + 8 - 8` for a word at least `8`, the store's address. -/
theorem sub8 {a : Word} (h : 8 ≤ a.toNat) : (a + 18446744073709551608#64).toNat = a.toNat - 8 :=
  toNat_neg (k := 8) rfl h

/-- One claim fewer left: `x18 - 1`. -/
theorem dec18 {c k : Nat} (hc : c < 2 ^ 64) (hk : k < c) :
    BitVec.ofNat 64 (c - k) + 18446744073709551615#64 = BitVec.ofNat 64 (c - (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_neg (k := 1) rfl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem ofNat_add_ofNat (a : Word) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The store cursor advanced: `x9 + 16`. -/
theorem x9_succ (wp : Word) (k : Nat) :
    wp + BitVec.ofNat 64 (16 * k + 8) + 16#64 = wp + BitVec.ofNat 64 (GenF.Layouts.E.byteSize * (k + 1) + 8) := by
  rw [ofNat_add_ofNat, show 16 * k + 8 + 16 = GenF.Layouts.E.byteSize * (k + 1) + 8 by
    simp only [GenF.Layouts.E.byteSize]; omega]

/-- The claim cursor advanced: `x22 + 80`. -/
theorem x22_succ (cp : Word) (k : Nat) :
    cp + BitVec.ofNat 64 (GenF.Layouts.StackClaim.byteSize * k) + 80#64 =
      cp + BitVec.ofNat 64 (GenF.Layouts.StackClaim.byteSize * (k + 1)) := by
  rw [ofNat_add_ofNat, show GenF.Layouts.StackClaim.byteSize * k + 80 = GenF.Layouts.StackClaim.byteSize * (k + 1) by
    simp only [GenF.Layouts.StackClaim.byteSize]; omega]

set_option rv_sym.heap true in
/-- **The tail** (labels 53 to 58, then 59, or 143 to 147 and 149): claim `k`'s weight stored at `wp + 16 k`, the
cursors advanced; to CL at `k + 1`, or after the last claim to CT. -/
theorem b2_tail {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {wp : Word}
    {bW : List Hole} {k : Nat} {ws : List E} (hH : Hyp env p i L n need X Q ret top)
    (kL : ∀ ws' r M, CLAt X (k + 1) wp ws' bW r M → AtV p i Q ret top rest 118 r M)
    (kT : ∀ ws' r M, CTAt X wp ws' bW r M → AtV p i Q ret top rest 298 r M)
    {v : E} {r : Reg → Word} {M : MachineState} (h : S53 X k wp ws bW v r M) : AtV p i Q ret top rest 106 r M := by
  have hs := hyp_sp hH
  obtain ⟨hXe, Fx, hEn, hS⟩ := hH
  subst hXe
  have hp := Fx.hp
  have hL := Fx.hL
  have hW := Fx.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have hsp := hs.2.1
  have hlim := hs.2.2.1
  have hP : Closure1Pre X.env X.cs X.scales X.pt X.live X.τ X.regs X.m := hEn.1.2.2.2.1.1.2
  obtain ⟨hFr, hKp, hSl, hk, hws, hWb, r8, r9, r18, r20, r21, r22, r10, r11, g, lv, hA, hpm, hfr, hhi⟩ := h
  have h2 := hFr.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hlen : ws.length = k := by
    have := wsOf_length (by omega) hws; simp only [List.length_append, List.length_singleton] at this; omega
  have hn64 := len_lt hKp (by omega)
  obtain ⟨hb0, hbe, hb8⟩ := wb_heap hWb hA hpm (by omega)
  simp only [GenF.Layouts.E.byteSize] at hbe r9 ⊢
  have hk1 : 16 * k + 16 ≤ 16 * X.cs.length := by omega
  have e1 : (wp + BitVec.ofNat 64 (16 * k + 8)).toNat = wp.toNat + 16 * k + 8 := by
    rw [toNat_add_ofNat (by omega)]; omega
  have e0 : (wp + BitVec.ofNat 64 (16 * k + 8) + 18446744073709551608#64).toNat = wp.toNat + 16 * k := by
    rw [sub8 (by omega), e1]; omega
  have e0' : (wp + BitVec.ofNat 64 (16 * k + 8) + 18446744073709551608#64).toNat =
      wp.toNat + GenF.Layouts.E.byteSize * ws.length := by rw [e0, hlen]
  have e1' : (wp + BitVec.ofNat 64 (16 * k + 8)).toNat =
      (wp + BitVec.ofNat 64 (16 * k + 8) + 18446744073709551608#64).toNat + 8 := by rw [e0, e1]
  have hfin := fun (r' : Reg → Word) (h2' : r' .x2 = X.sp) =>
    cl_store (v := v) hs hP hFr hKp hSl hWb (by omega) hA hpm hfr h2' e0' e1'
  have stash := Stash.mk (And.intro hfin (And.intro kL (And.intro kT (And.intro hws (And.intro hA
    (And.intro hpm (And.intro hfr (And.intro hhi (And.intro r20 (And.intro r21 hSl))))))))))
  have hR := And.intro h2 (And.intro r8 (And.intro r9 (And.intro r10 (And.intro r11 (And.intro r18 r22)))))
  clear hEn hS r20 r21 kL kT hfin hFr hKp hSl hWb hA hpm hfr hhi hP hws e0' e1'
  unfold AtV
  rv_introT hR
  rv_symTH hp stop [118, 298] with [hL]
  all_goals obtain ⟨hfin, kL, kT, hws, hA, hpm, hfr, hhi, r20, r21, hSl⟩ := stash.out
  · -- the last claim: CT
    rw [dec18 hn64 hk] at hc
    have hkn : k + 1 = X.cs.length := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this; omega
    obtain ⟨hFr2, hKp2, ⟨-, -, -, s20, -, -, -⟩, hWb2, hA2⟩ := hfin _ (Tactic.rf_get_x2 ..)
    refine kT _ _ _ ⟨hFr2, hKp2, s20, ?_, hWb2, ?_, ?_, ?_, ?_, g, lv, hA2, hpm, hfr, hhi⟩
    · rw [← hkn]; exact hws
    · exact (Tactic.rf_get_x8 ..).trans hSl.2.2.2.2.1
    · exact (Tactic.rf_get_x10 ..).trans hSl.2.2.1
    · exact (Tactic.rf_get_x18 ..).trans hSl.2.1
    · exact (Tactic.rf_get_x19 ..).trans hSl.1
  · -- claim `k + 1`: CL
    rw [dec18 hn64 hk] at hc
    have hk1 : k + 1 < X.cs.length := by
      by_contra hh
      exact hc (by rw [show X.cs.length - (k + 1) = 0 by omega])
    obtain ⟨hFr2, hKp2, hSl2, hWb2, hA2⟩ := hfin _ (Tactic.rf_get_x2 ..)
    exact kL _ _ _ ⟨hFr2, hKp2, hSl2, hk1, hws, hWb2, Tactic.rf_get_x8 .., (Tactic.rf_get_x9 ..).trans (x9_succ wp k),
      (Tactic.rf_get_x18 ..).trans (dec18 hn64 hk), (Tactic.rf_get_x20 ..).trans r20,
      (Tactic.rf_get_x21 ..).trans r21, (Tactic.rf_get_x22 ..).trans (x22_succ X.cp k), g, lv, hA2, hpm, hfr, hhi⟩

/-- **A `Vec<E>` in blocks of the heap is a slice** at its pointer and length words. -/
theorem evec_slice {e : EnvH} {M : MachineState} {a sp : Word} {xs : List E} {bs : List Hole}
    (h : EVecAtH M a (xs.map Model.limbs) bs)
    (hb : ∀ b ∈ bs, e.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ e.alloc.top ∧ b.addr % 8 = 0)
    (hw : 0x10000000 ≤ e.alloc.bottom ∧ e.alloc.top ≤ 0x78000000) :
    ESliceH e sp (M.getMem (a + 8#64)) (M.getMem (a + 16#64)) xs M := by
  obtain ⟨cap, ptr, buf, ebs, -, hp, hl, hle, -, hpl, hbuf, hn, hel, rfl⟩ := h
  have hlay := e.layout
  simp only [List.length_map, GenF.Layouts.E.byteSize] at hl hle hel hpl hbuf hn
  change M.getMem (a + BitVec.ofNat 64 8) = ptr at hp
  change M.getMem (a + BitVec.ofNat 64 16) = _ at hl
  refine ⟨hl, ⟨by rw [hp, List.length_map]; simp only [GenF.Layouts.E.byteSize]; omega, fun k hk => by
    rw [hp]; simpa using (hel k (by simpa using hk) (by rw [hn]; simpa using hk)).1⟩, ?_⟩
  by_cases hx : xs = []
  · exact .inl hx
  · right
    have hx0 : 0 < xs.length := List.length_pos_iff.2 hx
    rcases hbuf with ⟨h0, -⟩ | ⟨-, b, rfl, hba, hbs⟩
    · omega
    · obtain ⟨hb1, hb2, hb3⟩ := hb b (by simp)
      have hal := le_alignSize (16 * cap)
      rw [hp]
      simp only [GenF.Layouts.E.byteSize]
      refine ⟨by omega, ?_, .inl (by omega)⟩
      rw [inWindow_iff]; left; omega

/-- **The point's slice** at `(a1, a2)` of the entry, for a callee entered at `sp`. -/
theorem pt_slice {X : Ctx} {top : Word} (hs : Sp X top n)
    (hP : Closure1Pre X.env X.cs X.scales X.pt X.live X.τ X.regs X.m) {M : MachineState} (hKp : Kp X M) :
    ESliceH X.env X.sp (X.regs .x11) (X.regs .x12) X.pt M := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ⟨hl, -, hw⟩, -⟩ := hP
  have hle := hs.sp_le
  refine ⟨hl, hKp.2.2.2.2.2.2.2, ?_⟩
  rcases hw with h | ⟨h1, h2, h3⟩
  · exact .inl h
  · exact .inr ⟨h1, h2, by omega⟩

/-! ## A callee's frame -/

/-- **A heap callee's frame keeps CL's memory facts**: entered at `sp` with the blocks `lv` in use (the buffer's and the
entry's), writing its stack, the allocator's static and the heap outside `lv`. -/
theorem cl_frame {X : Ctx} {top : Word} (hs : Sp X top n)
    (hP : Closure1Pre X.env X.cs X.scales X.pt X.live X.τ X.regs X.m) {wp : Word} {ws : List E} {bW : List Hole}
    {r r' regs : Reg → Word} {M m1 : MachineState} {g : LHeap} {lv : List Hole} (hFr : Fr X r M) (hKp : Kp X M)
    (hSl : Sl X wp M) (hWb : Wb X M wp ws bW) (hk : ws.length ≤ X.cs.length) (hA : AllocAt X.env.alloc M g lv)
    (hpm : lv.Perm (bW ++ X.live)) (h2 : regs .x2 = X.sp)
    (hf : FrameW (HeapW X.env lv [] (fun _ _ _ => False) regs M) M m1) (hst : X.env.Static m1)
    (hcd : m1.code = M.code) (h2' : r' .x2 = X.sp) :
    Fr X r' m1 ∧ Kp X m1 ∧ Sl X wp m1 ∧ Wb X m1 wp ws bW :=
  cl_keep hs hP hFr hKp hSl hWb hf (heapW_loop hs hA hpm hWb hk h2) hst
    (hcd.trans hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) h2'

/-- **A stack-only callee's frame keeps CL's memory facts.** -/
theorem cl_frame_stack {X : Ctx} {top : Word} (hs : Sp X top n)
    (hP : Closure1Pre X.env X.cs X.scales X.pt X.live X.τ X.regs X.m) {wp : Word} {ws : List E} {bW : List Hole}
    {r r' : Reg → Word} {M m1 : MachineState} {g : LHeap} {lv : List Hole} (hFr : Fr X r M) (hKp : Kp X M)
    (hSl : Sl X wp M) (hWb : Wb X M wp ws bW) (hk : ws.length ≤ X.cs.length) (hA : AllocAt X.env.alloc M g lv)
    (hpm : lv.Perm (bW ++ X.live)) (hf : FrameW (StackW X.env X.sp (fun _ => False)) M m1)
    (hst : X.env.Static m1) (hcd : m1.code = M.code) (h2' : r' .x2 = X.sp) :
    Fr X r' m1 ∧ Kp X m1 ∧ Sl X wp m1 ∧ Wb X m1 wp ws bW :=
  cl_frame (regs := r) hs hP hFr hKp hSl hWb hk hA hpm hFr.1 (hf.mono fun _ h => stackW_heapW hFr.1 h) hst hcd h2'

/-- **`Hp` after a scoped callee** entered at CL's bound with CL's allocator: the live set back, the top still within
the bound (`hi_scoped`). -/
theorem hp_scoped {X : Ctx} {top : Word} (hs : Sp X top n) {M m1 : MachineState} {g : LHeap} {lv bW : List Hole}
    (hA : AllocAt X.env.alloc M g lv) (hpm : lv.Perm (bW ++ X.live)) (hfr : ∀ b ∈ bW, b ∉ X.live)
    (hhi : g.list.hi ≤ X.τ + wδ X.cs.length) {R : List Hole → Prop}
    (hpost : HeapPost X.env.alloc lv [] (X.τ + wδ X.cs.length) 0 (fun live' => live' = lv ∧ R live') m1) :
    Hp X m1 bW (wδ X.cs.length) := by
  obtain ⟨h', live', hA1, hpr, hlv, -⟩ := hpost
  subst hlv
  have hwf := hs.2.2.2.2
  unfold WinFacts at hwf
  exact ⟨h', live', hA1, hpm, hfr, hi_scoped (by omega) hA.1 hhi hA1.1 hpr⟩

/-- **Bytes of claim `k`**, `o` to `o + m`, are readable by a callee entered at `sp`. -/
theorem claim_rd {X : Ctx} {top : Word} (hs : Sp X top n)
    (hP : Closure1Pre X.env X.cs X.scales X.pt X.live X.τ X.regs X.m) {k : Nat} (hk : k < X.cs.length) {o m : Nat}
    (ho : o + m ≤ GenF.Layouts.StackClaim.byteSize) (h8 : o % 8 = 0) (hm : m % 8 = 0) :
    ReadOk X.env X.sp (X.cp + BitVec.ofNat 64 (GenF.Layouts.StackClaim.byteSize * k) + BitVec.ofNat 64 o) m := by
  have hle := hs.sp_le
  obtain ⟨-, -, -, -, hcl, -⟩ := hP
  rcases hcl with h0 | ⟨ha, hR, -⟩
  · rw [h0] at hk; simp at hk
  replace hR : ReadOk X.env (X.regs .x2) X.cp (GenF.Layouts.StackClaim.byteSize * X.cs.length) := hR
  replace ha : X.cp.toNat % 8 = 0 := ha
  have he := readOk_end hR (by simp only [GenF.Layouts.StackClaim.byteSize]; omega)
  simp only [GenF.Layouts.StackClaim.byteSize] at he ho hR ⊢
  have hn : 80 * k + 80 ≤ 80 * X.cs.length := by omega
  have e : (X.cp + BitVec.ofNat 64 (80 * k) + BitVec.ofNat 64 o).toNat = X.cp.toNat + 80 * k + o := by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  rcases hR with h | ⟨hw, hst⟩
  · omega
  have hlt : (X.cp.toNat / 8 * 8) < 2 ^ 64 := by have := X.cp.isLt; omega
  have := inWindow_iff.1 hw
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
  unfold ReadOk
  rw [e]
  have h1 : (X.cp.toNat + 80 * k + o) / 8 * 8 = X.cp.toNat + 80 * k + o := by omega
  have h2 : (X.cp.toNat + 80 * k + o + m + 7) / 8 * 8 = X.cp.toNat + 80 * k + o + m := by omega
  have h3 : (X.cp.toNat + 80 * X.cs.length + 7) / 8 * 8 = X.cp.toNat + 80 * X.cs.length := by omega
  rw [h1, h2]
  rw [h3] at hst this
  have hlt' : X.cp.toNat + 80 * k + o < 2 ^ 64 := by omega
  refine .inr ⟨inWindow_iff.2 ?_, by omega⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt']
  omega

end B2

open B2

section

variable (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (n need : Nat)

/-- **B2 at a `PlacedRing` claim**: B2's goal (`B2Goal`) for a claim `k` whose weight is `.placedRing pl w`. -/
def B2PRGoal : Prop :=
  ∀ (X : Ctx) Q ret top rest wp bW k ws pl w, Hyp env p i L n need X Q ret top →
    X.cs[k]?.map Prod.fst = some (.placedRing pl w) →
    (∀ ws' r M, CLAt X (k + 1) wp ws' bW r M → AtV p i Q ret top rest 118 r M) →
    (∀ ws' r M, CTAt X wp ws' bW r M → AtV p i Q ret top rest 298 r M) →
    ∀ r M, CLAt X k wp ws bW r M → AtV p i Q ret top rest 118 r M

end

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {n need : Nat}

/-- **`B2PRGoal` from the `PlacedRing` arm's run**, from CL at label 74 to `S53`: the decode before, the tail after. -/
theorem b2_pr_of
    (hrun : ∀ (X : Ctx) Q ret top rest wp bW k ws, Hyp env p i L n need X Q ret top →
      ∀ (hk : k < X.cs.length) pl w, X.cs[k].1 = .placedRing pl w →
      (∀ v r M, S53 X k wp ws bW v r M → AtV p i Q ret top rest 106 r M) →
      ∀ r M, CLAt X k wp ws bW r M → AtV p i Q ret top rest 148 r M) :
    B2PRGoal env p i L n need := by
  intro X Q ret top rest wp bW k ws pl w hH hpl kL kT r M h
  have hk : k < X.cs.length := h.2.2.2.1
  rw [List.getElem?_eq_getElem hk, Option.map_some, Option.some_inj] at hpl
  refine b2_dec hH hk (fun pt he => absurd (he.symm.trans hpl) (by simp))
    (fun w' he => absurd (he.symm.trans hpl) (by simp)) (fun pl' w' he r M h => ?_) h
  exact hrun X Q ret top rest wp bW k ws hH hk pl' w' he (fun v r M hS => b2_tail hH kL kT hS) r M h

end Rv64mc.ProofF.Whir.Closure1
