/-
  Rv64mcFaithful.ProofF.Transcript.Sumcheck.NoneB

  **The `None` round's tail and head** (labels 251 to 273, 535, 536): from `N251`, `next_scalars(sp + 0xb8,
  transcript, count - 2)` (`nb_call`, to `N256`), its `Err` to `Er` (the Model `none` without a panic: `nb_none`,
  `nb_notFail`, rule 18), the head's 32 bytes by `allocate_first_fit` (`halt` without room), `used` raised, to the cut
  `N274` (`nb_alloc`). Also the keep lemmas of a heap callee's write set at `sp` (`SW`: a step's, frame words, the
  transcript), which the round's later calls share.

  ## Main definitions

  * `SW`: a heap callee's write set at `sp`; `HpR`: the round's heap with its fresh blocks; `Ctx.cs2`
  * `Rgy`, `Ly`: the loop's registers kept through the round; `TB`: a buffer of `E`s
  * `N256`: `next_scalars`' return; `Nb`, `N274`: the head allocated

  ## Main results

  * `sw_wrT`, `sw_s`, `sw_static`, `slot_sw`, `blk_sw`, `Fr.sw`, `Eqs.sw`, `Fx.sw`, `Pt.sw`, `lp_sw`, `tslot`,
    `allocAt_perm`, `evec_tb`, `TB.keep`
  * `nb_none`, `nb_notFail`, `nb_fail`, `room_ns`, `room_round`, `nb_call`, `nb_alloc`, `nb_ok`
-/

import Rv64mcFaithful.ProofF.Transcript.Sumcheck.NoneA

namespace Rv64mc.ProofF.Transcript.Sumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Transcript.NextScalars (Cx)
open Rv64mc.GenF.Verifier.Transcript.Sumcheck (Link tmpl)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr)
open LeanVM.Parameters (E)

variable {X : Ctx} {need : Nat}

/-! ## A heap callee's write set -/

/-- **A heap callee's write set at `sp`**: a step's (its stack, the allocator's static, the heap outside `lv`), the
frame's words from `lo` to `hi`, and the transcript's (`WT`). -/
def SW (X : Ctx) (lv : List Hole) (lo hi : Nat) (y : Word) : Prop :=
  StepW X.env lv X.sp y ∨ (X.sp.toNat + lo ≤ y.toNat ∧ y.toNat < X.sp.toNat + hi) ∨ WT X y

section
variable (O : X.Ok need) {lv : List Hole} {lo hi : Nat} {y : Word}
include O

theorem sw_wrT {r : Reg → Word} {M : MachineState} (F : Fr X r M) (hl : ∀ b ∈ X.live, b ∈ lv) (hhi : hi ≤ 0xe8)
    (h : SW X lv lo hi y) : WrT X y := by
  have := O.sp_toNat
  rcases h with h | ⟨h1, h2⟩ | h
  · exact .inl (h.heapW (fun b hb _ => hl b hb) (by rw [F.2.1]; omega))
  · exact .inl (loc_wrU O F (by unfold Loc; omega))
  · exact wT_wrT O F h

theorem sw_s (C : Cx X.env X.live X.bs X.top X.regs X.m) (hhi : hi ≤ 0xe8) (h : SW X lv lo hi y) :
    y.toNat < X.top.toNat - 0x68 ∨ X.top.toNat ≤ y.toNat := by
  have := O.sp_toNat; have := O.room'
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  rcases h with h | ⟨h1, h2⟩ | h
  · left
    rcases h with h | h | h | ⟨h1, h2, -⟩
    · omega
    · exact h.elim
    · omega
    · omega
  · omega
  · exact wT_s O C h

theorem sw_static (C : Cx X.env X.live X.bs X.top X.regs X.m) (h : SW X lv lo hi y) :
    y.toNat < X.env.staticLo.toNat ∨ X.env.staticHi.toNat ≤ y.toNat := by
  rcases h with h | ⟨h1, h2⟩ | h
  · exact h.static_apart
  · have := O.sp_toNat; have := O.room'; have := X.env.layout; omega
  · exact wT_static O C h

theorem slot_sw (C : Cx X.env X.live X.bs X.top X.regs X.m) {o : Nat} (ho : o < 0x150) (hr : o + 8 ≤ lo ∨ hi ≤ o) :
    ¬ SW X lv lo hi (X.at_ o) := by
  rintro (h | ⟨h1, h2⟩ | h)
  · exact slot_stepW O ho h
  · have := O.at_toNat ho; have := O.sp_toNat; omega
  · exact slot_wT O C ho h

theorem blk_sw (C : Cx X.env X.live X.bs X.top X.regs X.m) {g : LHeap} (hg : GhostOk X.env.alloc g lv)
    (hl : ∀ b ∈ X.live, b ∈ lv) {b : Hole} (hb : b ∈ lv) (hbl : b ∉ X.live) (h1 : b.addr ≤ y.toNat)
    (h2 : y.toNat < b.addr + b.size) : ¬ SW X lv lo hi y := by
  have hk := hg.2.2.1.block b hb
  rw [hg.1, hg.2.1] at hk
  simp only [Hole.stop] at hk
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  have := O.sp_toNat; have := O.room'
  rintro (h | ⟨h3, h4⟩ | h)
  · rcases h with h | h | h | ⟨-, -, hp⟩
    · omega
    · exact h
    · omega
    · exact hp ⟨b, hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩
  · unfold Ctx.sp at *; omega
  · exact blk_wT O C hg hl hb hbl h1 h2 h

end

section
variable (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {lv : List Hole} {lo hi : Nat}
  {M M' : MachineState} (hf : FrameW (SW X lv lo hi) M M') (hhi : hi ≤ 0xe8)
include O C hf hhi

theorem Fr.sw {r r' : Reg → Word} (F : Fr X r M) (hl : ∀ b ∈ X.live, b ∈ lv) (hst : X.env.Static M')
    (hc : M'.code = M.code) (r2 : r' .x2 = X.sp) : Fr X r' M' :=
  Fr.keepT O F hf (fun _ h => sw_wrT O F hl hhi h) (fun _ h => sw_s O C hhi h) hst hc r2

omit C in
theorem Eqs.sw {r : Reg → Word} {M₀ : MachineState} (F : Fr X r M₀) {g : LHeap} (hg : GhostOk X.env.alloc g lv)
    (hl : ∀ b ∈ X.live, b ∈ lv) (hE : Eqs X M) : Eqs X M' := by
  have hx2 := F.2.1
  have := O.sp_toNat; have := O.room'
  have hU := eqsU_lv F hg hl
  refine eqs_keep F.1 (fun y h1 h2 => hf y ?_) hE
  rintro (h | ⟨h3, h4⟩ | h)
  · exact hU y h1 h2 (h.heapW (fun b hb _ => hl b hb) (by rw [hx2]; unfold Ctx.sp at *; omega))
  · exact hU y h1 h2 (loc_wrU O F (by unfold Loc; omega))
  · obtain ⟨-, -, -, -, -, -, ⟨hR, -, hap⟩, -⟩ := F.1
    unfold Ctx.n at h2
    simp only [GenF.Layouts.OptionE.byteSize] at hR hap
    rw [hx2] at hR
    rcases h with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · rcases hR with h | ⟨-, h | h⟩ <;> omega
    · rcases hap with h | h
      · omega
      · unfold Rv64mc.Spec.Transcript.Apart at h; simp only [GenF.Layouts.Transcript.byteSize] at h; omega

omit hhi in
theorem slot_sw' {o : Nat} (ho : o < 0x150) (hr : o + 8 ≤ lo ∨ hi ≤ o) : M'.getMem (X.at_ o) = M.getMem (X.at_ o) :=
  hf _ (slot_sw O C ho hr)

omit hhi in
theorem blk_sw' {g : LHeap} (hg : GhostOk X.env.alloc g lv) (hl : ∀ b ∈ X.live, b ∈ lv) {b : Hole} (hb : b ∈ lv)
    (hbl : b ∉ X.live) {y : Word} (h1 : b.addr ≤ y.toNat) (h2 : y.toNat < b.addr + b.size) :
    M'.getMem y = M.getMem y :=
  hf _ (blk_sw O C hg hl hb hbl h1 h2)

omit hhi in
theorem Fx.sw (hlo : 0x70 ≤ lo) (h : Fx X M) : Fx X M' := by
  obtain ⟨h0, h8, h10, h18, h20, h28, h30, h38, h58, h68⟩ := h
  exact ⟨(slot_sw' O C hf (by decide) (by omega)).trans h0, (slot_sw' O C hf (by decide) (by omega)).trans h8,
    (slot_sw' O C hf (by decide) (by omega)).trans h10, (slot_sw' O C hf (by decide) (by omega)).trans h18,
    (slot_sw' O C hf (by decide) (by omega)).trans h20, (slot_sw' O C hf (by decide) (by omega)).trans h28,
    (slot_sw' O C hf (by decide) (by omega)).trans h30, (slot_sw' O C hf (by decide) (by omega)).trans h38,
    (slot_sw' O C hf (by decide) (by omega)).trans h58, (slot_sw' O C hf (by decide) (by omega)).trans h68⟩

omit hhi in
theorem Pt.sw {k : Nat} {pt : List E} {Q : Word} {g : LHeap} (hA : AllocAt X.env.alloc M g lv)
    (hl : ∀ b ∈ X.live, b ∈ lv) (hQ : X.pb Q ∈ lv) (hk : k ≤ X.n) (hlo : 0x98 ≤ lo) (h : Pt X k pt Q M) :
    Pt X k pt Q M' := by
  obtain ⟨h60, h90, h88, hlen, hel, hin, hnl⟩ := h
  refine ⟨(slot_sw' O C hf (by decide) (by omega)).trans h60,
    (slot_sw' O C hf (by decide) (by omega)).trans h90,
    (slot_sw' O C hf (by decide) (by omega)).trans h88, hlen, fun i hi => ?_, hin, hnl⟩
  have hbk := hA.1.2.2.1.block _ hQ
  rw [hA.1.1, hA.1.2.1] at hbk
  simp only [Ctx.pb, Hole.stop] at hbk
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  have hal := le_alignSize (GenF.Layouts.E.byteSize * X.n)
  simp only [GenF.Layouts.E.byteSize] at hal hbk
  have hx : (Q + BitVec.ofNat 64 (16 * i)).toNat = Q.toNat + 16 * i := toNat_add_ofNat (by omega)
  refine EAtH.keep (fun y h1 h2 => blk_sw' O C hf hA.1 hl hQ hnl ?_ ?_) (hel i hi) (by omega)
  · simp only [Ctx.pb]; omega
  · simp only [Ctx.pb, GenF.Layouts.E.byteSize]; omega

end

/-- The ghost allocator does not depend on the order of the blocks in use. -/
theorem allocAt_perm {ae : AllocEnv} {m : MachineState} {h : LHeap} {live live' : List Hole}
    (hA : AllocAt ae m h live) (hp : live.Perm live') : AllocAt ae m h live' := by
  obtain ⟨⟨hb, ht, hc, hu⟩, rest⟩ := hA
  exact ⟨⟨hb, ht, hc.perm hp, by rw [hu]; exact (hp.map Hole.size).sum_eq⟩, rest⟩

/-! ## The transcript and the slot at a call -/

theorem offFree_lv {env : EnvH} {live live' : List Hole} {a : Word} {n : Nat} (h : OffFree env live a n)
    (hl : ∀ b ∈ live, b ∈ live') : OffFree env live' a n := by
  rcases h with h | h | ⟨b, hb, h1, h2⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨b, hl b hb, h1, h2⟩)

/-- **A transcript callee's slot in the frame** at `sp + o`, for any live set holding the entry's. -/
theorem tslot (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {r : Reg → Word} {M : MachineState}
    (F : Fr X r M) {t : Model.TState} (T : Tr X t M) {lv : List Hole} (hl : ∀ b ∈ X.live, b ∈ lv) {o n : Nat}
    (ho : o + n ≤ 0xe8) (h8 : o % 8 = 0) :
    TranscSlotPre X.env lv X.bs X.sp (X.regs .x11) (X.at_ o) n t M := by
  obtain ⟨hbl, -, hoT, hoQ, -⟩ := F.1.2.1
  have hpre := Tr.pre O F T
  have hq : proofAddr M (X.regs .x11) = X.q := T.2
  have e := O.at_toNat (o := o) (by omega)
  have := O.sp_toNat; have := O.room'; have := O.win.top_le; have := O.align
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  have hast := C.ast
  have hqs := C.qs
  refine ⟨fun b hb => hl b (hbl b hb), hpre, offFree_lv hoT hl, by rw [hq]; exact offFree_lv hoQ hl,
    .inr (.inl ⟨by omega, by omega⟩), by omega, .inr (.inl ⟨.inr (by omega), .inr (by omega)⟩), ?_, ?_,
    fun b hb => ?_⟩
  · unfold Rv64mc.Spec.Transcript.Apart; simp only [GenF.Layouts.Transcript.byteSize]; omega
  · rw [hq]; unfold Rv64mc.Spec.Transcript.Apart Ctx.q proofAddr
    simp only [GenF.Layouts.Proof.byteSize, GenF.Layouts.Transcript.proof]; omega
  · have := T.1.proof.heap b hb
    unfold InHeapB at this
    unfold Rv64mc.Spec.Transcript.Apart
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    left; omega

/-! ## The Model -/

/-- `next_scalars`' count in a `None` round, `count - 2`. -/
abbrev Ctx.cs2 (X : Ctx) : Nat := Model.usizeSub X.count 2

theorem cs2_eq {r : Reg → Word} {M : MachineState} (F : Fr X r M) : X.cs2 = X.count - 2 ∧ 2 ≤ X.count := by
  have h2 : 2 ≤ X.count := F.1.2.2.2.2.1
  have hlt : X.count < 2 ^ 64 := (X.regs .x14).isLt
  refine ⟨?_, h2⟩
  unfold Ctx.cs2 Model.usizeSub
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  simp only [Nat.reducePow, Nat.reduceMod]; omega

/-- **`next_scalars` failing at a `None` round, without its panic, makes `sumcheck` `none`.** -/
theorem nb_none {k : Nat} {pt : List E} {c : E} {tk : Model.TState} (hA : Acc X k pt c tk) (hk : k < X.n)
    (he : X.e k = none) {c0 : E} {t1 : Model.TState} (hs : Model.TM.nextScalar.run tk = some (c0, t1))
    (hn : (Model.TM.nextScalars X.cs2).run t1 = none) :
    (Model.TM.sumcheck X.claim X.count X.eqs).run X.t = none :=
  hA.run_none hk (by rw [he, rp_run_none, hs]; simp [hn])

/-- **…and leaves `sumcheck` without a panic** (the no-abort side). -/
theorem nb_notFail {k : Nat} {pt : List E} {c : E} {tk : Model.TState} (hA : Acc X k pt c tk) (hk : k < X.n)
    (he : X.e k = none) {c0 : E} {t1 : Model.TState} (hs : Model.TM.nextScalar.run tk = some (c0, t1))
    (hn : (Model.TM.nextScalars X.cs2).run t1 = none) (hnf : ¬ nextScalarsFail X.cs2 t1) :
    ¬ sumcheckFail X.count X.eqs ([], X.claim) X.t := by
  refine hA.notFail hk (by rw [he, rp_run_none, hs]; simp [hn]) ?_
  rw [he]
  rintro (hf | ⟨v, t1', hv, hf | ⟨vs, t2, hvs, -⟩⟩)
  · exact NextScalars.notFail_step hs hf
  · rw [hs] at hv; cases hv; exact hnf hf
  · rw [hs] at hv; cases hv; rw [hn] at hvs; cases hvs

/-- **`next_scalars`' panic at a `None` round is `sumcheck`'s** (the stop side). -/
theorem nb_fail {k : Nat} {pt : List E} {c : E} {tk : Model.TState} (hA : Acc X k pt c tk) (hk : k < X.n)
    (he : X.e k = none) {c0 : E} {t1 : Model.TState} (hs : Model.TM.nextScalar.run tk = some (c0, t1))
    (hf : nextScalarsFail X.cs2 t1) : sumcheckFail X.count X.eqs ([], X.claim) X.t :=
  hA.fail hk (by rw [he]; exact .inr ⟨c0, t1, hs, .inl hf⟩)

/-- **The peak covers `next_scalars (count - 2)`** from the top `τ + D`. -/
theorem room_ns {r : Reg → Word} {M : MachineState} (F : Fr X r M) (hn : X.n ≠ 0)
    (h : Room X.env.alloc X.τ (sumcheckP X.count X.n)) :
    Room X.env.alloc (X.τ + X.D) (collectP X.cs2) := by
  obtain ⟨e, h2⟩ := cs2_eq F
  have hm := NextScalars.collectP_mono (j := X.cs2) (n := X.count - 1) (by omega)
    (by have := (X.regs .x14).isLt; unfold Ctx.count; omega)
  unfold Room sumcheckP Ctx.D at *
  simp only [hn, ↓reduceIte] at h
  omega

/-- **`Lp` and the frame's other words through a heap callee** writing `SW` at most. -/
theorem lp_sw (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {lv : List Hole} {lo hi : Nat}
    {M M' : MachineState} (hf : FrameW (SW X lv lo hi) M M') (hhi : hi ≤ 0xe8) (hlo : 0x98 ≤ lo) {g : LHeap}
    (hA : AllocAt X.env.alloc M g lv) (hl : ∀ b ∈ X.live, b ∈ lv) {k : Nat} {pt : List E} {c : E}
    {tk : Model.TState} {Q : Word} (hQ : X.pb Q ∈ lv) {r r' : Reg → Word} (h : Lp X k pt c tk Q r M)
    (hst : X.env.Static M') (hc : M'.code = M.code) (hR : Rgx X k r') (r2 : r' .x2 = X.sp) :
    Lp X k pt c tk Q r' M' := by
  obtain ⟨F, hE, hX, -, hk, hAc, hP⟩ := h
  exact ⟨Fr.sw O C hf hhi F hl hst hc r2, Eqs.sw O hf hhi F hA.1 hl hE, Fx.sw O C hf (by omega) hX, hR, hk, hAc,
    Pt.sw O C hf hA hl hQ (by omega) hlo hP⟩

/-! ## `next_scalars (count - 2)` -/

/-- **The round's heap with its fresh blocks `bt`** in use besides the point's and the entry's, which all end at
most `τ + D`, the top at most `τ'`. -/
def HpR (X : Ctx) (Q : Word) (bt : List Hole) (τ' : Nat) (M : MachineState) : Prop :=
  ∃ h, AllocAt X.env.alloc M h (bt ++ X.pb Q :: X.live) ∧ (∀ b ∈ bt, b ∉ X.pb Q :: X.live) ∧
    (∀ b ∈ X.pb Q :: X.live, b.stop ≤ X.τ + X.D) ∧ h.list.hi ≤ τ'

/-- **`next_scalars (count - 2)` returned** (label 256): `Ok`, the tail at `0xb8` owning `bt`, the transcript at
`t2`; or `Err` without a panic, the heap as it was, the niche at `0xb8`, the error word's bound at `0xc0`. -/
def N256 (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ pt c tk Q c0 t1, Lp X k pt c tk Q r M ∧
    M.getMem (X.at_ 0x78) = (Model.limbs c).1 ∧ M.getMem (X.at_ 0x80) = (Model.limbs c).2 ∧
    M.getMem (X.at_ 0x70) = BitVec.ofNat 64 (X.tag k) ∧ X.e k = none ∧
    Model.TM.nextScalar.run tk = some (c0, t1) ∧ r .x8 = (Model.limbs c0).1 ∧ r .x9 = (Model.limbs c0).2 ∧
    r .x21 = 0xffffffffffffffff#64 ∧
    ((∃ tail t2 bt, (Model.TM.nextScalars X.cs2).run t1 = some (tail, t2) ∧
        HpR X Q bt (X.τ + X.D + collectP X.cs2) M ∧ Tr X t2 M ∧
        EVecAtH M (X.at_ 0xb8) (tail.map Model.limbs) bt) ∨
      ((Model.TM.nextScalars X.cs2).run t1 = none ∧ ¬ nextScalarsFail X.cs2 t1 ∧ Hp X Q M ∧
        M.getMem (X.at_ 0xb8) = 0xffffffffffffffff#64 ∧ (M.getMem (X.at_ 0xc0)).toNat < errVariants))

-- One executor run through `next_scalars`' heap contract, its nine precondition goals and both result arms.
set_option maxHeartbeats 800000 in
set_option rv_sym.heap true in
/-- **`next_scalars (count - 2)`** (labels 251 to 255): to `N256`, or its stop, `sumcheck`'s. -/
theorem nb_call {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {nN : Nat}
    (hNS : NextScalarsC X.env p L.nextScalars.idx nN) (hnN : 0x150 + nN ≤ need) {k : Nat}
    {Q : State rvIsa → Prop} {rest : List Frame} (hstop : Stop X p Q)
    (hN : ∀ R M, N256 X k R M → At X p i Q rest 512 R M)
    {R : Reg → Word} {M : MachineState} (h : N251 X k R M) : At X p i Q rest 502 R M := by
  obtain ⟨pt, c, tk, Qp, c0, t1, hLp, hH, T, h78, h80, h70, he, hns, h8, h9, h21⟩ := h
  have F := hLp.1
  obtain ⟨r18, r19, r20, r22, r24, r26, r27⟩ := id hLp.2.2.2.1
  obtain ⟨-, -, -, -, -, x28, -⟩ := id hLp.2.2.1
  have hcd : M.code = X.m.code := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW := O.win.after hcd
  have hroom := O.room'
  have hal := O.align
  have hsp := O.sp_toNat
  have hnr := O.room
  have hng := O.need_ge
  have hx2 : R .x2 = X.top + 0xfffffffffffffeb0#64 := F.2.2.1
  have hts : True → TranscSlotPre X.env (X.pb Qp :: X.live) X.bs X.sp (X.regs .x11) (X.at_ 0xb8) 24 t1 M :=
    fun _ => tslot O C F T (fun b hb => List.mem_cons_of_mem _ hb) (by omega) rfl
  have K : Unit → (Lp X k pt c tk Qp R M ∧ Hp X Qp M ∧ Tr X t1 M) := fun _ => ⟨hLp, hH, T⟩
  have hAc := hLp.2.2.2.2.2.1
  have hk := hLp.2.2.2.2.1
  have eb8 : X.top + 18446744073709551464#64 = X.at_ 0xb8 := at_lit X rfl
  have hc2 : (M.getMem (X.top + 18446744073709551320#64)).toNat = X.cs2 := by
    rw [at_lit X (o := 0x28) (k := 18446744073709551320) rfl, x28]
    obtain ⟨e, h2⟩ := cs2_eq F
    rw [e, BitVec.toNat_add]; unfold Ctx.count at *
    have := (X.regs .x14).isLt
    simp only [BitVec.toNat_ofNat]; omega
  clear hLp hH T
  unfold At
  rv_introT hx2
  rv_symTH hp stop [512] with [hL, hnN] using [hNS t1 X.bs (X.pb Qp :: X.live) [] (X.τ + X.D)]
  · exact (hts trivial).1
  · rw [r19]; exact (hts trivial).2.1.1
  · rw [r19]; exact (hts trivial).2.1.2.2.1
  · rw [r19]; exact (hts trivial).2.1.2.2.2
  · rw [r19]; exact (hts trivial).2.2.1
  · rw [r19]; exact (hts trivial).2.2.2.1
  · rw [eb8]; exact (hts trivial).2.2.2.2.2.2.1
  · rw [r19, eb8]; exact (hts trivial).2.2.2.2.2.2.2.2.1
  · rw [eb8]; exact (hts trivial).2.2.2.2.2.2.2.2.2
  · obtain ⟨-, ⟨g, hA, hhi⟩, -⟩ := K ()
    exact ⟨g, hA, by simp, hhi⟩
  · intro fr st r' m' ⟨h10, hs⟩ ha
    refine hstop fr st r' m' ⟨h10, ?_⟩ ha
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hs
    rw [hc2] at hs
    rcases hs with hr | hf
    · exact .inl fun hroom => hr (room_ns F (by omega) hroom)
    · exact .inr (nb_fail hAc hk he hns hf)
  · obtain ⟨h', live', hA', hr, hm⟩ := hret1_16
    rw [hc2] at hr hm
    obtain ⟨hLp, ⟨g, hA, hhi⟩, T⟩ := K ()
    have hold : ∀ b ∈ X.pb Qp :: X.live, b.stop ≤ X.τ + X.D := fun b hb =>
      (hA.1.2.2.1.stop_le_hi hb).trans hhi
    have hf : FrameW (SW X (X.pb Qp :: X.live) 0xb8 0xd0) M m1 := fun a ha => hret1_14 a fun hw => ha (by
      simp only [HeapW, MayWriteH, updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hw
      rcases hw with hw | hw | hw | hw
      · exact .inl (.inl hw)
      · rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [eb8, O.at_toNat (by decide)] at h1 h2
          simp only [GenF.Layouts.ResultVecE.byteSize] at h2
          exact .inr (.inl ⟨by omega, by omega⟩)
        · rw [r19] at h1 h2
          exact .inr (.inr (.inr ⟨h1, by simpa only [GenF.Layouts.Transcript.byteSize] using h2⟩))
      · exact .inl (.inr (.inr (.inl hw)))
      · exact .inl (.inr (.inr (.inr hw))))
    have hL1 := lp_sw O C hf (by decide) (by decide) hA (fun b hb => List.mem_cons_of_mem _ hb)
      (List.mem_cons_self ..) hLp hret1_15 hret1_17 (r' := Tactic.rf (r1 .x0) (r1 .x1)
        (X.top + 18446744073709551280#64) (r1 .x3) (r1 .x4) (r1 .x5) (r1 .x6) (r1 .x7) (R .x8) (R .x9) (r1 .x10)
        (r1 .x11) (r1 .x12) (r1 .x13) (r1 .x14) (r1 .x15) (r1 .x16) (r1 .x17) (R .x18) (R .x19) (R .x20) (R .x21)
        (R .x22) (R .x23) (R .x24) (R .x25) (R .x26) (R .x27) (r1 .x28) (r1 .x29) (r1 .x30) (r1 .x31))
      (by exact ⟨r18, r19, r20, r22, r24, r26, r27⟩) rfl
    have hsl : ∀ o, o < 0x150 → o + 8 ≤ 0xb8 → m1.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho h8 =>
      slot_sw' O C hf ho (.inl h8)
    apply hN
    refine ⟨pt, c, tk, Qp, c0, t1, hL1, (hsl _ (by decide) (by decide)).trans h78,
      (hsl _ (by decide) (by decide)).trans h80, (hsl _ (by decide) (by decide)).trans h70, he, hns, h8, h9, h21, ?_⟩
    rcases hns2 : (Model.TM.nextScalars X.cs2).run t1 with _ | ⟨tail, t2⟩ <;> rw [hns2] at hm
    · obtain ⟨hperm, ⟨-, htag⟩, hw, hnf⟩ := hm
      have hA1 := allocAt_perm hA' hperm
      refine .inr ⟨rfl, hnf, ⟨h', hA1, hi_le_of_stops hA1.1 (List.mem_cons_self ..) hold⟩, ?_, ?_⟩
      · rw [← eb8]; simpa only [GenF.Layouts.ResultVecE.tagOffset, GenF.Layouts.ResultVecE.Err.tag,
          BitVec.add_zero] using htag
      · rw [show X.at_ 0xc0 = X.top + 18446744073709551464#64 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.f0 by
          rw [eb8, Ctx.at_eq, Ctx.at_eq, BitVec.add_assoc]; rfl, hw]
        decide
    · obtain ⟨bufs, hperm, hfr, hEV, -, hT1, hq1⟩ := hm
      have hA1 := allocAt_perm hA' hperm
      refine .inl ⟨tail, t2, bufs, rfl, ⟨h', hA1, hfr, hold, hi_le_of_stops hA1.1
        (List.mem_append_right _ (List.mem_cons_self ..)) fun b hb => ?_⟩, ⟨by rw [← r19]; exact hT1,
          by rw [← r19, hq1, r19]; exact T.2⟩, by rw [← eb8]; exact hEV⟩
      by_cases hbl : b ∈ X.pb Qp :: X.live
      · have := hold b hbl; omega
      · exact hr.2 b (hperm.mem_iff.2 hb) hbl

/-! ## The head's allocation -/

/-- **The loop's registers kept through the round's tail and head**: `s3`, `s5`, `s6`, `s8`, `s10`, `s11`. -/
def Rgy (X : Ctx) (k : Nat) (r : Reg → Word) : Prop :=
  r .x19 = X.regs .x11 ∧ r .x21 = X.regs .x14 + 0xffffffffffffffff#64 ∧ r .x22 = allocA ∧ r .x24 = allocA + 8#64 ∧
    r .x26 = X.eqAt k ∧ r .x27 = BitVec.ofNat 64 k

/-- `Loop` with `Rgy`. -/
def Ly (X : Ctx) (k : Nat) (pt : List E) (c : E) (tk : Model.TState) (Q : Word) (r : Reg → Word)
    (M : MachineState) : Prop :=
  Fr X r M ∧ Eqs X M ∧ Fx X M ∧ Rgy X k r ∧ k < X.n ∧ Acc X k pt c tk ∧ Pt X k pt Q M

/-- **A buffer of `E`s** at `ptr` of capacity `cap` holding `xs`, owning `b` (`BufH`). -/
def TB (M : MachineState) (ptr : Word) (cap : Nat) (xs : List E) (b : List Hole) : Prop :=
  BufH ptr (16 * cap) b ∧ xs.length ≤ cap ∧ cap < 2 ^ 64 ∧ ptr.toNat + 16 * cap < 2 ^ 64 ∧
    ∀ j (h : j < xs.length), EAtH M (ptr + BitVec.ofNat 64 (16 * j)) (Model.limbs xs[j])

theorem evec_tb {M : MachineState} {a : Word} {xs : List E} {bs : List Hole}
    (h : EVecAtH M a (xs.map Model.limbs) bs) :
    ∃ cap, M.getMem a = BitVec.ofNat 64 cap ∧ M.getMem (a + 8#64) = M.getMem (a + 8#64) ∧
      M.getMem (a + 16#64) = BitVec.ofNat 64 xs.length ∧ TB M (M.getMem (a + 8#64)) cap xs bs := by
  obtain ⟨cap, ptr, buf, ebs, hc, hp, hl, hle, hlt, hpl, hbuf, hlen, hel, rfl⟩ := h
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, BitVec.add_zero,
    List.length_map, GenF.Layouts.E.byteSize] at hc hp hl hle hpl hbuf hlen
  have hfl : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun l hl' => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl'
    exact (hel j (by rw [List.length_map]; omega) hj).2
  rw [hfl, List.append_nil]
  refine ⟨cap, hc, rfl, hl, ?_⟩
  rw [hp]
  refine ⟨hbuf, hle, hlt, hpl, fun j hj => ?_⟩
  have := (hel j (by rw [List.length_map]; omega) (by omega)).1
  simpa [GenF.Layouts.E.byteSize] using this

theorem TB.keep {M M' : MachineState} {ptr : Word} {cap : Nat} {xs : List E} {b : List Hole} (h : TB M ptr cap xs b)
    (hk : ∀ d ∈ b, ∀ y : Word, d.addr ≤ y.toNat → y.toNat < d.addr + d.size → M'.getMem y = M.getMem y) :
    TB M' ptr cap xs b := by
  obtain ⟨hbuf, hle, hlt, hpl, hel⟩ := h
  refine ⟨hbuf, hle, hlt, hpl, fun j hj => ?_⟩
  rcases hbuf with ⟨h0, rfl⟩ | ⟨-, d, rfl, hda, hds⟩
  · omega
  have hal := le_alignSize (16 * cap)
  have hx : (ptr + BitVec.ofNat 64 (16 * j)).toNat = ptr.toNat + 16 * j := toNat_add_ofNat (by omega)
  exact EAtH.keep (fun y h1 h2 => hk d (List.mem_singleton_self _) y (by omega) (by omega)) (hel j hj) (by omega)

/-- **The round's state from the head's allocation on**: the tail `(cap, ptr, len)` in `s2`, `s7`, `s9`, owning
`bt`; the head's block of 32 bytes at `s4`, fresh; `count - 1` in `s5`; the transcript at `t2`. -/
def Nb (X : Ctx) (k : Nat) (pt : List E) (c : E) (tk : Model.TState) (Q : Word) (c0 : E) (t1 : Model.TState)
    (tail : List E) (t2 : Model.TState) (bt : List Hole) (cap : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Ly X k pt c tk Q r M ∧
    HpR X Q (⟨(r .x20).toNat, alignSize 32⟩ :: bt) (X.τ + X.D + collectP X.cs2 + 32) M ∧ Tr X t2 M ∧
    M.getMem (X.at_ 0x78) = (Model.limbs c).1 ∧ M.getMem (X.at_ 0x80) = (Model.limbs c).2 ∧
    M.getMem (X.at_ 0x70) = BitVec.ofNat 64 (X.tag k) ∧ X.e k = none ∧
    Model.TM.nextScalar.run tk = some (c0, t1) ∧ (Model.TM.nextScalars X.cs2).run t1 = some (tail, t2) ∧
    r .x8 = (Model.limbs c0).1 ∧ r .x9 = (Model.limbs c0).2 ∧ (r .x20).toNat % 8 = 0 ∧
    X.env.alloc.bottom ≤ (r .x20).toNat ∧ (r .x20).toNat + 32 ≤ X.env.alloc.top ∧
    r .x18 = BitVec.ofNat 64 cap ∧ r .x25 = BitVec.ofNat 64 tail.length ∧ TB M (r .x23) cap tail bt

/-- **The head allocated** (label 274). -/
def N274 (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ pt c tk Q c0 t1 tail t2 bt cap, Nb X k pt c tk Q c0 t1 tail t2 bt cap r M

theorem a32 : alignSize 32 = 32 := by decide

/-- **The peak covers the head and the concatenation** from the top after `next_scalars (count - 2)`. -/
theorem room_round {r : Reg → Word} {M : MachineState} (F : Fr X r M) (hn : X.n ≠ 0)
    (h : Room X.env.alloc X.τ (sumcheckP X.count X.n)) :
    Room X.env.alloc (X.τ + X.D + collectP X.cs2) (alignSize 32) ∧
      Room X.env.alloc (X.τ + X.D + collectP X.cs2 + 32) (allocP (16 * X.count)) := by
  obtain ⟨e, h2⟩ := cs2_eq F
  have hm := NextScalars.collectP_mono (j := X.cs2) (n := X.count - 1) (by omega)
    (by have := (X.regs .x14).isLt; unfold Ctx.count; omega)
  unfold Room sumcheckP Ctx.D at *
  simp only [hn, ↓reduceIte, GenF.Layouts.E.byteSize, Nat.reduceMul, a32] at h ⊢
  omega

theorem at_b8_8 (X : Ctx) : X.at_ 0xb8 + 8#64 = X.at_ 0xc0 := by unfold Ctx.at_; rw [BitVec.add_assoc]; rfl
theorem at_b8_16 (X : Ctx) : X.at_ 0xb8 + 16#64 = X.at_ 0xc8 := by unfold Ctx.at_; rw [BitVec.add_assoc]; rfl

set_option rv_sym.heap true in
/-- **`next_scalars`' result and the head** (labels 256 to 273, 535, 536): `Err` to `Er`; else 32 bytes by
`allocate_first_fit` (`halt` without room), `used` raised, `count - 1` to `s5`, to `N274`. -/
theorem nb_alloc {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m)
    (hF : AffSpecT X.env p L.allocateFirstFit.idx) (hH : HaltH X.env p L.halt.idx) {k : Nat}
    {Q : State rvIsa → Prop} {rest : List Frame} (hstop : Stop X p Q)
    (hE : ∀ R M, Er X R M → At X p i Q rest 994 R M) (hN : ∀ R M, N274 X k R M → At X p i Q rest 548 R M)
    {R : Reg → Word} {M : MachineState} (h : N256 X k R M) : At X p i Q rest 512 R M := by
  obtain ⟨pt, c, tk, Qp, c0, t1, hLp, h78, h80, h70, he, hns, h8, h9, h21, hres⟩ := h
  have F := hLp.1
  obtain ⟨r18, r19, r20, r22, r24, r26, r27⟩ := id hLp.2.2.2.1
  obtain ⟨x0, -, -, -, -, -, -, -, -, x68⟩ := id hLp.2.2.1
  obtain ⟨p60, p90, p88, -, -, hin, hnl⟩ := id hLp.2.2.2.2.2.2
  have hAc := hLp.2.2.2.2.2.1
  have hk := hLp.2.2.2.2.1
  have hcd : M.code = X.m.code := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW := O.win.after hcd
  have hroom := O.room'
  have hal := O.align
  have hsp := O.sp_toNat
  have hae := O.alloc
  have hAd : allocA.toNat = X.env.alloc.heap := by rw [hae]; rfl
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  have hwf := O.win.winFacts
  unfold WinFacts at hwf
  have hx2 : R .x2 = X.top + 0xfffffffffffffeb0#64 := F.2.2.1
  have eb8 : X.top + 18446744073709551464#64 = X.at_ 0xb8 := at_lit X rfl
  unfold At
  rcases hres with ⟨tail, t2, bt, hns2, ⟨g, hA, hfr, hold, hhi⟩, T, hEV⟩ | ⟨hns2, hnf, hHp, hb8, hc0⟩
  swap
  · -- `Err`: to `Er`
    have hRr : R .x2 = X.top + 0xfffffffffffffeb0#64 ∧ R .x21 = 0xffffffffffffffff#64 := ⟨hx2, h21⟩
    rv_introT hRr
    rv_symTH hp stop [994]
    · exact hE _ _ ⟨Fr.loc O F (FrameW.refl _ M) rfl rfl, ⟨Qp, hHp, p88, p90, hin, hnl⟩, x0, r22, r24,
        nb_none hAc hk he hns hns2, nb_notFail hAc hk he hns hns2 hnf,
        by rw [at_lit X (o := 0xc0) (k := 18446744073709551472) rfl]; exact hc0⟩
    · exact absurd (by rw [eb8]; exact hb8) hc
  · obtain ⟨cap, hcap, -, hlen, hTB⟩ := evec_tb hEV
    rw [at_b8_8] at hTB
    rw [at_b8_16] at hlen
    have hcl := hTB.2.2.1
    have hcap' : M.getMem (X.top + 18446744073709551464#64) ≠ 0xffffffffffffffff#64 := by
      rw [eb8, hcap]; intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl] at this
      have := hTB.2.2.2.1; simp at *; omega
    have hs := hF.site hae (g := g) (lv := bt ++ X.pb Qp :: X.live) (τ := g.list.hi) le_rfl hAd
    have hAS : AllocAtS X.env M g (bt ++ X.pb Qp :: X.live) := ⟨hA⟩
    have hRr : R .x2 = X.top + 0xfffffffffffffeb0#64 ∧ R .x21 = 0xffffffffffffffff#64 ∧ R .x22 = allocA ∧
        R .x24 = allocA + 8#64 := ⟨hx2, h21, r22, r24⟩
    have hn : X.n ≠ 0 := by omega
    have ec0 : X.top + 18446744073709551472#64 = X.at_ 0xc0 := at_lit X rfl
    have ec8 : X.top + 18446744073709551480#64 = X.at_ 0xc8 := at_lit X rfl
    have e68 : X.top + 18446744073709551384#64 = X.at_ 0x68 := at_lit X rfl
    have tb8 := O.at_toNat (o := 0xb8) (by decide)
    have tc0 := O.at_toNat (o := 0xc0) (by decide)
    have tc8 := O.at_toNat (o := 0xc8) (by decide)
    rv_introT hRr
    rv_symTH hp stop [994, 548] with [hL] using [hs, hH]
    · exact absurd hc hcap'
    · intro fr st r' m' h2 hacc
      refine hstop fr st r' m' ⟨h2, .inl fun hr => ?_⟩ hacc
      rw [eb8] at hret1_16
      rw [ec0] at hc
      have hgn := AffErr.of_eq hret1_16 (w := X.at_ 0xc0) (by omega) hc
      exact galloc_none_not_room hA.1 hhi (by decide) hgn (room_round F hn hr).1
    · rw [eb8] at hret1_14 hret1_16
      rw [ec0] at hc
      rw [ec8, eb8, e68]
      obtain ⟨q, g', hNw⟩ := AffNew.of_ne hret1_16 (w := X.at_ 0xc0) (by omega) hc
      have hq := hNw.ptr (X.at_ 0xb8) rfl
      have hD := hNw.done (X.at_ 0xc8) (by omega)
      have hlo := hD.lo
      have hhi' := hD.hi
      have h8' := hD.al8
      have htop := hD.top
      have hfr' := hD.fresh
      have e32 : (32#64 : Word).toNat = 32 := rfl
      have e8 : (8#64 : Word).toNat = 8 := rfl
      simp only [e32, e8, a32] at hlo hhi' h8' htop hfr' hD
      have hAm := hD.mem
      have hstA : StepW X.env (bt ++ X.pb Qp :: X.live) X.sp allocA :=
        StepW.static (by rw [hAd]) (by rw [hAd]; omega)
      have hf0 : FrameW (fun y => StepW X.env (bt ++ X.pb Qp :: X.live) X.sp y ∨
          (X.sp.toNat + 0xb8 ≤ y.toNat ∧ y.toNat < X.sp.toNat + 0xd0)) M
          (m1.setMem allocA (m1.getMem allocA + m1.getMem (X.at_ 0xc8))) := fun y hy => by
        simp only [not_or] at hy
        rw [MachineState.getMem_setMem_ne (fun e => hy.1 (by rw [e]; exact hstA))]
        refine hret1_14 y ?_
        rintro (h | rfl | rfl | rfl)
        · exact hy.1 h
        · exact hy.2 ⟨by omega, by omega⟩
        · rw [show X.at_ 0xb8 + 8 = X.at_ 0xc0 from at_b8_8 X] at hy; exact hy.2 ⟨by omega, by omega⟩
        · rw [show X.at_ 0xb8 + 16 = X.at_ 0xc8 from at_b8_16 X] at hy; exact hy.2 ⟨by omega, by omega⟩
      have hf : FrameW (SW X (bt ++ X.pb Qp :: X.live) 0xb8 0xd0) M
          (m1.setMem allocA (m1.getMem allocA + m1.getMem (X.at_ 0xc8))) :=
        hf0.mono fun y h => h.elim .inl fun h => .inr (.inl h)
      have hl : ∀ b ∈ X.live, b ∈ bt ++ X.pb Qp :: X.live := fun b hb =>
        List.mem_append_right _ (List.mem_cons_of_mem _ hb)
      have hsl : ∀ o, o < 0x150 → o + 8 ≤ 0xb8 → (m1.setMem allocA (m1.getMem allocA +
          m1.getMem (X.at_ 0xc8))).getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho h8 =>
        slot_sw' O C hf ho (.inl h8)
      have hst' : X.env.Static (m1.setMem allocA (m1.getMem allocA + m1.getMem (X.at_ 0xc8))) :=
        X.env.static_frameW hSt hf fun a ha => sw_static O C ha
      have hm68 : m1.getMem (X.at_ 0x68) = M.getMem (X.at_ 0x68) :=
        hret1_14 _ fun h => by
          rcases h with h | h | h | h
          · exact slot_stepW O (by decide) h
          · exact at_ne O (by decide) (by decide) (by decide) h
          · rw [show X.at_ 0xb8 + 8 = X.at_ 0xc0 from at_b8_8 X] at h
            exact at_ne O (by decide) (by decide) (by decide) h
          · rw [show X.at_ 0xb8 + 16 = X.at_ 0xc8 from at_b8_16 X] at h
            exact at_ne O (by decide) (by decide) (by decide) h
      obtain ⟨F', hE', hX', -, -, -, hP'⟩ := hLp
      apply hN
      refine ⟨pt, c, tk, Qp, c0, t1, tail, t2, bt, cap, ⟨Fr.sw O C hf (by decide) F hl hst'
        (by simp only [MachineState.code_setMem]; exact hret1_17) rfl, Eqs.sw O hf (by decide) F hA.1 hl hE',
        Fx.sw O C hf (by decide) hX', ⟨r19, by simp only [Tactic.rf]; rw [hm68, x68], rfl, rfl, r26, r27⟩, hk, hAc,
        Pt.sw O C hf hA hl (List.mem_append_right _ (List.mem_cons_self ..)) (by omega) (by decide) hP'⟩,
        ⟨g', by simp only [Tactic.rf]; rw [hq]; exact hAm, ?_, hold, by omega⟩, Tr.keepU C T hf0 fun y h => h.elim
          (fun h => h.heapW (fun b hb _ => hl b hb) (by rw [F.2.1]; unfold Ctx.sp at hsp ⊢; omega))
          (fun h => loc_wrU O F (by unfold Loc; omega)),
        (hsl _ (by decide) (by decide)).trans h78, (hsl _ (by decide) (by decide)).trans h80,
        (hsl _ (by decide) (by decide)).trans h70, he, hns, hns2, h8, h9, by simp only [Tactic.rf]; rw [hq]; exact h8',
        by simp only [Tactic.rf]; rw [hq]; exact hlo, by simp only [Tactic.rf]; rw [hq]; exact hhi',
        by simp only [Tactic.rf]; exact hcap, by simp only [Tactic.rf]; exact hlen, ?_⟩
      · intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · simp only [Tactic.rf]; rw [hq]; exact fun h => hfr' (List.mem_append_right _ h)
        · exact hfr b hb
      · simp only [Tactic.rf]; rw [ec0]
        exact hTB.keep fun d hd y h1 h2 => blk_sw' O C hf hA.1 hl (List.mem_append_left _ hd)
          (fun h => hfr d hd (List.mem_cons_of_mem _ h)) h1 h2

/-- **The `None` round's tail and head** (labels 251 to 273): from `N251`, `Er`, the stops, or `N274`. -/
theorem nb_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {nN : Nat}
    (hNS : NextScalarsC X.env p L.nextScalars.idx nN) (hnN : 0x150 + nN ≤ need)
    (hF : AffSpecT X.env p L.allocateFirstFit.idx) (hH : HaltH X.env p L.halt.idx) {k : Nat}
    {Q : State rvIsa → Prop} {rest : List Frame} (hstop : Stop X p Q)
    (hE : ∀ R M, Er X R M → At X p i Q rest 994 R M) (hN : ∀ R M, N274 X k R M → At X p i Q rest 548 R M)
    {R : Reg → Word} {M : MachineState} (h : N251 X k R M) : At X p i Q rest 502 R M :=
  nb_call hp hL O C hNS hnN hstop (fun _ _ => nb_alloc hp hL O C hF hH hstop hE hN) h

end Rv64mc.ProofF.Transcript.Sumcheck
