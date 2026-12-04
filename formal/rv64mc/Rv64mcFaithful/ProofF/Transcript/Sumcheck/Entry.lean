/-
  Rv64mcFaithful.ProofF.Transcript.Sumcheck.Entry

  **`sumcheck`'s entry** (part 1, labels 0 to 68, 467 to 470, 535, 536): the prologue's thirteen saves, the claim
  at `0x78`, `0x80` and the slot at `0x0` (`Pro` at label 17); with no round, the empty point's header
  `(0, 8, 0)` to `ok_exit`; else the point's buffer of `16 n` bytes (the inlined `GlobalAlloc::alloc`:
  `allocate_first_fit` through its site contract `AffSpecT.site`, `halt` on `Err`, where there is no `Room` for the
  peak, `used` raised), the frame's fixed words, the loop's registers, to `Rd 0` at label 72.

  ## Main definitions

  * `Pro`: the internal cut at label 17
  * `proMem`: the memory at label 17
  * `Stop`: the contract's stop, as every part takes it

  ## Main results

  * `pro_of`, `pro_ok`, `branch_ok`, `alloc_ok`, `entry_ok`
-/

import Rv64mcFaithful.ProofF.Transcript.Sumcheck.Frame

namespace Rv64mc.ProofF.Transcript.Sumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Transcript.NextScalars (Cx savesMem savesMem_saves savesMem_frame)
open Rv64mc.GenF.Verifier.Transcript.Sumcheck (Link tmpl)
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Auto (AllocAtS AllocNew AffNew AffErr)
open Rv64mc.ProofF.Runtime.FromElemOpt (keepA_of_unw heapW_of_blk Unwritten unwritten_of)
open LeanVM.Parameters (E)

variable {X : Ctx} {need : Nat}

/-! ## The prologue -/

/-- **The memory at label 17**: the thirteen saves, the claim's limbs at `0x80`, `0x78`, the slot at `0x0`. -/
abbrev proMem (X : Ctx) : MachineState :=
  (((savesMem X.m (X.regs .x1) X.top X.regs).setMem (X.top + 18446744073709551408#64) (X.regs .x13)).setMem
    (X.top + 18446744073709551400#64) (X.regs .x12)).setMem (X.top + 18446744073709551280#64) (X.regs .x10)

/-- **After the prologue** (label 17): the arguments, the frame, the entry's allocator `g`, the transcript at the
entry's state, the equalities, the slot at `0x0`, the claim at `0x78`, `0x80`. -/
def Pro (X : Ctx) (g : LHeap) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x10 = X.regs .x10 ∧ R .x11 = X.regs .x11 ∧ R .x14 = X.regs .x14 ∧ R .x15 = X.regs .x15 ∧
    R .x16 = X.regs .x16 ∧ Fr X R M ∧ AllocAt X.env.alloc M g X.live ∧ Tr X X.t M ∧ Eqs X M ∧
    M.getMem (X.at_ 0) = X.regs .x10 ∧ M.getMem (X.at_ 0x78) = (Model.limbs X.claim).1 ∧
    M.getMem (X.at_ 0x80) = (Model.limbs X.claim).2

/-- **What the prologue keeps and stores**. -/
theorem pro_of (O : X.Ok need) (hP : Pre X.env X.t X.bs X.claim X.eqs X.live [] X.τ X.regs X.m) {g : LHeap}
    (hA : AllocAt X.env.alloc X.m g X.live) (h2 : X.regs .x2 = X.top) (hst : X.env.Static X.m) {R : Reg → Word}
    (r2 : R .x2 = X.sp) :
    Fr X R (proMem X) ∧ AllocAt X.env.alloc (proMem X) g X.live ∧ Tr X X.t (proMem X) ∧ Eqs X (proMem X) ∧
      (proMem X).getMem (X.at_ 0) = X.regs .x10 ∧ (proMem X).getMem (X.at_ 0x78) = (Model.limbs X.claim).1 ∧
      (proMem X).getMem (X.at_ 0x80) = (Model.limbs X.claim).2 := by
  have hroom := O.room'
  have e80 : (X.top + 18446744073709551408#64).toNat = X.top.toNat - 208 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have e78 : (X.top + 18446744073709551400#64).toNat = X.top.toNat - 216 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have e0 : (X.top + 18446744073709551280#64).toNat = X.top.toNat - 336 := by
    rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  have hk : FrameW (StackW X.env X.top fun _ => False) X.m (proMem X) :=
    (((savesMem_frame (by omega)).setMem (.inl ⟨by omega, by omega⟩)).setMem (.inl ⟨by omega, by omega⟩)).setMem
      (.inl ⟨by omega, by omega⟩)
  have hw := O.win.winFacts
  unfold WinFacts at hw
  have C := NextScalars.cx_of O.win (by omega) O.align h2 hA.1 (slotPre_shrink hP.2.1)
  have hT := hP.2.1.2.1.1
  have hAst := C.ast
  have hQs := C.qs
  have hQ8 := C.q8
  have hsv : ∀ o, o < 0x150 → (X.at_ o).toNat = X.top.toNat - 0x150 + o := fun o ho => O.at_toNat ho
  have hs0 := hsv 0 (by omega)
  have hs78 := hsv 0x78 (by omega)
  have hs80 := hsv 0x80 (by omega)
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ :=
    savesMem_saves (m := X.m) (ret := X.regs .x1) (top := X.top) (regs := X.regs)
  have hsave : ∀ o, 0xe8 ≤ o → o < 0x150 → (proMem X).getMem (X.at_ o) =
      (savesMem X.m (X.regs .x1) X.top X.regs).getMem (X.at_ o) := fun o h1 h2' => by
    dsimp only [proMem]
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hsv _ h2', e0]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hsv _ h2', e78]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hsv _ h2', e80]; omega))]
  have hFW : FrameW X.Wr X.m (proMem X) := hk.mono fun a ha => by
    rcases ha with ⟨h1, h2'⟩ | h
    · exact HeapW.stack h1 (by rw [h2]; exact h2')
    · exact h.elim
  have hcode : (proMem X).code = X.m.code := by
    simp only [proMem, savesMem, MachineState.code_setMem]
  have hpa : proofAddr (proMem X) (X.regs .x11) = X.q := hk _ fun h => by
    rcases h with ⟨h1, h2'⟩ | h
    · have hAn := hT.nowrap
      simp only [GenF.Layouts.Transcript.byteSize] at hAn
      simp only [GenF.Layouts.Transcript.proof] at h1 h2'
      rw [toNat_add_ofNat (by omega)] at h1 h2'
      omega
    · exact h
  have hEq : Eqs X X.m := fun j hj => hP.2.2.2.2.2.2.2.2 j hj
  have hU := eqsU hP hA.1
  refine ⟨⟨hP, h2, r2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hFW,
    X.env.static_frameW hst hk fun a ha => ha.elim (fun h => by have := h.1; omega) fun h => h.elim, hcode⟩,
    Auto.allocAt_frame hA hk fun a ha => by
      rcases ha with ⟨h1, h2'⟩ | h
      · exact Auto.keepA_out hA.1 (by omega)
      · exact h.elim, ⟨?_, hpa⟩, ?_, ?_, ?_, ?_⟩
  · exact (hsave 0x148 (by omega) (by omega)).trans (by simpa only [Ctx.at_eq, BitVec.reduceAdd] using s1)
  · exact (hsave 0x140 (by omega) (by omega)).trans (by simpa only [Ctx.at_eq, BitVec.reduceAdd] using s2)
  · exact (hsave 0x138 (by omega) (by omega)).trans (by simpa only [Ctx.at_eq, BitVec.reduceAdd] using s3)
  · exact (hsave 0x130 (by omega) (by omega)).trans (by simpa only [Ctx.at_eq, BitVec.reduceAdd] using s4)
  · exact (hsave 0x128 (by omega) (by omega)).trans (by simpa only [Ctx.at_eq, BitVec.reduceAdd] using s5)
  · exact (hsave 0x120 (by omega) (by omega)).trans (by simpa only [Ctx.at_eq, BitVec.reduceAdd] using s6)
  · exact (hsave 0x118 (by omega) (by omega)).trans (by simpa only [Ctx.at_eq, BitVec.reduceAdd] using s7)
  · exact (hsave 0x110 (by omega) (by omega)).trans (by simpa only [Ctx.at_eq, BitVec.reduceAdd] using s8)
  · exact (hsave 0x108 (by omega) (by omega)).trans (by simpa only [Ctx.at_eq, BitVec.reduceAdd] using s9)
  · exact (hsave 0x100 (by omega) (by omega)).trans (by simpa only [Ctx.at_eq, BitVec.reduceAdd] using s10)
  · exact (hsave 0xf8 (by omega) (by omega)).trans (by simpa only [Ctx.at_eq, BitVec.reduceAdd] using s11)
  · exact (hsave 0xf0 (by omega) (by omega)).trans (by simpa only [Ctx.at_eq, BitVec.reduceAdd] using s12)
  · exact (hsave 0xe8 (by omega) (by omega)).trans (by simpa only [Ctx.at_eq, BitVec.reduceAdd] using s13)
  · refine hT.keep hk (fun x h1 h2' h => ?_) (fun x h1 h2' h => ?_) fun b hb x h1 h2' h => ?_
    · rcases h with ⟨h3, h4⟩ | h
      · simp only [GenF.Layouts.Transcript.byteSize] at h2'; omega
      · exact h
    · rcases h with ⟨h3, h4⟩ | h
      · rw [show proofAddr X.m (X.regs .x11) = X.m.getMem (X.regs .x11 + 328#64) from rfl] at h1 h2'
        simp only [GenF.Layouts.Proof.byteSize] at h2'
        omega
      · exact h
    · rcases h with ⟨h3, h4⟩ | h
      · have := hT.proof.heap b hb; unfold InHeapB at this; omega
      · exact h
  · exact eqs_keep hP (fun y h1 h2' => hk y fun h => hU y h1 h2' (h.elim (fun h => HeapW.stack h.1 (by
      rw [h2]; exact h.2)) fun h => h.elim)) hEq
  · rw [Ctx.at_eq]; simp only [BitVec.reduceAdd]
    rw [MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hs78, e0]; omega)), Ctx.at_eq]
    simp only [BitVec.reduceAdd]
    rw [MachineState.getMem_setMem_eq, hP.2.2.1]
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hs80, e0]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [hs80, e78]; omega)), Ctx.at_eq]
    simp only [BitVec.reduceAdd]
    rw [MachineState.getMem_setMem_eq, hP.2.2.2.1]

set_option rv_sym.heap true in
/-- **The prologue** (labels 0 to 16): the thirteen saves, the claim and the slot stored, to `Pro`. -/
theorem pro_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (O : X.Ok need)
    (hP : Pre X.env X.t X.bs X.claim X.eqs X.live [] X.τ X.regs X.m) {g : LHeap}
    (hA : AllocAt X.env.alloc X.m g X.live) (h2 : X.regs .x2 = X.top) (hst : X.env.Static X.m)
    {Q : State rvIsa → Prop} {rest : List Frame}
    (hpro : ∀ R M, Pro X g R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 34, X.regs .x1, X.top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, X.regs .x1, X.top⟩ :: rest, X.regs, X.m⟩ := by
  have hW := O.win
  have hroom := O.room'
  have hal := O.align
  have h2' := h2
  rv_introT h2
  rv_symTH hp stop [34]
  obtain ⟨F, hA', T, hE, h0, h78, h80⟩ := pro_of O hP hA h2' hst (R := Tactic.rf (X.regs .x0) (X.regs .x1)
    (X.top + 18446744073709551280#64) (X.regs .x3) (X.regs .x4) (X.regs .x5) (X.regs .x6) (X.regs .x7) (X.regs .x8)
    (X.regs .x9) (X.regs .x10) (X.regs .x11) (X.regs .x12) (X.regs .x13) (X.regs .x14) (X.regs .x15) (X.regs .x16)
    (X.regs .x17) (X.regs .x18) (X.regs .x19) (X.regs .x20) (X.regs .x21) (X.regs .x22) (X.regs .x23) (X.regs .x24)
    (X.regs .x25) (X.regs .x26) (X.regs .x27) (X.regs .x28) (X.regs .x29) (X.regs .x30) (X.regs .x31)) rfl
  exact hpro _ _ ⟨rfl, rfl, rfl, rfl, rfl, F, hA', T, hE, h0, h78, h80⟩

/-- **A store to a local word** at offset `o` keeps the frame's local frame. -/
theorem loc_setMem (O : X.Ok need) {M M' : MachineState} (hf : FrameW (Loc X) M M') {o : Nat} (ho : o < 0xe8)
    (v : Word) : FrameW (Loc X) M (M'.setMem (X.at_ o) v) :=
  hf.setMem (loc_at O ho)

set_option rv_sym.heap true in
/-- **No round** (labels 17, 467 to 470): the empty point's header `(0, 8, 0)`, to `ok_exit`; else on to label 18
with `Pro`. -/
theorem branch_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (O : X.Ok need)
    (C : Cx X.env X.live X.bs X.top X.regs X.m) (U : Unwritten X.env X.live X.regs X.m (X.regs .x10) 40)
    {g : LHeap} {Q : State rvIsa → Prop} {rest : List Frame}
    (hk : ∀ R M, RetS X R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1026, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    (h18 : ∀ R M, Pro X g R M → X.n ≠ 0 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 36, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hR : Pro X g R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 34, X.regs .x1, X.top⟩ :: rest, R, M⟩ := by
  have hR' := hR
  obtain ⟨-, -, -, -, r16, F, hA, T, hE, h0, h78, h80⟩ := hR
  have hx := Fr.x16 F
  have hcd : M.code = X.m.code := by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := F; exact h
  have hW := O.win.after hcd
  have hroom := O.room'
  have hal := O.align
  have hx2 : R .x2 = X.top + 0xfffffffffffffeb0#64 := F.2.2.1
  rv_introT hx2
  rv_symTH hp stop [942, 36]
  · -- no round
    have hn : X.n = 0 := by
      rw [← hx, ← r16, ‹R .x16 = 0#64›]; rfl
    have he : X.eqs = [] := List.eq_nil_of_length_eq_zero hn
    rw [at_lit X (o := 0x88) (k := 18446744073709551416) rfl, at_lit X (o := 0x90) (k := 18446744073709551424) rfl,
      at_lit X (o := 0x98) (k := 18446744073709551432) rfl]
    have hf : FrameW (Loc X) M (((M.setMem (X.at_ 0x88) 0#64).setMem (X.at_ 0x90) 8#64).setMem (X.at_ 0x98) 0#64) :=
      loc_setMem O (loc_setMem O (loc_setMem O (FrameW.refl _ M) (by omega) _) (by omega) _) (by omega) _
    have hne : ∀ o, o < 0x150 → o ≠ 0x88 → o ≠ 0x90 → o ≠ 0x98 →
        (((M.setMem (X.at_ 0x88) 0#64).setMem (X.at_ 0x90) 8#64).setMem (X.at_ 0x98) 0#64).getMem (X.at_ o) =
          M.getMem (X.at_ o) := fun o ho h1 h2 h3 => by
      rw [MachineState.getMem_setMem_ne (at_ne O ho (by omega) h3),
        MachineState.getMem_setMem_ne (at_ne O ho (by omega) h2),
        MachineState.getMem_setMem_ne (at_ne O ho (by omega) h1)]
    refine ok_exit hp O C U hk (Fr.loc O F hf (by simp only [MachineState.code_setMem]) rfl)
      ((hne 0 (by omega) (by omega) (by omega) (by omega)).trans h0) (pt := []) (c := X.claim) (t' := X.t)
      (cap := 0) (ptr := 8#64) (bufs := []) (by unfold Ctx.count; rw [he]; rfl) ?_ ?_ ?_
      ((hne 0x78 (by omega) (by omega) (by omega) (by omega)).trans h78)
      ((hne 0x80 (by omega) (by omega) (by omega) (by omega)).trans h80) le_rfl (by norm_num) (by decide)
      (.inl ⟨rfl, rfl⟩) (fun k hk => absurd hk (by simp)) (allocAt_loc O hA hf) (by simp) (by simp)
      (Tr.loc O C T hf)
    · rw [MachineState.getMem_setMem_ne (at_ne O (by omega) (by omega) (by omega)),
        MachineState.getMem_setMem_ne (at_ne O (by omega) (by omega) (by omega)), MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_ne (at_ne O (by omega) (by omega) (by omega)), MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_eq]; rfl
  · obtain ⟨r10, r11, r14, r15, -, -⟩ := hR'
    refine h18 _ _ ⟨r10, r11, r14, r15, r16, Fr.loc O F (FrameW.refl _ M) rfl rfl, hA, T, hE, h0, h78, h80⟩
      fun hn => hc (by rw [r16]; exact BitVec.eq_of_toNat_eq (by rw [hx, hn]; rfl))

/-- **The entry's stop**: `a0 = 2`, without `Room` for the peak or at `absorb`'s panic. -/
abbrev Stop (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) : Prop :=
  ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room X.env.alloc X.τ (sumcheckP X.count X.n) ∨
    sumcheckFail X.count X.eqs ([], X.claim) X.t) → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩

set_option rv_sym.heap true in
/-- **The point's buffer** (labels 18 to 68): `16 n` bytes allocated (the stop where there is no room), the frame's
fixed words, the loop's registers, to `Rd 0`. -/
theorem alloc_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hLk : LinkOk L) (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m)
    (hF : AffSpecT X.env p L.allocateFirstFit.idx) (hH : HaltH X.env p L.halt.idx) {g : LHeap}
    (hτ : g.list.hi ≤ X.τ) {Q : State rvIsa → Prop} {rest : List Frame} (hstop : Stop X p Q)
    (hrd : ∀ R M, Rd X 0 R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 144, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hR : Pro X g R M) (hn : X.n ≠ 0) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 36, X.regs .x1, X.top⟩ :: rest, R, M⟩ := by
  obtain ⟨r10, r11, r14, r15, r16, F, hA, T, hE, h0, h78, h80⟩ := hR
  have hx := Fr.x16 F
  have hcd : M.code = X.m.code := by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := F; exact h
  have hW := O.win.after hcd
  have hroom := O.room'
  have hal := O.align
  have hsp := O.sp_toNat
  have hnl := F.n_lt
  have hae := O.alloc
  have hA8 : L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo = allocA := hL.d_ALLOCATOR.trans hLk
  have hAd : (L.d_ALLOCATOR.hi + L.d_ALLOCATOR.lo).toNat = X.env.alloc.heap := by rw [hA8, hae]; rfl
  have hs := hF.site hae (g := g) (lv := X.live) (τ := g.list.hi) le_rfl hAd
  have hAS : AllocAtS X.env M g X.live := ⟨hA⟩
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  have hwf := O.win.winFacts
  unfold WinFacts at hwf
  have hx2 : R .x2 = X.top + 0xfffffffffffffeb0#64 := F.2.2.1
  have e16 : (R .x16).toNat = X.n := by rw [r16, hx]
  have hshl : (R .x16 <<< 4).toNat = 16 * X.n := by
    rw [BitVec.toNat_shiftLeft, e16, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have hSt : X.env.Static M := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := F; exact h
  rv_introT hx2
  rv_symTH hp stop [144] with [hL] using [hs, hH]
  -- the size's bound at the call
  · rw [hshl, show (8#64 : Word).toNat = 8 from rfl]; omega
  -- `Err`: no room
  · intro fr st r' m' h2 hacc
    refine hstop fr st r' m' ⟨h2, .inl fun hr => ?_⟩ hacc
    simp only [at_lit X (o := 0xb8) (k := 18446744073709551464) rfl,
      at_lit X (o := 0xc0) (k := 18446744073709551472) rfl] at hret1_16 hc
    have hgn := AffErr.of_eq hret1_16 (w := X.at_ 0xc0) (by rw [O.at_toNat (by omega), O.at_toNat (by omega)]) hc
    rw [hshl] at hgn
    refine galloc_none_not_room hA.1 hτ (by decide) hgn ?_
    unfold Room sumcheckP allocP at *
    simp only [hn, ↓reduceIte, GenF.Layouts.E.byteSize] at hr
    simp only [show 16 * X.n ≠ 0 by omega, ↓reduceIte] at hr
    omega
  -- the buffer: `Rd 0`
  · simp only [at_lit X (o := 0x88) (k := 18446744073709551416) rfl,
      at_lit X (o := 0x60) (k := 18446744073709551376) rfl, at_lit X (o := 0x90) (k := 18446744073709551424) rfl,
      at_lit X (o := 0x98) (k := 18446744073709551432) rfl, at_lit X (o := 0x58) (k := 18446744073709551368) rfl,
      at_lit X (o := 0x28) (k := 18446744073709551320) rfl, at_lit X (o := 0x20) (k := 18446744073709551312) rfl,
      at_lit X (o := 0x18) (k := 18446744073709551304) rfl, at_lit X (o := 0x10) (k := 18446744073709551296) rfl,
      at_lit X (o := 0x8) (k := 18446744073709551288) rfl, at_lit X (o := 0x38) (k := 18446744073709551336) rfl,
      at_lit X (o := 0x30) (k := 18446744073709551328) rfl, at_lit X (o := 0x68) (k := 18446744073709551384) rfl,
      at_lit X (o := 0xb8) (k := 18446744073709551464) rfl, at_lit X (o := 0xc0) (k := 18446744073709551472) rfl,
      at_lit X (o := 0xc8) (k := 18446744073709551480) rfl] at *
    rw [hA8] at *
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 (w := X.at_ 0xc0)
      (by rw [O.at_toNat (by omega), O.at_toNat (by omega)]) hc
    rw [hshl] at hN
    have hq := hN.ptr (X.at_ 0xb8) rfl
    have hD := hN.done (X.at_ 0xc8) (by rw [O.at_toNat (by omega), O.at_toNat (by omega)])
    have hlo := hD.lo
    have hhi := hD.hi
    have h8 := hD.al8
    have hal16 := le_alignSize (16 * X.n)
    have hAd' : allocA.toNat = X.env.alloc.heap := by rw [hae]; rfl
    have hstk : ∀ o, o < 0x150 → ((X.at_ o).toNat < X.env.alloc.heap ∨
        X.env.alloc.heap + X.env.alloc.statSize ≤ (X.at_ o).toNat) ∧
        ((X.at_ o).toNat < X.env.alloc.bottom ∨ X.env.alloc.top ≤ (X.at_ o).toNat) := fun o ho => by
      rw [O.at_toNat ho]; omega
    have hsum : R .x16 <<< 4 + R .x16 <<< 3 = BitVec.ofNat 64 (24 * X.n) := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, hshl, BitVec.toNat_shiftLeft, e16, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; omega)
    have hend : R .x15 + (R .x16 <<< 4 + R .x16 <<< 3) = X.eqAt X.n := by
      unfold Ctx.eqAt; rw [r15, hsum]
    have h16 : R .x16 = BitVec.ofNat 64 X.n := r16.trans F.1.2.2.2.2.2.1
    set Qw := m1.getMem (X.at_ 0xb8) with hQw
    have hD5 := ((((hD.under (s' := X.at_ 0x88) (w := R .x16) (hstk _ (by omega)).1 (hstk _ (by omega)).2).under
      (s' := X.at_ 0x60) (w := Qw) (hstk _ (by omega)).1 (hstk _ (by omega)).2).under (s' := X.at_ 0x90) (w := Qw)
      (hstk _ (by omega)).1 (hstk _ (by omega)).2).under (s' := X.at_ 0x98) (w := 0#64) (hstk _ (by omega)).1
      (hstk _ (by omega)).2).under (s' := X.at_ 0x58) (w := R .x15 + (R .x16 <<< 4 + R .x16 <<< 3))
      (hstk _ (by omega)).1 (hstk _ (by omega)).2
    have hfa := loc_setMem O (o := 0x58) (loc_setMem O (o := 0x98) (loc_setMem O (o := 0x90) (loc_setMem O
      (o := 0x60) (loc_setMem O (o := 0x88) (FrameW.refl _ m1) (by omega) (R .x16)) (by omega) Qw) (by omega) Qw)
      (by omega) 0#64) (by omega) (R .x15 + (R .x16 <<< 4 + R .x16 <<< 3))
    have hfb := (hfa.mono (W' := fun y => Loc X y ∨ y = allocA) fun y h => .inl h).setMem
      (v := m1.getMem allocA + m1.getMem (X.at_ 0xc8)) (Or.inr rfl)
    have refl_of : ∀ {M'}, AllocNew X.env g X.live g.list.hi (16 * X.n) (8#64).toNat q g' M' →
        FrameW (Loc X) M' M' := fun _ => FrameW.refl _ _
    have hfc := loc_setMem O (o := 0x68) (loc_setMem O (o := 0x30) (loc_setMem O (o := 0x38) (loc_setMem O
      (o := 0x8) (loc_setMem O (o := 0x10) (loc_setMem O (o := 0x18) (loc_setMem O (o := 0x20) (loc_setMem O
      (o := 0x28) (refl_of hD5) (by omega) (R .x14 + 18446744073709551614#64)) (by omega) 1431655765#64)
      (by omega) 858993459#64) (by omega) 252645135#64) (by omega) 16843009#64) (by omega) allocA) (by omega)
      (allocA + 8#64)) (by omega) (R .x14 + 18446744073709551615#64)
    have hAc := allocAt_loc O hD5.mem hfc
    have hfm := hfb.trans hfc fun y h => .inl h
    have e8 : (X.at_ 0xb8 + 8).toNat = (X.at_ 0xb8).toNat + 8 := by
      rw [BitVec.toNat_add, O.at_toNat (o := 0xb8) (by omega)]; have := O.win.top_le
      have : (8 : Word).toNat = 8 := rfl; omega
    have e16' : (X.at_ 0xb8 + 16).toNat = (X.at_ 0xb8).toNat + 16 := by
      rw [BitVec.toNat_add, O.at_toNat (o := 0xb8) (by omega)]; have := O.win.top_le
      have : (16 : Word).toNat = 16 := rfl; omega
    have hb8 := O.at_toNat (o := 0xb8) (by omega)
    have hf1 : FrameW (fun y => StepW X.env X.live X.sp y ∨ Loc X y ∨ y = allocA) M m1 := fun a ha =>
      hret1_14 a fun h => ha (by
        rcases h with h | rfl | rfl | rfl
        · exact .inl h
        · exact .inr (.inl (loc_at O (by omega)))
        · exact .inr (.inl (by unfold Loc; rw [e8]; omega))
        · exact .inr (.inl (by unfold Loc; rw [e16']; omega)))
    have hfW := hf1.trans hfm fun y h => h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr h)
    have hWU : ∀ y, (StepW X.env X.live X.sp y ∨ Loc X y ∨ y = allocA) → WrU X y := fun y h => by
      rcases h with h | h | rfl
      · exact h.heapW (fun b hb _ => hb) (by rw [F.2.1]; have := hsp; unfold Ctx.sp at this; omega)
      · exact loc_wrU O F h
      · exact HeapW.static (by rw [hAd']) (by rw [hAd']; omega)
    have hs : ∀ y, (StepW X.env X.live X.sp y ∨ Loc X y ∨ y = allocA) →
        y.toNat < X.top.toNat - 0x68 ∨ X.top.toNat ≤ y.toNat := fun y h => by
      left
      rcases h with h | h | rfl
      · rcases h with h | h | h | ⟨h1, h2, -⟩
        · omega
        · exact h.elim
        · omega
        · omega
      · unfold Loc at h; omega
      · rw [hAd']; omega
    have hm1 : ∀ o, o < 0xb8 → m1.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => hret1_14 _ fun h => by
      have := O.at_toNat (o := o) (by omega)
      have hsp' : (X.top + 18446744073709551280#64).toNat = X.top.toNat - 0x150 := hsp
      rcases h with h | h | h | h
      · rcases h with h | h | h | ⟨h1, h2, -⟩
        · omega
        · exact h.elim
        · omega
        · omega
      · exact at_ne O (by omega) (by omega) (by omega) h
      · have := congrArg BitVec.toNat h; rw [e8] at this; omega
      · have := congrArg BitVec.toNat h; rw [e16'] at this; omega
    apply hrd
    refine ⟨[], X.claim, X.t, Qw, ⟨Fr.keepU O F hfW hWU hs (X.env.static_frameW hret1_15 hfm fun a ha => ?_)
      (by simp only [MachineState.code_setMem]; exact hret1_17) rfl, Eqs.keepU F hA.1 hE hfW hWU, ?_, ?_, by omega,
      rfl, ?_⟩, ⟨g', ?_, ?_⟩, Tr.keepU C T hfW hWU, ?_, ?_⟩
    · rcases ha with h | rfl
      · unfold Loc at h; have := X.env.layout; omega
      · rw [hAd']; omega
    · -- the fixed words
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rd_slot O
      · rw [hm1 0 (by omega)]; exact h0
      · rw [r14]
      · exact hend
      · rw [r14]
    · exact ⟨rfl, r11, rfl, by show R .x14 + _ = _; rw [r14], rfl, rfl,
        by show R .x15 = _; rw [r15]; unfold Ctx.eqAt; simp, rfl⟩
    · refine ⟨?_, ?_, ?_, rfl, fun i hi => absurd hi (by simp), ?_, ?_⟩
      · rd_slot O
      · rd_slot O
      · rd_slot O; exact h16
      · unfold InHeapB Ctx.pb; rw [hq]; simp only [GenF.Layouts.E.byteSize]; omega
      · unfold Ctx.pb; rw [hq]; exact hD.fresh
    · unfold Ctx.pb; rw [hq]; exact hAc
    · have := hD5.top
      unfold Ctx.D allocP; simp only [GenF.Layouts.E.byteSize, show 16 * X.n ≠ 0 by omega, ↓reduceIte]; omega
    · rd_slot O; rw [hm1 0x78 (by omega)]; exact h78
    · rd_slot O; rw [hm1 0x80 (by omega)]; exact h80

/-- **`sumcheck`'s entry** (part 1): from the contract's precondition and the entry's allocator, `Rd 0`, the `Ok`
exit with no round, or the stop. -/
theorem entry_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hLk : LinkOk L) (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m)
    (U : Unwritten X.env X.live X.regs X.m (X.regs .x10) 40) (hF : AffSpecT X.env p L.allocateFirstFit.idx)
    (hH : HaltH X.env p L.halt.idx) (hP : Pre X.env X.t X.bs X.claim X.eqs X.live [] X.τ X.regs X.m) {g : LHeap}
    (hA : AllocAt X.env.alloc X.m g X.live) (hτ : g.list.hi ≤ X.τ) (h2 : X.regs .x2 = X.top)
    (hst : X.env.Static X.m) {Q : State rvIsa → Prop} {rest : List Frame} (hstop : Stop X p Q)
    (hk : ∀ R M, RetS X R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1026, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    (hrd : ∀ R M, Rd X 0 R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 144, X.regs .x1, X.top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 0, X.regs .x1, X.top⟩ :: rest, X.regs, X.m⟩ :=
  pro_ok hp O hP hA h2 hst fun _ _ hPr => branch_ok hp O C U hk
    (fun _ _ hPr' hn => alloc_ok hp hL hLk O C hF hH hτ hstop hrd hPr' hn) hPr

end Rv64mc.ProofF.Transcript.Sumcheck
