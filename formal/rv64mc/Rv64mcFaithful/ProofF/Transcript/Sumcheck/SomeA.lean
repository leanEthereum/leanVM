/-
  Rv64mcFaithful.ProofF.Transcript.Sumcheck.SomeA

  **The `Some f` round's entry** (labels 75 to 78): round `k` and its equality's address spilled to `0x48`, `0x50`,
  `f`'s limbs loaded into `s11`, `s4` (`sa_pre`, to the cut `S79`).

  ## Main definitions

  * `Ctx.cs1`: `next_scalars`' count in a `Some` round; `Rgs`, `Ls`: the round's registers and words; `S79`

  ## Main results

  * `cs1_eq`, `ls_sw`, `sa_pre`
-/

import Rv64mcFaithful.ProofF.Transcript.Sumcheck.NoneE

namespace Rv64mc.ProofF.Transcript.Sumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Transcript.NextScalars (Cx)
open Rv64mc.GenF.Verifier.Transcript.Sumcheck (Link tmpl)
open LeanVM.Parameters (E)

variable {X : Ctx} {need : Nat}

/-- `next_scalars`' count in a `Some` round, `count - 1`. -/
abbrev Ctx.cs1 (X : Ctx) : Nat := Model.usizeSub X.count 1

theorem cs1_eq {r : Reg → Word} {M : MachineState} (F : Fr X r M) : X.cs1 = X.count - 1 := by
  have h2 : 2 ≤ X.count := F.1.2.2.2.2.1
  have hlt : X.count < 2 ^ 64 := (X.regs .x14).isLt
  unfold Ctx.cs1 Model.usizeSub
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  simp only [Nat.reducePow, Nat.reduceMod]; omega

/-- **The `Some f` round's registers**: `-1` in `s2`, the transcript in `s3`, `f`'s limbs in `s11`, `s4`, `count - 1`
in `s5`, the allocator and its hole list in `s6`, `s8`. -/
def Rgs (X : Ctx) (f : E) (r : Reg → Word) : Prop :=
  r .x18 = 0xffffffffffffffff#64 ∧ r .x19 = X.regs .x11 ∧ r .x20 = (Model.limbs f).2 ∧
    r .x21 = X.regs .x14 + 0xffffffffffffffff#64 ∧ r .x22 = allocA ∧ r .x24 = allocA + 8#64 ∧
    r .x27 = (Model.limbs f).1

/-- **`Loop` in a `Some f` round** from label 79: `Rgs`, equality `k` is `f`, `k` and equality `k`'s address spilled
at `0x48`, `0x50`. -/
def Ls (X : Ctx) (k : Nat) (f : E) (pt : List E) (c : E) (tk : Model.TState) (Q : Word) (r : Reg → Word)
    (M : MachineState) : Prop :=
  Fr X r M ∧ Eqs X M ∧ Fx X M ∧ Rgs X f r ∧ k < X.n ∧ Acc X k pt c tk ∧ Pt X k pt Q M ∧ X.e k = some f ∧
    M.getMem (X.at_ 0x48) = BitVec.ofNat 64 k ∧ M.getMem (X.at_ 0x50) = X.eqAt k

/-- `Ls` through a heap callee writing `SW` at most. -/
theorem ls_sw (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {lv : List Hole} {lo hi : Nat}
    {M M' : MachineState} (hf : FrameW (SW X lv lo hi) M M') (hhi : hi ≤ 0xe8) (hlo : 0x98 ≤ lo) {g : LHeap}
    (hA : AllocAt X.env.alloc M g lv) (hl : ∀ b ∈ X.live, b ∈ lv) {k : Nat} {f : E} {pt : List E} {c : E}
    {tk : Model.TState} {Q : Word} (hQ : X.pb Q ∈ lv) {r r' : Reg → Word} (h : Ls X k f pt c tk Q r M)
    (hst : X.env.Static M') (hc : M'.code = M.code) (hR : Rgs X f r') (r2 : r' .x2 = X.sp) :
    Ls X k f pt c tk Q r' M' := by
  obtain ⟨F, hE, hX, -, hk, hAc, hP, he, h48, h50⟩ := h
  exact ⟨Fr.sw O C hf hhi F hl hst hc r2, Eqs.sw O hf hhi F hA.1 hl hE, Fx.sw O C hf (by omega) hX, hR, hk, hAc,
    Pt.sw O C hf hA hl hQ (by omega) hlo hP, he, (slot_sw' O C hf (by decide) (.inl (by omega))).trans h48,
    (slot_sw' O C hf (by decide) (.inl (by omega))).trans h50⟩

/-- **The round's words spilled, `f` loaded** (label 79). -/
def S79 (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ pt c tk Q f, Ls X k f pt c tk Q r M ∧ Hp X Q M ∧ Tr X tk M ∧
    M.getMem (X.at_ 0x78) = (Model.limbs c).1 ∧ M.getMem (X.at_ 0x80) = (Model.limbs c).2 ∧
    M.getMem (X.at_ 0x70) = BitVec.ofNat 64 (X.tag k)

set_option rv_sym.heap true in
/-- **The spills and `f`'s limbs** (labels 75 to 78): from `HdS` to `S79`. -/
theorem sa_pre {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {k : Nat}
    {Q : State rvIsa → Prop} {rest : List Frame} (hN : ∀ R M, S79 X k R M → At X p i Q rest 158 R M)
    {R : Reg → Word} {M : MachineState} (h : HdS X k R M) : At X p i Q rest 150 R M := by
  obtain ⟨f, hf, pt, c, tk, Qp, hLp, hH, T, h78, h80, h70, -⟩ := h
  have F := hLp.1
  have hk := hLp.2.2.2.2.1
  obtain ⟨r18, r19, r20, r21, r22, r24, r26, r27⟩ := id hLp.2.2.2.1
  have hcd : M.code = X.m.code := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hW := O.win.after hcd
  have hroom := O.room'
  have hal := O.align
  have hx2 : R .x2 = X.top + 0xfffffffffffffeb0#64 := F.2.2.1
  obtain ⟨-, hw8, ha8⟩ := eq_word F hk (o := 8) (by omega) rfl
  obtain ⟨-, hw16, ha16⟩ := eq_word F hk (o := 16) (by omega) rfl
  have K : Unit → (Loop X k pt c tk Qp R M ∧ Hp X Qp M ∧ Tr X tk M) := fun _ => ⟨hLp, hH, T⟩
  clear hLp hH T
  unfold At
  rv_introT hx2
  rv_symTH hp stop [158]
  · rw [r26]; exact hw8
  · rw [r26]; exact hw16
  · obtain ⟨hLp, hH, T⟩ := K ()
    rw [at_lit X (o := 0x48) (k := 18446744073709551352) rfl, at_lit X (o := 0x50) (k := 18446744073709551360) rfl,
      r26]
    have hf1 : FrameW (Loc X) M (M.setMem (X.at_ 0x48) (R .x27)) :=
      (FrameW.refl _ M).setMem (loc_at O (by decide))
    have hf2 : FrameW (Loc X) M ((M.setMem (X.at_ 0x48) (R .x27)).setMem (X.at_ 0x50) (X.eqAt k)) :=
      hf1.setMem (loc_at O (by decide))
    have hE1 := (cut_loc O C hLp hH T hf1 (by simp only [MachineState.code_setMem]) hLp.2.2.2.1 F.2.2.1
      fun o ho hm => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
        rw [gs_ne (at_ne O ho (by decide) (by omega))]).1.2.1
    obtain ⟨hL', hH', T'⟩ := cut_loc O C hLp hH T hf2 (by simp only [MachineState.code_setMem]) hLp.2.2.2.1
      F.2.2.1 fun o ho hm => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
        rw [gs_ne (at_ne O ho (by decide) (by omega)), gs_ne (at_ne O ho (by decide) (by omega))]
    have n1 : X.at_ 0x48 ≠ X.at_ 0x50 := at_ne O (by decide) (by decide) (by decide)
    have s : ∀ o, o < 0x150 → o ≠ 0x48 → o ≠ 0x50 →
        ((M.setMem (X.at_ 0x48) (R .x27)).setMem (X.at_ 0x50) (X.eqAt k)).getMem (X.at_ o) = M.getMem (X.at_ o) :=
      fun o ho h1 h2 => by rw [gs_ne (at_ne O ho (by decide) h2), gs_ne (at_ne O ho (by decide) h1)]
    exact hN _ _ ⟨pt, c, tk, Qp, f, ⟨Fr.loc O hL'.1 (FrameW.refl _ _) rfl rfl, hL'.2.1, hL'.2.2.1,
      ⟨r18, r19, ((eq_tag hL'.2.1 hk).2 f hf).2, r21, r22, r24, ((eq_tag hE1 hk).2 f hf).1⟩, hk,
      hL'.2.2.2.2.2.1, hL'.2.2.2.2.2.2, hf, (gs_ne n1).trans (gs_eq.trans r27), gs_eq⟩, hH', T',
      (s _ (by decide) (by decide) (by decide)).trans h78, (s _ (by decide) (by decide) (by decide)).trans h80,
      (s _ (by decide) (by decide) (by decide)).trans h70⟩

/-! ## `next_scalars (count - 1)` -/

/-- **`next_scalars` failing at a `Some` round, without its panic, makes `sumcheck` `none`.** -/
theorem sa_none {k : Nat} {pt : List E} {c : E} {tk : Model.TState} (hA : Acc X k pt c tk) (hk : k < X.n)
    {f : E} (he : X.e k = some f) (hn : (Model.TM.nextScalars X.cs1).run tk = none) :
    (Model.TM.sumcheck X.claim X.count X.eqs).run X.t = none :=
  hA.run_none hk (by rw [he, rp_run_some]; simp [hn])

/-- **…and leaves `sumcheck` without a panic** (the no-abort side). -/
theorem sa_notFail {k : Nat} {pt : List E} {c : E} {tk : Model.TState} (hA : Acc X k pt c tk) (hk : k < X.n)
    {f : E} (he : X.e k = some f) (hn : (Model.TM.nextScalars X.cs1).run tk = none)
    (hnf : ¬ nextScalarsFail X.cs1 tk) : ¬ sumcheckFail X.count X.eqs ([], X.claim) X.t := by
  refine hA.notFail hk (by rw [he, rp_run_some]; simp [hn]) ?_
  rw [he]
  rintro (hf | ⟨vs, t1, hvs, -⟩)
  · exact hnf hf
  · rw [hn] at hvs; cases hvs

/-- **`next_scalars`' panic at a `Some` round is `sumcheck`'s** (the stop side). -/
theorem sa_fail {k : Nat} {pt : List E} {c : E} {tk : Model.TState} (hA : Acc X k pt c tk) (hk : k < X.n)
    {f : E} (he : X.e k = some f) (hf : nextScalarsFail X.cs1 tk) : sumcheckFail X.count X.eqs ([], X.claim) X.t :=
  hA.fail hk (by rw [he]; exact .inl hf)

/-- **The peak covers `next_scalars (count - 1)`** from the top `τ + D`. -/
theorem room_ns1 {r : Reg → Word} {M : MachineState} (F : Fr X r M) (hn : X.n ≠ 0)
    (h : Room X.env.alloc X.τ (sumcheckP X.count X.n)) :
    Room X.env.alloc (X.τ + X.D) (collectP X.cs1) := by
  rw [cs1_eq F]
  unfold Room sumcheckP Ctx.D at *
  simp only [hn, ↓reduceIte] at h
  omega

/-- **`next_scalars (count - 1)` returned** (label 84): `Ok`, the tail at `0xb8` owning `bt`, the transcript at
`t2`; or `Err` without a panic, the heap as it was, the niche at `0xb8`, the error word's bound at `0xc0`. -/
def S84 (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ pt c tk Q f, Ls X k f pt c tk Q r M ∧
    M.getMem (X.at_ 0x78) = (Model.limbs c).1 ∧ M.getMem (X.at_ 0x80) = (Model.limbs c).2 ∧
    M.getMem (X.at_ 0x70) = BitVec.ofNat 64 (X.tag k) ∧
    ((∃ tail t2 bt, (Model.TM.nextScalars X.cs1).run tk = some (tail, t2) ∧
        HpR X Q bt (X.τ + X.D + collectP X.cs1) M ∧ Tr X t2 M ∧
        EVecAtH M (X.at_ 0xb8) (tail.map Model.limbs) bt) ∨
      ((Model.TM.nextScalars X.cs1).run tk = none ∧ ¬ nextScalarsFail X.cs1 tk ∧ Hp X Q M ∧
        M.getMem (X.at_ 0xb8) = 0xffffffffffffffff#64 ∧ (M.getMem (X.at_ 0xc0)).toNat < errVariants))

-- One executor run through `next_scalars`' heap contract, its nine precondition goals and both result arms.
set_option maxHeartbeats 800000 in
set_option rv_sym.heap true in
/-- **`next_scalars (count - 1)`** (labels 79 to 83): to `S84`, or its stop, `sumcheck`'s. -/
theorem sa_call {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {nN : Nat}
    (hNS : NextScalarsC X.env p L.nextScalars.idx nN) (hnN : 0x150 + nN ≤ need) {k : Nat}
    {Q : State rvIsa → Prop} {rest : List Frame} (hstop : Stop X p Q)
    (hN : ∀ R M, S84 X k R M → At X p i Q rest 168 R M)
    {R : Reg → Word} {M : MachineState} (h : S79 X k R M) : At X p i Q rest 158 R M := by
  obtain ⟨pt, c, tk, Qp, f, hLp, hH, T, h78, h80, h70⟩ := h
  have F := hLp.1
  obtain ⟨r18, r19, r20, r21, r22, r24, r27⟩ := id hLp.2.2.2.1
  have hcd : M.code = X.m.code := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := F.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hW := O.win.after hcd
  have hroom := O.room'
  have hal := O.align
  have hsp := O.sp_toNat
  have hnr := O.room
  have hng := O.need_ge
  have hx2 : R .x2 = X.top + 0xfffffffffffffeb0#64 := F.2.2.1
  have hts : True → TranscSlotPre X.env (X.pb Qp :: X.live) X.bs X.sp (X.regs .x11) (X.at_ 0xb8) 24 tk M :=
    fun _ => tslot O C F T (fun b hb => List.mem_cons_of_mem _ hb) (by omega) rfl
  have K : Unit → (Ls X k f pt c tk Qp R M ∧ Hp X Qp M ∧ Tr X tk M) := fun _ => ⟨hLp, hH, T⟩
  have hAc := hLp.2.2.2.2.2.1
  have hk := hLp.2.2.2.2.1
  have he := hLp.2.2.2.2.2.2.2.1
  have eb8 : X.top + 18446744073709551464#64 = X.at_ 0xb8 := at_lit X rfl
  have hc1 : (R .x21).toNat = X.cs1 := by
    rw [r21, cs1_eq F, BitVec.toNat_add]; unfold Ctx.count
    have := F.1.2.2.2.2.1
    have := (X.regs .x14).isLt
    simp only [BitVec.toNat_ofNat]; omega
  clear hLp hH T
  unfold At
  rv_introT hx2
  rv_symTH hp stop [168] with [hL, hnN] using [hNS tk X.bs (X.pb Qp :: X.live) [] (X.τ + X.D)]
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
    rw [hc1] at hs
    rcases hs with hr | hf
    · exact .inl fun hroom => hr (room_ns1 F (by omega) hroom)
    · exact .inr (sa_fail hAc hk he hf)
  · obtain ⟨h', live', hA', hr, hm⟩ := hret1_16
    rw [hc1] at hr hm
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
    have hL1 := ls_sw O C hf (by decide) (by decide) hA (fun b hb => List.mem_cons_of_mem _ hb)
      (List.mem_cons_self ..) hLp hret1_15 hret1_17 (r' := Tactic.rf (r1 .x0) (r1 .x1)
        (X.top + 18446744073709551280#64) (r1 .x3) (r1 .x4) (r1 .x5) (r1 .x6) (r1 .x7) (R .x8) (R .x9) (r1 .x10)
        (r1 .x11) (r1 .x12) (r1 .x13) (r1 .x14) (r1 .x15) (r1 .x16) (r1 .x17) (R .x18) (R .x19) (R .x20) (R .x21)
        (R .x22) (R .x23) (R .x24) (R .x25) (R .x26) (R .x27) (r1 .x28) (r1 .x29) (r1 .x30) (r1 .x31))
      (by exact ⟨r18, r19, r20, r21, r22, r24, r27⟩) rfl
    have hsl : ∀ o, o < 0x150 → o + 8 ≤ 0xb8 → m1.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho h8 =>
      slot_sw' O C hf ho (.inl h8)
    apply hN
    refine ⟨pt, c, tk, Qp, f, hL1, (hsl _ (by decide) (by decide)).trans h78,
      (hsl _ (by decide) (by decide)).trans h80, (hsl _ (by decide) (by decide)).trans h70, ?_⟩
    rcases hns2 : (Model.TM.nextScalars X.cs1).run tk with _ | ⟨tail, t2⟩ <;> rw [hns2] at hm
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

theorem a16 : alignSize 16 = 16 := by decide

/-- **The peak covers the head and the concatenation** from the top after `next_scalars (count - 1)`. -/
theorem room_round1 {r : Reg → Word} {M : MachineState} (F : Fr X r M) (hn : X.n ≠ 0)
    (h : Room X.env.alloc X.τ (sumcheckP X.count X.n)) :
    Room X.env.alloc (X.τ + X.D + collectP X.cs1) (alignSize 16) ∧
      Room X.env.alloc (X.τ + X.D + collectP X.cs1 + 16) (allocP (16 * X.count)) := by
  rw [cs1_eq F]
  unfold Room sumcheckP Ctx.D at *
  simp only [hn, ↓reduceIte, GenF.Layouts.E.byteSize, Nat.reduceMul, a16, a32] at h ⊢
  omega

/-- **`Ls` through a heap callee writing `SW` from `0xb8` to `0xd0` and the head's spill at `0x40`.** -/
theorem ls_sw40 (O : X.Ok need) (C : Cx X.env X.live X.bs X.top X.regs X.m) {lv : List Hole}
    {M M' : MachineState} (hf : FrameW (fun y => SW X lv 0xb8 0xd0 y ∨ y = X.at_ 0x40) M M') {g : LHeap}
    (hA : AllocAt X.env.alloc M g lv) (hl : ∀ b ∈ X.live, b ∈ lv) {k : Nat} {f : E} {pt : List E} {c : E}
    {tk : Model.TState} {Q : Word} (hQ : X.pb Q ∈ lv) {r r' : Reg → Word} (h : Ls X k f pt c tk Q r M)
    (hst : X.env.Static M') (hc : M'.code = M.code) (hR : Rgs X f r') (r2 : r' .x2 = X.sp) :
    Ls X k f pt c tk Q r' M' := by
  have := O.sp_toNat
  have hfw : FrameW (SW X lv 0x40 0xd0) M M' := hf.mono fun y h => by
    rcases h with (h | ⟨h1, h2⟩ | h) | rfl
    · exact .inl h
    · exact .inr (.inl ⟨by omega, h2⟩)
    · exact .inr (.inr h)
    · have := O.at_toNat (o := 0x40) (by decide); exact .inr (.inl ⟨by omega, by omega⟩)
  have hs : ∀ o, o < 0x150 → o + 8 ≤ 0xb8 ∨ 0xd0 ≤ o → o ≠ 0x40 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) :=
    fun o ho h1 h2 => hf _ fun h => h.elim (slot_sw O C ho h1) (at_ne O ho (by decide) h2)
  obtain ⟨F, hE, hX, -, hk, hAc, ⟨h60, h90, h88, hlen, hel, hin, hnl⟩, he, h48, h50⟩ := h
  obtain ⟨x0, x8, x10, x18, x20, x28, x30, x38, x58, x68⟩ := hX
  refine ⟨Fr.sw O C hfw (by decide) F hl hst hc r2, Eqs.sw O hfw (by decide) F hA.1 hl hE,
    ⟨(hs _ (by decide) (by decide) (by decide)).trans x0, (hs _ (by decide) (by decide) (by decide)).trans x8,
      (hs _ (by decide) (by decide) (by decide)).trans x10, (hs _ (by decide) (by decide) (by decide)).trans x18,
      (hs _ (by decide) (by decide) (by decide)).trans x20, (hs _ (by decide) (by decide) (by decide)).trans x28,
      (hs _ (by decide) (by decide) (by decide)).trans x30, (hs _ (by decide) (by decide) (by decide)).trans x38,
      (hs _ (by decide) (by decide) (by decide)).trans x58, (hs _ (by decide) (by decide) (by decide)).trans x68⟩,
    hR, hk, hAc, ⟨(hs _ (by decide) (by decide) (by decide)).trans h60,
      (hs _ (by decide) (by decide) (by decide)).trans h90, (hs _ (by decide) (by decide) (by decide)).trans h88,
      hlen, fun i hi => ?_, hin, hnl⟩, he, (hs _ (by decide) (by decide) (by decide)).trans h48,
    (hs _ (by decide) (by decide) (by decide)).trans h50⟩
  have hbk := hA.1.2.2.1.block _ hQ
  rw [hA.1.1, hA.1.2.1] at hbk
  simp only [Ctx.pb, Hole.stop] at hbk
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  have hal := le_alignSize (GenF.Layouts.E.byteSize * X.n)
  simp only [GenF.Layouts.E.byteSize] at hal hbk
  have hx : (Q + BitVec.ofNat 64 (16 * i)).toNat = Q.toNat + 16 * i := toNat_add_ofNat (by omega)
  refine EAtH.keep (fun y h1 h2 => blk_sw' O C hfw hA.1 hl hQ hnl ?_ ?_) (hel i hi) (by omega)
  · simp only [Ctx.pb]; omega
  · simp only [Ctx.pb, GenF.Layouts.E.byteSize]; omega

/-- **The `Some` round's state from the head's allocation on**: the tail `(cap, ptr, len)` in `s10`, `s7`, `s9`,
owning `bt`; the head's block of 16 bytes at `hd`, spilled at `0x40`, fresh; the transcript at `t2`. -/
def Ns (X : Ctx) (k : Nat) (f : E) (pt : List E) (c : E) (tk : Model.TState) (Q : Word) (tail : List E)
    (t2 : Model.TState) (bt : List Hole) (cap : Nat) (hd : Word) (r : Reg → Word) (M : MachineState) : Prop :=
  Ls X k f pt c tk Q r M ∧
    HpR X Q (⟨hd.toNat, alignSize 16⟩ :: bt) (X.τ + X.D + collectP X.cs1 + 16) M ∧ Tr X t2 M ∧
    M.getMem (X.at_ 0x78) = (Model.limbs c).1 ∧ M.getMem (X.at_ 0x80) = (Model.limbs c).2 ∧
    M.getMem (X.at_ 0x70) = BitVec.ofNat 64 (X.tag k) ∧ (Model.TM.nextScalars X.cs1).run tk = some (tail, t2) ∧
    M.getMem (X.at_ 0x40) = hd ∧ hd.toNat % 8 = 0 ∧ X.env.alloc.bottom ≤ hd.toNat ∧
    hd.toNat + 16 ≤ X.env.alloc.top ∧
    r .x26 = BitVec.ofNat 64 cap ∧ r .x25 = BitVec.ofNat 64 tail.length ∧ TB M (r .x23) cap tail bt

/-- **The head allocated** (label 102). -/
def S102 (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ pt c tk Q f tail t2 bt cap hd, Ns X k f pt c tk Q tail t2 bt cap hd r M

end Rv64mc.ProofF.Transcript.Sumcheck
