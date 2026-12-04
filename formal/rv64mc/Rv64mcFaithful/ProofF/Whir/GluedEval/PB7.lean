/-
  Rv64mcFaithful.ProofF.Whir.GluedEval.PB7

  **`B7Goal`** (labels 1450 to 1478): `Ok(total)` stored to the slot, the roots and the inverses freed (each
  `deallocate` and `used -= size` where its capacity is nonzero), from the cut GE to the cut GX.

  ## Main results

  * `slot_at`, `slot_ok`, `fr_keepW`, `res_keep`, `SR`, `sr_free`, `b7_proof`
-/

import Rv64mcFaithful.ProofF.Whir.GluedEval.Free

namespace Rv64mc.ProofF.Whir.GluedEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Auto (AllocAtS free_hi KeepA keepA_out keepA_live allocAt_frame)
open Rv64mc.ProofF.Heap (StepW)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : GenF.Verifier.Whir.GluedWeight.Evaluate.Link}
  {n need : Nat} {X : Ctx} {Q : State rvIsa → Prop} {ret top : Word}

/-! ## The slot -/

/-- **A word of the slot** is on the caller's stack, at or above the entry's `sp`, or inside a block in use. -/
theorem slot_at (hH : Hyp env p i L n need X Q ret top) {lv : List Hole} (hl : ∀ b ∈ X.live, b ∈ lv) {x : Word}
    (h1 : (X.regs .x10).toNat ≤ x.toNat) (h2 : x.toNat < (X.regs .x10).toNat + 24) :
    (top.toNat ≤ x.toNat ∧ x.toNat < 0xc0000000) ∨ ∃ b ∈ lv, b.Mem x.toNat := by
  obtain ⟨⟨-, -, hS⟩, -⟩ := hH.pre
  rcases hS with ⟨h3, h4⟩ | ⟨b, hb, -, h3, h4⟩
  · left; rw [hH.x2] at h3; simp only [GenF.Layouts.ResultE.byteSize] at h4; omega
  · right; exact ⟨b, hl b hb, by unfold Hole.Mem; simp only [GenF.Layouts.ResultE.byteSize] at h4; omega⟩

/-- **A word of the slot** is outside the frame, a step's set at the frame's base, the allocator and the static
data. -/
theorem slot_ok (hH : Hyp env p i L n need X Q ret top) {M : MachineState} {g : LHeap} {lv : List Hole}
    (hA : AllocAt X.env.alloc M g lv) (hl : ∀ b ∈ X.live, b ∈ lv) {x : Word}
    (h1 : (X.regs .x10).toNat ≤ x.toNat) (h2 : x.toNat < (X.regs .x10).toNat + 24) :
    (∀ o, o < 0x1c0 → x ≠ X.at_ o) ∧ ¬ StepW X.env lv X.sp x ∧ KeepA X.env g x ∧
      (x.toNat < X.env.staticLo.toNat ∨ X.env.staticHi.toNat ≤ x.toNat) := by
  have hwf := hH.wf
  unfold WinFacts at hwf
  have hsp := hH.sp_toNat
  have hroom := hH.room
  have := X.env.stat_le_stack
  have hao := X.env.alloc_ok.2.2.1
  rcases slot_at hH hl h1 h2 with ⟨h3, h4⟩ | ⟨b, hb, hm⟩
  · refine ⟨fun o ho e => ?_, ?_, keepA_out hA.1 ⟨by omega, by omega⟩, by omega⟩
    · rw [e, hH.at_toNat ho] at h3; omega
    · rintro (h | h | h | h)
      · omega
      · exact h
      · omega
      · omega
  · have hB := allocAt_block hA hb
    unfold Hole.Mem Hole.stop at hm
    refine ⟨fun o ho e => ?_, ?_, keepA_live hA.1 (by omega) hb (by unfold Hole.Mem Hole.stop; omega), by omega⟩
    · rw [e, hH.at_toNat ho] at hm; omega
    · rintro (h | h | h | ⟨-, -, h3⟩)
      · omega
      · exact h
      · omega
      · exact h3 ⟨b, hb, List.not_mem_nil, hm⟩

/-- The slot's end is below `2^64`. -/
theorem slot_lt (hH : Hyp env p i L n need X Q ret top) : (X.regs .x10).toNat + 24 < 2 ^ 64 := by
  obtain ⟨⟨-, hw, -⟩, -⟩ := hH.pre
  have := inWindow_iff.1 hw
  have hwf := hH.wf
  unfold WinFacts at hwf
  simp only [GenF.Layouts.ResultE.byteSize] at this
  omega

/-- **The frame kept** by a frame whose writes miss its slots and the static data and lie in the call's set. -/
theorem fr_keepW {W : Word → Prop} {r R : Reg → Word} {M M' : MachineState} (h : Fr X r M) (hf : FrameW W M M')
    (hfr : ∀ o, o < 0x1c0 → ¬ W (X.at_ o)) (hwr : ∀ a, W a → X.Wr a)
    (hst : ∀ a, W a → a.toNat < X.env.staticLo.toNat ∨ X.env.staticHi.toNat ≤ a.toNat) (hc : M'.code = M.code)
    (h2 : R .x2 = X.sp) : Fr X R M' := by
  obtain ⟨-, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, hF, hS, hcode⟩ := h
  have k : ∀ o, o < 0x1c0 → M'.getMem (X.at_ o) = M.getMem (X.at_ o) := fun o ho => hf _ (hfr o ho)
  exact ⟨h2, (k _ (by decide)).trans s1, (k _ (by decide)).trans s2, (k _ (by decide)).trans s3,
    (k _ (by decide)).trans s4, (k _ (by decide)).trans s5, (k _ (by decide)).trans s6, (k _ (by decide)).trans s7,
    (k _ (by decide)).trans s8, (k _ (by decide)).trans s9, (k _ (by decide)).trans s10,
    (k _ (by decide)).trans s11, (k _ (by decide)).trans s12, (k _ (by decide)).trans s13,
    hF.trans hf fun a ha => hwr a ha, EnvH.static_frameW hS hf hst, hc.trans hcode⟩

/-- **The result kept** where none of its 24 bytes changed. -/
theorem res_keep {M M' : MachineState} {a : Word} {v : E} (h : ResultEAtH M a (some v)) (hlt : a.toNat + 24 < 2 ^ 64)
    (hk : ∀ x : Word, a.toNat ≤ x.toNat → x.toNat < a.toNat + 24 → M'.getMem x = M.getMem x) :
    ResultEAtH M' a (some v) := by
  obtain ⟨e0, e1, e2⟩ := h
  have t : ∀ c, c < 24 → (a + BitVec.ofNat 64 c).toNat = a.toNat + c := fun c hc => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨(hk _ le_rfl (by omega)).trans e0, (hk _ ?_ ?_).trans e1, (hk _ ?_ ?_).trans e2⟩ <;>
    simp only [GenF.Layouts.ResultE.Ok.f0] <;> rw [t _ (by decide)] <;> omega

/-! ## The Model's value and peak -/

/-- **`evaluate`'s value** is the sum of every query's term, and **its peak** the top's bound after the last query. -/
theorem eval_eq {ml : Nat} {qs : List Word} {qw : List E} {s : Model.SubspaceRust} {bR bI : List Hole}
    {r : Reg → Word} {M : MachineState} (hQ : QF0 X ml qs qw s bR bI r M) :
    X.g.evaluate X.x = some (tot s X.x qw qs (min qw.length qs.length)) ∧
      qδ ml s.roots.length (min qw.length qs.length) = gluedP X.g X.x := by
  obtain ⟨-, -, hg, hml, hnew, -⟩ := hQ
  have hr : Model.subspaceRootsRust ml = some s.roots := by
    unfold Model.SubspaceRust.new at hnew
    cases h : Model.subspaceRootsRust ml with
    | none => rw [h] at hnew; cases hnew
    | some rs => rw [h] at hnew; cases hnew; rfl
  rw [hg]
  refine ⟨?_, ?_⟩
  · simp only [Model.GluedWeightRust.evaluate, Model.inducedWeightRust, ← hml, ↓reduceIte, hnew, tot, qTerm,
      Option.bind_some, Option.pure_def, bind]
    rw [List.take_of_length_le (by rw [List.length_zip])]
    rfl
  · simp only [gluedP, ← hml, ↓reduceIte, subspaceP, rootsLen, hr, Option.map_some, Option.getD_some, qδ,
      Nat.min_comm qs.length]

/-! ## The frees -/

/-- **The state of the frees** against GE's memory `M0`: the frame, its slots as in `M0`, the result in the slot,
the allocator with the function's blocks `bs` left. -/
def SR (X : Ctx) (M0 : MachineState) (bs : List Hole) (δ : Nat) (v : E) (r : Reg → Word) (M : MachineState) :
    Prop :=
  Fr X r M ∧ (∀ o, o < 0x1c0 → M.getMem (X.at_ o) = M0.getMem (X.at_ o)) ∧ ResultEAtH M (X.regs .x10) (some v) ∧
    Hp X M bs δ

/-- **`SR` after a free** of the block `b` (`deallocate` and the store to `used`). -/
theorem sr_free (hH : Hyp env p i L n need X Q ret top) {M0 : MachineState} {bs : List Hole} {δ : Nat} {v : E}
    {r R : Reg → Word} {M M' : MachineState} {h : LHeap} {lv : List Hole} {b : Hole} {l' : HoleList} {u : Nat}
    (hFr : Fr X r M) (hk : ∀ o, o < 0x1c0 → M.getMem (X.at_ o) = M0.getMem (X.at_ o))
    (hres : ResultEAtH M (X.regs .x10) (some v)) (hperm : lv.Perm ([b] ++ bs ++ X.live))
    (hfr : ∀ c ∈ [b] ++ bs, c ∉ X.live) (hhi : h.list.hi ≤ X.τ + δ) (hF : FrameW (StepW X.env (lv.erase b) X.sp) M M')
    (hA' : AllocAt X.env.alloc M' ⟨l', u⟩ (lv.erase b)) (hfh : l'.hi ≤ h.list.hi) (hc : M'.code = M.code)
    (h2 : R .x2 = X.sp) : SR X M0 bs δ v R M' := by
  have hp' : (lv.erase b).Perm (bs ++ X.live) := by simpa using hperm.erase b
  have hl : ∀ c ∈ X.live, c ∈ lv.erase b := fun c hc => hp'.symm.subset (List.mem_append_right _ hc)
  refine ⟨fr_keepW hFr hF (fun o ho => step_at hH ho) (fun a ha => step_wr hH hl ha)
    (fun a ha => StepW.static_apart ha) hc h2, fun o ho => (hF _ (step_at hH ho)).trans (hk o ho),
    res_keep hres (slot_lt hH) fun x h1 h2 => hF _ (slot_ok hH hA' hl h1 h2).2.1,
    ⟨_, _, hA', hp', fun c hc => hfr c (List.mem_append_right _ hc), hfh.trans hhi⟩⟩

/-- **GX from the frees done.** -/
theorem gx_of {M0 : MachineState} {δ : Nat} {v : E} {r : Reg → Word} {M : MachineState} (h : SR X M0 [] δ v r M)
    (hev : X.g.evaluate X.x = some v) (hδ : δ ≤ gluedP X.g X.x) : GXAt X r M := by
  obtain ⟨hFr, -, hres, g, lv, hA, hp, hf, hhi⟩ := h
  refine ⟨hFr, ?_, g, lv, hA, hp, hf, by omega⟩
  rw [hev]; exact hres

/-- The shift of a buffer's capacity to its bytes. -/
theorem shl3_toNat {c : Nat} (h : 8 * c < 2 ^ 64) : (BitVec.ofNat 64 c <<< 3).toNat = GenF.Layouts.K.byteSize * c := by
  simp only [GenF.Layouts.K.byteSize]
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow]
  omega

set_option rv_sym.heap true in
/-- **The inverses' free** (labels 1467 to 1478), to GX. -/
theorem phaseI (hH : Hyp env p i L n need X Q ret top) {rest : List Frame} {M0 : MachineState} {c : Nat}
    {ptr : Word} {bs : List Hole} {v : E} {δ : Nat}
    (h20 : M0.getMem (X.at_ 0x20) = BitVec.ofNat 64 c) (h8 : M0.getMem (X.at_ 0x8) = ptr)
    (h10 : M0.getMem (X.at_ 0x10) = BitVec.ofNat 64 (GenF.Layouts.K.byteSize * c))
    (hbuf : BufH ptr (GenF.Layouts.K.byteSize * c) bs) (hend : ptr.toNat + GenF.Layouts.K.byteSize * c < 2 ^ 64)
    (hev : X.g.evaluate X.x = some v) (hδ : δ ≤ gluedP X.g X.x)
    (kX : ∀ r M, GXAt X r M → AtV p i Q ret top rest 2958 r M) :
    ∀ r M, SR X M0 bs δ v r M → r .x12 = BitVec.ofNat 64 X.env.alloc.heap → AtV p i Q ret top rest 2934 r M := by
  intro r M hS r12
  obtain ⟨hFr, hk, hres, hHp⟩ := hS
  have hp := hH.2.1.hp
  have hL := hH.2.1.hL
  have hae : X.env.alloc = AllocEnv.image := hH.1 ▸ hH.2.1.hae
  have hD : DeallocSpecTC X.env p L.deallocate.idx n := hH.1 ▸ hH.2.1.hD
  have hwin := hH.win
  have hwf := hH.wf
  unfold WinFacts at hwf
  have hspN := hH.sp_toNat
  have hroom := hH.room
  have h2 : r .x2 = X.sp := hFr.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsl : X.env.stackLimit.toNat ≤ top.toNat := by omega
  have s20 : M.getMem (X.sp + 32#64) = BitVec.ofNat 64 c := (hk 0x20 (by decide)).trans h20
  have s8 : M.getMem (X.sp + 8#64) = ptr := (hk 0x8 (by decide)).trans h8
  have s10 : M.getMem (X.sp + 16#64) = BitVec.ofNat 64 (GenF.Layouts.K.byteSize * c) := (hk 0x10 (by decide)).trans h10
  obtain ⟨h, lv, hA, hperm, hfr, hhi⟩ := hHp
  have hR := And.intro h2 r12
  unfold AtV at kX ⊢
  rcases hbuf with ⟨hc0, rfl⟩ | ⟨hc0, b, rfl, hba, hbs⟩
  · have e0 : c = 0 := by simp only [GenF.Layouts.K.byteSize] at hc0; omega
    subst e0
    rv_introT hR
    rv_symTH hp stop [2958]
    · exact kX _ _ (gx_of ⟨hFr.regs (Tactic.rf_get_x2 ..), hk, hres, h, lv, hA, hperm, hfr, hhi⟩ hev hδ)
    · exact absurd s20 ‹_›
  · have hb : b ∈ lv := hperm.mem_iff.2 (by simp)
    obtain ⟨l', hd', -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := hD.site hae hb rfl hd' heap_toNat
    have hfh := free_hi hA.1 hb hd'
    have hcn : M.getMem (X.sp + 32#64) ≠ 0#64 := by
      rw [s20]; intro e
      have := congrArg BitVec.toNat e
      simp only [GenF.Layouts.K.byteSize] at hc0 hend
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      simp at this; omega
    have e3 : (M.getMem (X.sp + 16#64)).toNat = GenF.Layouts.K.byteSize * c := by
      rw [s10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rv_introT hR
    rv_symTH hp stop [2958] with [hL] using [hgD]
    · exact absurd ‹_› hcn
    · exact ⟨hA⟩
    · show (BitVec.ofNat 64 X.env.alloc.heap + 8#64).toNat = _; exact list_toNat
    · show alignSize (M.getMem (X.sp + 16#64)).toNat = b.size; rw [e3, hbs]
    · exact used_win hwin hsl
    · exact used_al
    · exact used_win hwin hsl
    · exact used_al
    · exact used_code hwin hsl (hret1_19.trans hcode)
    · exact kX _ _ (gx_of (sr_free hH hFr hk hres hperm hfr hhi (free_frame hret1_14) hret1_18.get hfh
        (MachineState.code_setMem.trans hret1_19) (Tactic.rf_get_x2 ..)) hev hδ)

set_option rv_sym.heap true in
/-- **The roots' free** (labels 1455 to 1466), to the inverses' free. -/
theorem phaseR (hH : Hyp env p i L n need X Q ret top) {rest : List Frame} {M0 : MachineState} {c : Nat}
    {ptr : Word} {bs bs₂ : List Hole} {v : E} {δ : Nat}
    (h38 : M0.getMem (X.at_ 0x38) = BitVec.ofNat 64 X.env.alloc.heap) (h118 : M0.getMem (X.at_ 0x118) = ptr)
    (hbuf : BufH ptr (GenF.Layouts.K.byteSize * c) bs) (hend : ptr.toNat + GenF.Layouts.K.byteSize * c < 2 ^ 64)
    (kI : ∀ r M, SR X M0 bs₂ δ v r M → r .x12 = BitVec.ofNat 64 X.env.alloc.heap → AtV p i Q ret top rest 2934 r M) :
    ∀ r M, SR X M0 (bs ++ bs₂) δ v r M → r .x13 = BitVec.ofNat 64 c → AtV p i Q ret top rest 2910 r M := by
  intro r M hS r13
  obtain ⟨hFr, hk, hres, hHp⟩ := hS
  have hp := hH.2.1.hp
  have hL := hH.2.1.hL
  have hae : X.env.alloc = AllocEnv.image := hH.1 ▸ hH.2.1.hae
  have hD : DeallocSpecTC X.env p L.deallocate.idx n := hH.1 ▸ hH.2.1.hD
  have hwin := hH.win
  have hwf := hH.wf
  unfold WinFacts at hwf
  have hspN := hH.sp_toNat
  have hroom := hH.room
  have h2 : r .x2 = X.sp := hFr.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hSt : X.env.Static M := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsl : X.env.stackLimit.toNat ≤ top.toNat := by omega
  have s38 : M.getMem (X.sp + 56#64) = BitVec.ofNat 64 X.env.alloc.heap := (hk 0x38 (by decide)).trans h38
  have s118 : M.getMem (X.sp + 280#64) = ptr := (hk 0x118 (by decide)).trans h118
  obtain ⟨h, lv, hA, hperm, hfr, hhi⟩ := hHp
  have hR := And.intro h2 r13
  unfold AtV at kI ⊢
  rcases hbuf with ⟨hc0, rfl⟩ | ⟨hc0, b, rfl, hba, hbs⟩
  · have e0 : c = 0 := by simp only [GenF.Layouts.K.byteSize] at hc0; omega
    subst e0
    rv_introT hR
    rv_symTH hp stop [2934]
    exact kI _ _ ⟨hFr.regs (Tactic.rf_get_x2 ..), hk, hres, h, lv, hA, hperm, hfr, hhi⟩
      ((Tactic.rf_get_x12 ..).trans s38)
  · have hb : b ∈ lv := hperm.mem_iff.2 (by simp)
    obtain ⟨l', hd', -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 hb
    have hgD := hD.site hae hb rfl hd' heap_toNat
    have hfh := free_hi hA.1 hb hd'
    have hcn : BitVec.ofNat 64 c ≠ 0#64 := by
      intro e
      have := congrArg BitVec.toNat e
      simp only [GenF.Layouts.K.byteSize] at hc0 hend
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      simp at this; omega
    have e3 := shl3_toNat (c := c) (by simp only [GenF.Layouts.K.byteSize] at hend; omega)
    rv_introT hR
    rv_symTH hp stop [2934] with [hL] using [hgD]
    · exact absurd ‹_› hcn
    · exact ⟨hA⟩
    · show (M.getMem (X.sp + 56#64) + 8#64).toNat = _; rw [s38]; exact list_toNat
    · show alignSize (BitVec.ofNat 64 c <<< 3).toNat = b.size; rw [e3, hbs]
    all_goals have e38 : m1.getMem (X.sp + 56#64) = BitVec.ofNat 64 X.env.alloc.heap :=
      (hret1_14 _ (step_at hH (o := 0x38) (by decide))).trans s38
    all_goals rw [e38]
    · exact used_win hwin hsl
    · exact used_al
    · exact used_win hwin hsl
    · exact used_al
    · exact used_code hwin hsl (hret1_19.trans hcode)
    · exact kI _ _ (sr_free hH hFr hk hres hperm hfr hhi (free_frame hret1_14) hret1_18.get hfh
        (MachineState.code_setMem.trans hret1_19) (Tactic.rf_get_x2 ..)) (Tactic.rf_get_x12 ..)

/-- **`Ok(total)` stored** at the slot: its tag and its two limbs. -/
theorem res_store {M : MachineState} {a : Word} {v : E} (hlt : a.toNat + 24 < 2 ^ 64) :
    ResultEAtH (((M.setMem a 0#64).setMem (a + 8#64) (Model.limbs v).1).setMem (a + 16#64) (Model.limbs v).2) a
      (some v) := by
  have t : ∀ c, c < 24 → (a + BitVec.ofNat 64 c).toNat = a.toNat + c := fun c hc => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have n8 : a + 8#64 ≠ a := fun e => by have := congrArg BitVec.toNat e; rw [t 8 (by decide)] at this; omega
  have n16 : a + 16#64 ≠ a := fun e => by have := congrArg BitVec.toNat e; rw [t 16 (by decide)] at this; omega
  have n816 : a + 16#64 ≠ a + 8#64 := fun e => by
    have := congrArg BitVec.toNat e; rw [t 16 (by decide), t 8 (by decide)] at this; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [MachineState.getMem_setMem_ne n16.symm, MachineState.getMem_setMem_ne n8.symm, MachineState.getMem_setMem_eq]
  · show MachineState.getMem _ (a + 8#64) = _
    rw [MachineState.getMem_setMem_ne n816.symm, MachineState.getMem_setMem_eq]
  · show MachineState.getMem _ (a + 16#64) = _
    rw [MachineState.getMem_setMem_eq]

set_option rv_sym.heap true in
theorem b7_proof : B7Goal env p i L n need := by
  intro X Q ret top rest ml qs qw s bR bI hH kX r M hG
  obtain ⟨hQ, h15, h14, hHp⟩ := hG
  have hp := hH.2.1.hp
  have hwin := hH.win
  have hwf := hH.wf
  unfold WinFacts at hwf
  have hspN := hH.sp_toNat
  have hroom := hH.room
  have hlt := slot_lt hH
  obtain ⟨hev, hδ⟩ := eval_eq hQ
  obtain ⟨hFr, -, -, -, -, ⟨s18, -, -, s38, s20, s10⟩, ⟨bs₁, bs₂, hRt, hIv, he⟩, h128, h8⟩ := hQ
  have h2 : r .x2 = X.sp := hFr.1
  have hcode : M.code = X.m.code := hFr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨⟨-, hwS, -⟩, -⟩ := hH.pre
  have s18' : M.getMem (X.sp + 24#64) = X.regs .x10 := s18
  obtain ⟨c1, p1, b1, e1, hc1, hp1, -, hle1, hlt1, hend1, hbuf1, he1, hel1, rfl⟩ := hRt
  obtain ⟨c2, p2, b2, e2, hc2, hp2, -, -, hlt2, hend2, hbuf2, he2, hel2, rfl⟩ := hIv
  simp only [GenF.Layouts.Subspace.roots, GenF.Layouts.Subspace.inverses, GenF.Layouts.Vec.cap,
    GenF.Layouts.Vec.ptr, at_add] at hc1 hp1 hc2 hp2
  have hf1 : e1.flatten = [] := List.flatten_eq_nil_iff.2 fun l hl => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    exact (hel1 j (by omega) hj).2
  have hf2 : e2.flatten = [] := List.flatten_eq_nil_iff.2 fun l hl => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    exact (hel2 j (by omega) hj).2
  rw [hf1, List.append_nil] at he
  rw [hf2, List.append_nil] at he
  -- the inverses' capacity is the roots' count
  have ec : c2 = s.roots.length := by
    have := congrArg BitVec.toNat (hc2.symm.trans h128)
    simp only [List.length_map] at hle1
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt (by omega)] at this
    exact this
  subst ec
  have kI := phaseI hH (rest := rest) s20 (h8.trans hp2) s10 hbuf2 hend2 hev (le_of_eq hδ) kX
  have kR := phaseR hH s38 hp1 hbuf1 hend1 kI
  obtain ⟨h, lv, hA, hperm, hfr, hhi⟩ := hHp
  have hl : ∀ b ∈ X.live, b ∈ lv := fun b hb => hperm.symm.subset (List.mem_append_right _ hb)
  have t : ∀ c, c < 24 → (X.regs .x10 + BitVec.ofNat 64 c).toNat = (X.regs .x10).toNat + c := fun c hc => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hwS' := inWindow_iff.1 hwS
  simp only [GenF.Layouts.ResultE.byteSize] at hwS'
  have hw : ∀ c, c ≤ 16 → inWindow (X.regs .x10 + BitVec.ofNat 64 c) 8 = true := fun c hc => by
    rw [inWindow_iff, t c (by omega)]; omega
  have hw0 : inWindow (X.regs .x10) 8 = true := by rw [inWindow_iff]; omega
  have ws : ∀ c, c < 24 → (fun a : Word => (X.regs .x10).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x10).toNat + 24)
      (X.regs .x10 + BitVec.ofNat 64 c) := fun c hc => by simp only [t c hc]; omega
  have hR := And.intro h2 (And.intro h15 h14)
  unfold AtV at kR ⊢
  rv_introT hR
  rv_symTH hp stop [2910]
  rw [s18']
  have hF : FrameW (fun a : Word => (X.regs .x10).toNat ≤ a.toNat ∧ a.toNat < (X.regs .x10).toNat + 24) M
      (((M.setMem (X.regs .x10) 0#64).setMem (X.regs .x10 + 8#64) (Model.limbs (tot s X.x qw qs
        (min qw.length qs.length))).1).setMem (X.regs .x10 + 16#64)
        (Model.limbs (tot s X.x qw qs (min qw.length qs.length))).2) :=
    (((FrameW.refl _ M).setMem (show _ ∧ _ by omega)).setMem (ws 8 (by decide))).setMem (ws 16 (by decide))
  have hok := fun (x : Word) (hx : (X.regs .x10).toNat ≤ x.toNat ∧ x.toNat < (X.regs .x10).toNat + 24) =>
    slot_ok hH hA hl hx.1 hx.2
  refine kR _ _ ⟨fr_keepW hFr hF (fun o ho hx => (hok _ hx).1 o ho rfl) (fun a ha => .inr (.inl ha))
    (fun a ha => (hok a ha).2.2.2) (by simp only [MachineState.code_setMem]) (Tactic.rf_get_x2 ..),
    fun o ho => hF _ fun hx => (hok _ hx).1 o ho rfl, res_store hlt,
    ⟨h, lv, allocAt_frame hA hF fun a ha => (hok a ha).2.2.1, he ▸ hperm, he ▸ hfr, hhi⟩⟩ ?_
  rw [Tactic.rf_get_x13]
  exact hc1

/-- info: 'Rv64mc.ProofF.Whir.GluedEval.b7_proof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.GluedEval.b7_proof

end Rv64mc.ProofF.Whir.GluedEval
