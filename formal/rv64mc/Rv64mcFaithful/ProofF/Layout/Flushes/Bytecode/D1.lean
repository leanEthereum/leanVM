/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Bytecode.D1

  **The head vector dropped** (labels 109 to 158): the concatenation's capacity saved at `sp + 16` and its pointer
  and length read into `s1` and `s2`, `count` saved at `sp + 8`, the head `Form`'s one term (its monomial empty, so
  nothing freed), its terms' buffer `q1` and the head vector's buffer `q0` freed. The drops' snapshot `Ms` is the
  memory at the first free (`DS`), the blocks to free the head vector's then `operands`' (`own2`).

  ## Main definitions

  * `own2`, `mD`, `DS`

  ## Main results

  * `spentC_two`, `HC.stk`, `d1a`, `d1b`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Bytecode.DropDefs

namespace Rv64mc.ProofF.Layout.Flushes.Bytecode

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.Deallocate
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Drop.VecVecForm (seqB usizeB formB formsB vecB hcap hptr hlen)
open Rv64mc.GenF.Verifier.Layout.Flushes.Bytecode (Link tmpl)

/-- The blocks the drops before `counted` free: the head vector's, then `operands`'. -/
abbrev own2 (Ms : MachineState) (R0 : Reg → Word) (q0 q1 : Nat) : List Hole :=
  [⟨q1, 40⟩, ⟨q0, 24⟩] ++ formsB Ms (R0 .x13).toNat

theorem spentC_two {R0 : Reg → Word} {operands : List Form} :
    Concat.spentC (ssOf R0 operands) 2 = concatP (ssOf R0 operands) := by
  unfold Concat.spentC concatP
  rw [List.take_of_length_le (by simp)]

/-- The memory at the first free: the concatenation's capacity stored at `sp + 16`, `count` at `sp + 8`. -/
abbrev mD (M : MachineState) (top : Word) (R0 : Reg → Word) : MachineState :=
  (M.setMem (top + 18446744073709551424#64) (M.getMem (top + 18446744073709551440#64))).setMem
    (top + 18446744073709551416#64) (R0 .x11)

/-- **The drops' snapshot**: the memory at the first free, with the concatenation done (`HC` at its full cost, its
vector at `cvOf top` owning `B`), its capacity at `sp + 16`, `count` at `sp + 8`, the `Flushes` pointer at
`sp + 24`, `operands` at `a3` as at the entry. -/
structure DS (env : EnvH) (top ret : Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole) (τ : Nat)
    (operands : List Form) (obs : List Hole) (q0 q1 : Nat) (Ms : MachineState) (g : LHeap) (Ls B : List Hole) :
    Prop where
  hc : HC env top ret R0 m0 live τ (64 + concatP (ssOf R0 operands)) (B ++ [⟨q1, 40⟩, ⟨q0, 24⟩]) Ms g Ls
  vec : FormsAtH Ms (cvOf top) ([headF R0] ++ operands) B
  cap : Ms.getMem (cvOf top) = BitVec.ofNat 64 (operands.length + 1)
  s16 : Ms.getMem (top + 18446744073709551424#64) = BitVec.ofNat 64 (operands.length + 1)
  s8 : Ms.getMem (top + 18446744073709551416#64) = R0 .x11
  s24 : Ms.getMem (top + 18446744073709551432#64) = R0 .x10
  ops : FormsAtH Ms (R0 .x13) operands obs
  q0b : env.alloc.bottom ≤ q0 ∧ q0 + 24 ≤ env.alloc.top ∧ q0 % 8 = 0
  q1b : env.alloc.bottom ≤ q1 ∧ q1 + 40 ≤ env.alloc.top ∧ q1 % 8 = 0

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needP needS needC needK needD : Nat}
  {top ret : Word} {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {f : Flushes}
  {operands : List Form} {ebs obs : List Hole} {Q : State rvIsa → Prop} {rest : List Frame}

/-- **`HC` kept by stores into the frame's spill slots** (`sp` to `top - 104`). -/
theorem HC.stk {base nb : List Hole} {D : Nat} {M M' : MachineState} {g : LHeap} {lv : List Hole}
    (hC : HC env top ret R0 m0 base τ D nb M g lv) (hstk : env.stackLimit.toNat + 208 ≤ top.toNat)
    (hf : ∀ a : Word, ¬ (top.toNat - 208 ≤ a.toNat ∧ a.toNat < top.toNat - 104) → M'.getMem a = M.getMem a)
    (hs : env.Static M') (hc : M'.code = M.code) : HC env top ret R0 m0 base τ D nb M' g lv where
  mem := allocAt_keep (W := fun a => top.toNat - 208 ≤ a.toNat ∧ a.toNat < top.toNat - 104) hC.mem
    (fun a ha => hf a ha) fun a ha => by
      have := env.stat_le_stack
      have := env.layout
      have := env.alloc_ok.2.2.2.1
      constructor <;> omega
  perm := hC.perm
  new := hC.new
  hi := hC.hi
  frame := fun a ha => by
    by_cases h : top.toNat - 208 ≤ a.toNat ∧ a.toNat < top.toNat - 104
    · exact absurd (StepW.stack (by omega) (by omega)) ha
    · rw [hf a h]; exact hC.frame a ha
  saved := saved_keep (by omega) hC.saved fun a h1 h2 => hf a (by omega)
  static := hs
  code := hc.trans hC.code

set_option rv_sym.heap true in
/-- **The head `Form`'s terms and buffer** (labels 109 to 149): the concatenation's header read, `count` saved, the
one term's empty monomial skipped, the terms' buffer `q1` freed, to label 150. -/
theorem d1a (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    {q0 q1 : Nat} {g : LHeap} {lv : List Hole} {R : Reg → Word} {M : MachineState}
    (hS : SE env top ret R0 m0 live τ operands q0 q1 2 M g lv) (hR0 : RE R0 m0 top operands q0 R)
    (hk : ∀ Ms B r' M', DS env top ret R0 m0 live τ operands obs q0 q1 Ms g lv B →
      X env top m0 Ms lv (own2 Ms R0 q0 q1) (Ms.getMem (top + 18446744073709551448#64))
        (BitVec.ofNat 64 (operands.length + 1)) ([⟨q0, 24⟩] ++ formsB Ms (R0 .x13).toNat)
        (lv.diff (own2 Ms R0 q0 q1)) r' M' →
      r' .x22 = BitVec.ofNat 64 q0 → r' .x25 = m0.getMem (R0 .x13 + 8#64) →
      r' .x26 = BitVec.ofNat 64 operands.length → r' .x27 = m0.getMem (R0 .x13) →
      At p i Q ret top rest 300 r' M') :
    At p i Q ret top rest 218 R M := by
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stkD
  have hae := F.hae
  have hw := F.win
  have hal := F.al
  obtain ⟨B, hB, hC⟩ := hS.vec
  have hR := And.intro hR0.r2 (And.intro hR0.r8 (And.intro hR0.r19 (And.intro hR0.r22 hR0.r24)))
  have w0 := hS.w0
  have w8 := hS.w8
  have w16 := hS.w16
  have t0 := hS.t0
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have hq0b := hS.q0b
  have hq1b := hS.q1b
  have htp := hw.top_le
  have hhe := hw.heapEnd_le
  have hP0 : (BitVec.ofNat 64 q0).toNat = q0 := by rw [BitVec.toNat_ofNat]; omega
  have hP1 : (BitVec.ofNat 64 q1).toNat = q1 := by rw [BitVec.toNat_ofNat]; omega
  have hst := hC.static
  have hWs : WindowsH env top M := hw.after hC.code
  unfold spOf at hR
  unfold At
  rv_introT hR
  have hlim := hw.stackLimit_ge
  have e16 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := toNat_neg rfl (by omega)
  have e8 : (top + 18446744073709551416#64).toNat = top.toNat - 200 := toNat_neg rfl (by omega)
  have e24 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := toNat_neg rfl (by omega)
  have ecv : (cvOf top).toNat = top.toNat - 176 := toNat_neg rfl (by omega)
  have hfar : ∀ a : Word, a.toNat ≠ top.toNat - 192 → a.toNat ≠ top.toNat - 200 →
      (mD M top R0).getMem a = M.getMem a := fun a h1 h2 => by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e8]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e16]; omega))]
  have hC2 : HC env top ret R0 m0 live τ (64 + concatP (ssOf R0 operands)) (B ++ [⟨q1, 40⟩, ⟨q0, 24⟩])
      (mD M top R0) g lv := by
    have h := HC.stk hC (by omega) (fun a ha => hfar a (by omega) (by omega))
      (EnvH.static_setMem_stack (EnvH.static_setMem_stack hC.static (by rw [e16]; omega)) (by rw [e8]; omega))
      (by simp only [MachineState.code_setMem])
    rwa [spentC_two] at h
  have hq1lv : (⟨q1, 40⟩ : Hole) ∈ lv := hC.perm.symm.subset (by simp)
  have e448 : (top + 18446744073709551448#64).toNat = top.toNat - 168 := toNat_neg rfl (by omega)
  obtain ⟨-, hownd, -, hH0, hFo⟩ := F.pre
  have hown := F.pre.1
  have hH : HdrH live own top (R0 .x13).toNat GenF.Layouts.Vec.byteSize := F.hsp ▸ hH0
  have hobl : ∀ b ∈ obs, b ∈ live := fun b hb =>
    F.hheap.choose_spec.2.1 b (by rw [hown]; exact List.mem_append_right _ hb)
  have hlvb : ∀ b ∈ lv, b.stop ≤ env.alloc.top := fun b hb => by
    have hk := hC.mem.1.2.2.1.block b hb
    have e1 := hC.mem.1.1
    have e2 := hC.mem.1.2.1
    have := hC.mem.1.2.2.1.stop_le_hi hb
    omega
  have e13 : ∀ j, j < 24 → (R0 .x13 + BitVec.ofNat 64 j).toNat = (R0 .x13).toNat + j := fun j hj => by
    refine toNat_add_ofNat ?_
    rcases hH.2 with ⟨-, h3⟩ | ⟨b, hb, -, -, h4⟩
    · simp only [GenF.Layouts.Vec.byteSize] at h3; omega
    · have := (F.live_bound hb).2.1
      simp only [GenF.Layouts.Vec.byteSize, Hole.stop] at this h4; omega
  have hhd : ∀ y : Word, (R0 .x13).toNat ≤ y.toNat → y.toNat < (R0 .x13).toNat + 24 →
      (mD M top R0).getMem y = m0.getMem y := fun y h1 h2 => by
    have hy : y.toNat ≠ top.toNat - 192 ∧ y.toNat ≠ top.toNat - 200 := by
      rcases hH.2 with ⟨h3, -⟩ | ⟨b, hb, -, -, h4⟩
      · omega
      · have := (F.live_bound hb).2.1
        simp only [GenF.Layouts.Vec.byteSize, Hole.stop] at this h4; omega
    rw [hfar y hy.1 hy.2]
    exact F.keep_hdr hC.frame hH (fun b hb _ => hb) h1 h2
  have hob : ∀ b ∈ obs, ∀ x : Word, b.addr ≤ x.toNat → x.toNat < b.addr + b.size →
      (mD M top R0).getMem x = m0.getMem x := fun b hb x h1 h2 => by
    have hbl := hobl b hb
    have := (F.live_bound hbl).2.1
    simp only [Hole.stop] at this
    rw [hfar x (by omega) (by omega)]
    exact hC.frame x (F.not_stepW_live hbl hbl (by simp only [Hole.Mem, Hole.stop]; omega))
  have hW0 : ∀ j, j < 24 →
      ¬ ((mD M top R0).getMem (R0 .x13 + BitVec.ofNat 64 j) ≠ m0.getMem (R0 .x13 + BitVec.ofNat 64 j)) :=
    fun j hj h => h (hhd _ (by rw [e13 j hj]; omega) (by rw [e13 j hj]; omega))
  have hops : FormsAtH (mD M top R0) (R0 .x13) operands obs :=
    FormsAtH.keep (W := fun a => (mD M top R0).getMem a ≠ m0.getMem a) hFo (fun a h => not_not.1 h)
      ⟨hW0 _ (by decide), hW0 _ (by decide), hW0 _ (by decide)⟩ (fun b hb x h1 h2 h => h (hob b hb x h1 h2))
  have hfp := Rv64mc.ProofF.Layout.DropBridge.formsB_perm_of hops
  have hlvn : lv.Nodup := canon_nodup hC.mem.1.2.2.1
  have hnd2 := hC.perm.nodup_iff.1 hlvn
  have hql : ∀ c ∈ ([⟨q1, 40⟩, ⟨q0, 24⟩] : List Hole), c ∉ live := fun c hc =>
    (hC.new c (List.mem_append_right _ hc)).1
  have hn2 : ([(⟨q1, 40⟩ : Hole), ⟨q0, 24⟩] ++ formsB (mD M top R0) (R0 .x13).toNat).Nodup := by
    refine (List.Perm.append_left _ hfp).nodup_iff.2 (List.nodup_append.2 ⟨?_, ?_, ?_⟩)
    · exact (List.nodup_append.1 (List.nodup_append.1 hnd2).1).2.1
    · rw [hown] at hownd; exact (List.nodup_append.1 hownd).2.1
    · intro a ha b hb e; subst e; exact hql a ha (hobl a hb)
  have hin2 : ∀ c ∈ ([(⟨q1, 40⟩ : Hole), ⟨q0, 24⟩] ++ formsB (mD M top R0) (R0 .x13).toNat),
      c ∈ lv ∧ c ∈ ([(⟨q1, 40⟩ : Hole), ⟨q0, 24⟩] ++ formsB (mD M top R0) (R0 .x13).toNat) := fun c hc => by
    refine ⟨?_, hc⟩
    rcases List.mem_append.1 hc with h | h
    · exact hC.perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ h))
    · exact hC.perm.symm.subset (List.mem_append_right _ (hobl c (hfp.subset h)))
  have eflat : ((ssOf R0 operands).take 2).flatten = [headF R0] ++ operands := by simp [ssOf]
  rw [eflat] at hB
  have hcv16 : M.getMem (top + 18446744073709551456#64) = BitVec.ofNat 64 (operands.length + 1) := by
    obtain ⟨-, -, -, -, -, -, hl, -⟩ := hB
    have ea : cvOf top + BitVec.ofNat 64 GenF.Layouts.Vec.len = top + 18446744073709551456#64 := by
      rw [cvOf, BitVec.add_assoc]; rfl
    rw [ea] at hl
    rw [hl, List.length_append, List.length_singleton, Nat.add_comm]
  have ecvj : ∀ j, j < 24 → (cvOf top + BitVec.ofNat 64 j).toNat = top.toNat - 176 + j := fun j hj => by
    rw [toNat_add_ofNat (by rw [ecv]; omega), ecv]
  have hvec : FormsAtH (mD M top R0) (cvOf top) ([headF R0] ++ operands) B := by
    refine FormsAtH.keep (W := fun a => a.toNat = top.toNat - 192 ∨ a.toNat = top.toNat - 200) hB
      (fun a ha => hfar a (fun h => ha (.inl h)) (fun h => ha (.inr h))) ⟨?_, ?_, ?_⟩ ?_
    · simp only [GenF.Layouts.Vec.cap]; rw [ecvj 0 (by decide)]; omega
    · simp only [GenF.Layouts.Vec.ptr]; rw [ecvj 8 (by decide)]; omega
    · simp only [GenF.Layouts.Vec.len]; rw [ecvj 16 (by decide)]; omega
    · intro b hb x h1 h2
      have := hlvb b (hC.perm.symm.subset (List.mem_append_left _ (List.mem_append_left _ hb)))
      simp only [Hole.stop] at this
      omega
  rv_symTH hp stop [230] with [hL]
  rw [w8, w16]
  rv_symTH hp stop [250] through [244] with [hL]
  rw [t0]
  rv_symTH hp stop [276] through [244] with [hL]
  rw [w0]
  rv_symTH hp stop [300] with [hL] using [free_contract F.hae F.hdea g lv ⟨q1, 40⟩]
  all_goals try (exfalso; exact hc rfl)
  · exact freePre_intro hC2.mem hq1lv rfl hP1 rfl (show alignSize 40 = 40 by decide)
  · obtain ⟨hSt, hHS', -⟩ := site_step F (Ms := mD M top R0) (fun _ _ => rfl) (fun _ _ => rfl) hC2.code hC2.mem hn2 hin2
      rfl (fun c hc _ => hc) (fun _ _ _ _ => rfl) (hf := hret1_14) (hpost := hret1_16) (hS1 := hret1_15)
      (hc1 := hret1_17) (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2, spOf])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact hP1)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; decide)
    refine hk _ B _ _ ⟨hC2, hvec, ?_, ?_, ?_, ?_, hops, hq0b, hq1b⟩
      ⟨hSt _ rfl rfl rfl (hfar _ (by rw [e448]; omega) (by rw [e448]; omega)).symm hcv16, hHS'⟩ rfl hR0.r25 hR0.r26
      hR0.r27
    · rw [hfar (cvOf top) (by rw [ecv]; omega) (by rw [ecv]; omega)]; exact hS.cap
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e8, e16]; omega)), MachineState.getMem_setMem_eq]
      exact hS.cap
    · rw [MachineState.getMem_setMem_eq]
    · rw [hfar _ (by rw [e24]; omega) (by rw [e24]; omega)]; exact hS.s24

set_option rv_sym.heap true in
/-- **The head vector's buffer** (labels 150 to 163): `q0` freed, then to label 205 if `operands` is empty, else to
the outer loop's head (label 164) with its index zero. -/
theorem d1b (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    {q0 q1 : Nat} {Ms : MachineState} {lv : List Hole} {k9 k18 : Word} {r : Reg → Word} {M : MachineState}
    (hq0 : q0 + 24 ≤ env.alloc.top)
    (hX : X env top m0 Ms lv (own2 Ms R0 q0 q1) k9 k18 ([⟨q0, 24⟩] ++ formsB Ms (R0 .x13).toNat)
      (lv.diff (own2 Ms R0 q0 q1)) r M)
    (h22 : r .x22 = BitVec.ofNat 64 q0) (h25 : r .x25 = m0.getMem (R0 .x13 + 8#64))
    (h26 : r .x26 = BitVec.ofNat 64 operands.length) (h27 : r .x27 = m0.getMem (R0 .x13))
    (hk : ∀ pc r' M', (pc = 410 ∧ BitVec.ofNat 64 operands.length = 0#64 ∨
        pc = 328 ∧ BitVec.ofNat 64 operands.length ≠ 0#64 ∧ r' .x23 = 0#64) →
      X env top m0 Ms lv (own2 Ms R0 q0 q1) k9 k18 (formsB Ms (R0 .x13).toNat) (lv.diff (own2 Ms R0 q0 q1)) r' M' →
      r' .x25 = m0.getMem (R0 .x13 + 8#64) → r' .x26 = BitVec.ofNat 64 operands.length →
      r' .x27 = m0.getMem (R0 .x13) → At p i Q ret top rest pc r' M') :
    At p i Q ret top rest 300 r M := by
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stkD
  have hw := F.win
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  obtain ⟨⟨h2, h8, h24, h9, h18, hfr, hF, hS, hcode⟩, hHS⟩ := hX
  obtain ⟨h, lv', hat, hn, hin, hd, hlo, hkp⟩ := id hHS
  have hP0 : (BitVec.ofNat 64 q0).toNat = q0 := by rw [BitVec.toNat_ofNat]; omega
  have hR := And.intro h2 (And.intro h8 (And.intro h22 (And.intro h24 h26)))
  unfold spOf at hR
  unfold At
  rv_introT hR
  rv_symTH hp stop [410, 328] with [hL] using [free_contract F.hae F.hdea h lv' ⟨q0, 24⟩]
  · exact freePre_intro hat (hin _ (List.mem_cons_self ..)).1 rfl hP0 rfl (show alignSize 24 = 24 by decide)
  all_goals
    obtain ⟨hSt, hHS', -⟩ := site_step F hfr hF hcode hat hn hin hd hlo hkp (hf := hret1_14) (hpost := hret1_16)
      (hS1 := hret1_15) (hc1 := hret1_17) (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2, spOf])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact hP0)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; decide)
  · exact hk _ _ _ (.inl ⟨rfl, hc⟩) ⟨hSt _ rfl rfl rfl h9 h18, hHS'⟩ h25 rfl h27
  · exact hk _ _ _ (.inr ⟨rfl, hc, rfl⟩) ⟨hSt _ rfl rfl rfl h9 h18, hHS'⟩ h25 rfl h27

end Rv64mc.ProofF.Layout.Flushes.Bytecode

/--
info: 'Rv64mc.ProofF.Layout.Flushes.Bytecode.d1a' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Flushes.Bytecode.d1a

/--
info: 'Rv64mc.ProofF.Layout.Flushes.Bytecode.d1b' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Flushes.Bytecode.d1b
