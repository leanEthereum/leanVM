/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Bytecode.D2

  **`operands` dropped** (labels 162 to 216): each `Form` of the moved `Vec<Form>` consumed (the index `s7`, its
  length `s10`, its pointer `s9`, its capacity `s11`, the `Form`'s address `s5`, its terms' pointer `s4`): each term's
  monomial freed where its capacity is not zero (the cursor `s6` the term's address plus 8, `s3` the end), then the
  terms' buffer where its capacity is not zero; then the vector's buffer where its capacity is not zero. The heap's
  state is `HS` over the drops' snapshot `Ms`, the blocks to free `formsB Ms a3` in the order the code frees them.

  ## Main definitions

  * `CurT`, `HT`, `NT`, `Same`, `CurF`, `HF`, `HB`, `NF`

  ## Main results

  * `freeT`, `nextT`, `loopT`: the terms' loop (labels 177 to 190)
  * `formHead`, `formBuf`, `formNext`, `formLoop`: the `Form`s' loop (labels 162 to 204)
  * `bufO`: the vector's buffer (labels 205 to 216)
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Bytecode.D1
import Rv64mcFaithful.ProofF.Drop.DropGlueVecVecForm.Mid

namespace Rv64mc.ProofF.Layout.Flushes.Bytecode

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.Deallocate
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Drop.VecVecForm (seqB usizeB formB formsB vecB hcap hptr hlen formOk)
open Rv64mc.ProofF.Layout (DropBridge.ofNat_toNat DropBridge.ofNat_add DropBridge.vec_header DropBridge.formsOk_of)
open Rv64mc.GenF.Verifier.Layout.Flushes.Bytecode (Link tmpl)

namespace VV
export Rv64mc.ProofF.Drop.VecVecForm (rd toNat_addc word_eq win8 sh43 sh53 formB_pos)
end VV

/-- The terms' cursor: `cnt` terms left from `c` (`s6` at `c + 8`, `s3` the end), inside the terms' buffer `T`,
which is freed later. -/
def CurT (T : Hole) (later : List Hole) (c cnt : Nat) (r : Reg → Word) : Prop :=
  (r .x22).toNat = c + 8 ∧ (r .x19).toNat = c + 8 + 40 * cnt ∧ c % 8 = 0 ∧ T ∈ later ∧ T.addr ≤ c ∧
    c + 40 * cnt ≤ T.stop

/-- The terms' loop's head (label 179): the term at `c` and `cnt - 1` after it left. -/
def HT (env : EnvH) (top : Word) (m0 Ms : MachineState) (Ls ow : List Hole) (k9 k18 : Word) (T : Hole)
    (later fin : List Hole) (c cnt : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  St env top m0 Ms Ls ow k9 k18 r M ∧ CurT T later c cnt r ∧ 0 < cnt ∧
    HS env Ls ow Ms M (seqB (usizeB Ms) c 40 cnt ++ later) fin

/-- The term at `c` freed, the terms' loop's back edge (label 177). -/
def NT (env : EnvH) (top : Word) (m0 Ms : MachineState) (Ls ow : List Hole) (k9 k18 : Word) (T : Hole)
    (later fin : List Hole) (c cnt : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  St env top m0 Ms Ls ow k9 k18 r M ∧ CurT T later c cnt r ∧ 0 < cnt ∧
    HS env Ls ow Ms M (seqB (usizeB Ms) (c + 40) 40 (cnt - 1) ++ later) fin

/-- The `Form`s' loop's registers, kept by the terms' loop. -/
def Same (r r' : Reg → Word) : Prop :=
  r' .x20 = r .x20 ∧ r' .x21 = r .x21 ∧ r' .x23 = r .x23 ∧ r' .x25 = r .x25 ∧ r' .x26 = r .x26 ∧ r' .x27 = r .x27

theorem Same.refl (r : Reg → Word) : Same r r := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Same.trans {r r' r'' : Reg → Word} (h : Same r r') (h' : Same r' r'') : Same r r'' := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h'
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩

/-- The `Form`s' loop's fixed registers: the vector's pointer, length and capacity. -/
def RO (k25 k26 k27 : Word) (r : Reg → Word) : Prop := r .x25 = k25 ∧ r .x26 = k26 ∧ r .x27 = k27

/-- The `Form`s' cursor: `cnt` left from `f` (`k25 + 24 s7`, `k26` the length), inside the buffer `B`, freed later;
each a `Form` whose length is within its capacity. -/
def CurF (Ms : MachineState) (k25 k26 : Word) (B : Hole) (later : List Hole) (f cnt : Nat) (r : Reg → Word) :
    Prop :=
  k25.toNat + 24 * (r .x23).toNat = f ∧ (r .x23).toNat + cnt = k26.toNat ∧ f % 8 = 0 ∧ B ∈ later ∧ B.addr ≤ f ∧
    f + 24 * cnt ≤ B.stop ∧ ∀ j < cnt, formOk Ms (f + 24 * j)

/-- The `Form`s' loop's head (label 164): the `Form` at `f` and `cnt - 1` after it left. -/
def HF (env : EnvH) (top : Word) (m0 Ms : MachineState) (Ls ow : List Hole) (k9 k18 k25 k26 k27 : Word) (B : Hole)
    (later fin : List Hole) (f cnt : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  St env top m0 Ms Ls ow k9 k18 r M ∧ RO k25 k26 k27 r ∧ CurF Ms k25 k26 B later f cnt r ∧ 0 < cnt ∧
    HS env Ls ow Ms M (seqB (formB Ms) f 24 cnt ++ later) fin

/-- A `Form`'s terms freed, its buffer left (label 191): its address in `s5`, its terms' pointer in `s4`. -/
def HB (env : EnvH) (top : Word) (m0 Ms : MachineState) (Ls ow : List Hole) (k9 k18 k25 k26 k27 : Word) (B : Hole)
    (later fin : List Hole) (f cnt : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  St env top m0 Ms Ls ow k9 k18 r M ∧ RO k25 k26 k27 r ∧ CurF Ms k25 k26 B later f cnt r ∧ 0 < cnt ∧
    (r .x21).toNat = f ∧ (r .x20).toNat = hptr Ms f ∧
    HS env Ls ow Ms M (oldBlocks (hcap Ms f) (hptr Ms f) 40 ++ (seqB (formB Ms) (f + 24) 24 (cnt - 1) ++ later)) fin

/-- A `Form` freed, the `Form`s' loop's back edge (label 162). -/
def NF (env : EnvH) (top : Word) (m0 Ms : MachineState) (Ls ow : List Hole) (k9 k18 k25 k26 k27 : Word) (B : Hole)
    (later fin : List Hole) (f cnt : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  St env top m0 Ms Ls ow k9 k18 r M ∧ RO k25 k26 k27 r ∧ CurF Ms k25 k26 B later f cnt r ∧ 0 < cnt ∧
    HS env Ls ow Ms M (seqB (formB Ms) (f + 24) 24 (cnt - 1) ++ later) fin

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needP needS needC needK needD : Nat}
  {top ret : Word} {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {f : Flushes}
  {operands : List Form} {ebs obs : List Hole} {Q : State rvIsa → Prop} {rest : List Frame}
  {Ms : MachineState} {Ls ow : List Hole} {k9 k18 : Word}

set_option rv_sym.heap true in
/-- **One term** (label 179 to 177): its monomial's buffer freed where its capacity is not zero. -/
theorem freeT (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    {T : Hole} {later fin : List Hole} {c cnt : Nat} {r : Reg → Word} {M : MachineState}
    (hH : HT env top m0 Ms Ls ow k9 k18 T later fin c cnt r M)
    (hk : ∀ r' M', NT env top m0 Ms Ls ow k9 k18 T later fin c cnt r' M' → r' .x19 = r .x19 → Same r r' →
      At p i Q ret top rest 354 r' M') :
    At p i Q ret top rest 358 r M := by
  obtain ⟨⟨h2, h8, h24, h9, h18, hfr, hF, hS, hcode⟩, ⟨h22, h19, hc8, hT, hTa, hTs⟩, hcnt, hHS⟩ := hH
  obtain ⟨h, lv, hat, hn, hin, hd, hlo, hkp⟩ := id hHS
  have hTb := hs_block F.hae hHS (b := T) (by simp [hT])
  simp only [Hole.stop] at hTs
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stkD
  have hw := F.win
  have hal := F.al
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have hWs : WindowsH env top M := hw.after hcode
  have he0 : r .x22 + 0xfffffffffffffff8#64 = BitVec.ofNat 64 c := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, h22, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have he8 : r .x22 = BitVec.ofNat 64 (c + 8) := by
    apply BitVec.eq_of_toNat_eq; rw [h22, BitVec.toNat_ofNat]; omega
  have hw0 : inWindow (r .x22 + 0xfffffffffffffff8#64) 8 = true := by
    rw [he0, inWindow_iff, BitVec.toNat_ofNat]; omega
  have hw8 : inWindow (r .x22) 8 = true := by rw [he8, inWindow_iff, BitVec.toNat_ofNat]; omega
  have hkp0 : M.getMem (BitVec.ofNat 64 c) = Ms.getMem (BitVec.ofNat 64 c) :=
    hs_read hHS (c := T) (by simp [hT]) (by simp only [Hole.Mem, Hole.stop, BitVec.toNat_ofNat]; omega)
  have hkp8 : M.getMem (BitVec.ofNat 64 (c + 8)) = Ms.getMem (BitVec.ofNat 64 (c + 8)) :=
    hs_read hHS (c := T) (by simp [hT]) (by simp only [Hole.Mem, Hole.stop, BitVec.toNat_ofNat]; omega)
  have hR := And.intro h2 (And.intro h8 h24)
  unfold spOf at hR
  unfold At
  rv_introT hR
  rv_symTH hp stop [354] with [hL] using [free_contract F.hae F.hdea h lv
    ⟨(Ms.getMem (BitVec.ofNat 64 (c + 8))).toNat, alignSize (8 * (Ms.getMem (BitVec.ofNat 64 c)).toNat)⟩]
  · exact hw0
  · -- no buffer: nothing freed
    have hz : Ms.getMem (BitVec.ofNat 64 c) = 0#64 := by rw [← hkp0, ← he0]; exact hc
    have hu : usizeB Ms c = [] := by simp [usizeB, oldBlocks, hcap, memNat, hz]
    rw [Memory.seqB_pos hcnt, hu, List.nil_append] at hHS
    exact hk _ _ ⟨⟨rfl, rfl, rfl, h9, h18, hfr, hF, hS, hcode⟩, ⟨h22, h19, hc8, hT, hTa, hTs⟩, hcnt, hHS⟩ rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact hw8
  all_goals
    have hz : Ms.getMem (BitVec.ofNat 64 c) ≠ 0#64 := by rw [← hkp0, ← he0]; exact hc
    have hu : usizeB Ms c = [⟨(Ms.getMem (BitVec.ofNat 64 (c + 8))).toNat,
        alignSize (8 * (Ms.getMem (BitVec.ofNat 64 c)).toNat)⟩] := by
      have : (Ms.getMem (BitVec.ofNat 64 c)).toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq h)
      simp only [usizeB, oldBlocks, hcap, hptr, memNat, this, ite_false]
    rw [Memory.seqB_pos hcnt, hu, List.singleton_append] at hn hin hd
    have hbl := (hin _ (List.mem_cons_self ..)).1
    have hsh : (Ms.getMem (BitVec.ofNat 64 c) <<< 3).toNat = 8 * (Ms.getMem (BitVec.ofNat 64 c)).toNat := by
      have hbk := alloc_block_bd F.hae hat hbl
      have hsz := le_alignSize (8 * (Ms.getMem (BitVec.ofNat 64 c)).toNat)
      simp only at hbk
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
    have h11 : (M.getMem (r .x22)).toNat = (Ms.getMem (BitVec.ofNat 64 (c + 8))).toNat := by rw [he8, hkp8]
    have h13 : alignSize (M.getMem (r .x22 + 0xfffffffffffffff8#64) <<< 3).toNat =
        alignSize (8 * (Ms.getMem (BitVec.ofNat 64 c)).toNat) := by
      rw [he0, hkp0, hsh]
  · exact freePre_intro hat hbl rfl h11 rfl h13
  · obtain ⟨hSt, hHS', -⟩ := site_step F hfr hF hcode hat hn hin hd hlo hkp (hf := hret1_14) (hpost := hret1_16)
      (hS1 := hret1_15) (hc1 := hret1_17) (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2, spOf])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact h11)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    exact hk _ _ ⟨hSt _ rfl rfl rfl h9 h18, ⟨h22, h19, hc8, hT, hTa, hTs⟩, hcnt, hHS'⟩ rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option rv_sym.heap true in
/-- **The terms' cursor** (label 177): to the next term (label 179) or out (label 191). -/
theorem nextT (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    {T : Hole} {later fin : List Hole} {c cnt : Nat} {r : Reg → Word} {M : MachineState}
    (hN : NT env top m0 Ms Ls ow k9 k18 T later fin c cnt r M)
    (hb : ∀ r' M', HT env top m0 Ms Ls ow k9 k18 T later fin (c + 40) (cnt - 1) r' M' → Same r r' →
      At p i Q ret top rest 358 r' M')
    (hx : ∀ r' M', X env top m0 Ms Ls ow k9 k18 later fin r' M' → Same r r' → At p i Q ret top rest 382 r' M') :
    At p i Q ret top rest 354 r M := by
  obtain ⟨⟨h2, h8, h24, h9, h18, hfr, hF, hS, hcode⟩, hC, hcnt, hHS⟩ := hN
  have hp := F.hp
  have hR := And.intro h2 (And.intro h8 h24)
  have hC' : True → CurT T later c cnt r := fun _ => hC
  have hcnt' : True → 0 < cnt := fun _ => hcnt
  have he : True → (r .x22 + 40#64).toNat = c + 40 + 8 := fun _ => by
    obtain ⟨h22, h19, -⟩ := hC
    have := (r .x19).isLt
    rw [BitVec.toNat_add, h22, BitVec.toNat_ofNat]; omega
  clear hC hcnt
  unfold At
  rv_introT hR
  rv_symTH hp stop [358, 382]
  · -- the last term: out
    obtain ⟨h22, h19, hc8, hT, hTa, hTs⟩ := hC' trivial
    have hcnt := hcnt' trivial
    have e := congrArg BitVec.toNat hc
    rw [he trivial, h19] at e
    clear hc
    have h1 : cnt - 1 = 0 := by omega
    rw [h1] at hHS
    simp only [seqB, List.nil_append] at hHS
    exact hx _ _ ⟨⟨rfl, rfl, rfl, h9, h18, hfr, hF, hS, hcode⟩, hHS⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · -- the next term
    obtain ⟨h22, h19, hc8, hT, hTa, hTs⟩ := hC' trivial
    have hcnt := hcnt' trivial
    have e := he trivial
    have hne : cnt ≠ 1 := fun h1 => hc (BitVec.eq_of_toNat_eq (by rw [e, h19, h1]))
    clear hc
    exact hb _ _ ⟨⟨rfl, rfl, rfl, h9, h18, hfr, hF, hS, hcode⟩,
      ⟨e, by show (r .x19).toNat = _; rw [h19]; omega, by omega, hT, by omega, by omega⟩, by omega, hHS⟩
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The terms' loop**: from label 179 with `cnt` terms left, every monomial freed, out at label 191. -/
theorem loopT (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    {T : Hole} {later fin : List Hole} :
    ∀ (cnt c : Nat) (r : Reg → Word) (M : MachineState), HT env top m0 Ms Ls ow k9 k18 T later fin c cnt r M →
      (∀ r' M', X env top m0 Ms Ls ow k9 k18 later fin r' M' → Same r r' → At p i Q ret top rest 382 r' M') →
      At p i Q ret top rest 358 r M
  | 0, _, _, _, hH, _ => absurd hH.2.2.1 (by omega)
  | cnt + 1, c, r, M, hH, hx =>
    freeT F hH fun r₁ M₁ hN _ hs₁ => nextT F hN
      (fun r₂ M₂ hH₂ hs₂ => loopT F cnt (c + 40) r₂ M₂ hH₂ fun r₃ M₃ hX hs₃ =>
        hx r₃ M₃ hX ((hs₁.trans hs₂).trans hs₃))
      fun r₂ M₂ hX hs₂ => hx r₂ M₂ hX (hs₁.trans hs₂)

set_option rv_sym.heap true in
/-- **A `Form`** (label 164): its header read, its terms freed by the terms' loop, to label 191. -/
theorem formHead (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    {k25 k26 k27 : Word} {B : Hole} {later fin : List Hole} {fa cnt : Nat} {r : Reg → Word} {M : MachineState}
    (hH : HF env top m0 Ms Ls ow k9 k18 k25 k26 k27 B later fin fa cnt r M)
    (hk : ∀ r' M', HB env top m0 Ms Ls ow k9 k18 k25 k26 k27 B later fin fa cnt r' M' →
      At p i Q ret top rest 382 r' M') :
    At p i Q ret top rest 328 r M := by
  obtain ⟨⟨h2, h8, h24, h9, h18, hfr, hF, hS, hcode⟩, ⟨h25, h26, h27⟩, hC, hcnt, hHS⟩ := hH
  have hC' := hC
  obtain ⟨hc23, hc26, hf8, hB, hBa, hBs, hok⟩ := hC
  have hBb := hs_block F.hae hHS (List.mem_append_right _ hB)
  simp only [Hole.stop] at hBs
  have h23 : (r .x23).toNat < 2 ^ 40 := by omega
  have hX : (r .x25 + (r .x23 <<< 4 + r .x23 <<< 3)).toNat = fa := by
    rw [BitVec.toNat_add, VV.sh43 h23, h25]; omega
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stkD
  have hw := F.win
  have hal := F.al
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have hWs : WindowsH env top M := hw.after hcode
  have hw16 : inWindow (r .x25 + (r .x23 <<< 4 + r .x23 <<< 3) + 16#64) 8 = true :=
    VV.win8 (VV.toNat_addc hX (by omega)) (by omega) (by omega)
  have hw8 : inWindow (r .x25 + (r .x23 <<< 4 + r .x23 <<< 3) + 8#64) 8 = true :=
    VV.win8 (VV.toNat_addc hX (by omega)) (by omega) (by omega)
  have hR := And.intro h2 (And.intro h8 h24)
  unfold spOf at hR
  unfold At
  rv_introT hR
  rv_symTH hp stop [358, 382]
  · exact hw16
  · exact hw8
  all_goals
    have hLd : M.getMem (r .x25 + (r .x23 <<< 4 + r .x23 <<< 3) + 16#64) = Ms.getMem (BitVec.ofNat 64 (fa + 16)) :=
      VV.rd hHS (List.mem_append_right _ hB) (VV.toNat_addc hX (by omega)) (by omega) (by omega)
    have hPd : M.getMem (r .x25 + (r .x23 <<< 4 + r .x23 <<< 3) + 8#64) = Ms.getMem (BitVec.ofNat 64 (fa + 8)) :=
      VV.rd hHS (List.mem_append_right _ hB) (VV.toNat_addc hX (by omega)) (by omega) (by omega)
    rw [Memory.seqB_pos hcnt] at hHS
    have hok0 := hok 0 hcnt
    simp only [Nat.mul_zero, Nat.add_zero] at hok0
  · -- no terms: to the terms' buffer
    have hl : hlen Ms fa = 0 := by
      show (Ms.getMem (BitVec.ofNat 64 (fa + 16))).toNat = 0; rw [← hLd, hc]; rfl
    clear hc
    have e : formB Ms fa = oldBlocks (hcap Ms fa) (hptr Ms fa) 40 := by simp [formB, vecB, hl, seqB]
    rw [e, List.append_assoc] at hHS
    exact hk _ _ ⟨⟨rfl, rfl, rfl, h9, h18, hfr, hF, hS, hcode⟩, ⟨h25, h26, h27⟩, hC', hcnt, hX,
      by show (M.getMem _).toNat = _; rw [hPd]; rfl, hHS⟩
  · -- the terms, by the terms' loop
    have hl : 0 < hlen Ms fa := by
      have : Ms.getMem (BitVec.ofNat 64 (fa + 16)) ≠ 0#64 := by rw [← hLd]; exact hc
      exact Nat.pos_of_ne_zero fun h => this (BitVec.eq_of_toNat_eq h)
    clear hc
    have hL' : (M.getMem (r .x25 + (r .x23 <<< 4 + r .x23 <<< 3) + 16#64)).toNat = hlen Ms fa := by rw [hLd]; rfl
    have hP' : (M.getMem (r .x25 + (r .x23 <<< 4 + r .x23 <<< 3) + 8#64)).toNat = hptr Ms fa := by rw [hPd]; rfl
    rw [VV.formB_pos hok0 hl] at hHS
    simp only [List.append_assoc, List.singleton_append] at hHS
    have hTb := hs_block F.hae hHS (b := ⟨hptr Ms fa, alignSize (40 * hcap Ms fa)⟩) (by simp)
    simp only at hTb
    have hsz := le_alignSize (40 * hcap Ms fa)
    unfold formOk at hok0
    refine loopT F (hlen Ms fa) (hptr Ms fa) _ _ ⟨⟨rfl, rfl, rfl, h9, h18, hfr, hF, hS, hcode⟩,
      ⟨VV.toNat_addc hP' (by omega), ?_, by omega, List.mem_cons_self .., le_refl _, by simp only [Hole.stop]; omega⟩,
      hl, hHS⟩ fun r' M' hX3 hs => ?_
    · show ((_ : Word) + 8#64 + ((_ : Word) <<< 5 + (_ : Word) <<< 3)).toNat = _
      rw [BitVec.toNat_add, VV.toNat_addc hP' (by omega), VV.sh53 (by rw [hL']; omega), hL']; omega
    · obtain ⟨s20, s21, s23, s25, s26, s27⟩ := hs
      have e : oldBlocks (hcap Ms fa) (hptr Ms fa) 40 = [⟨hptr Ms fa, alignSize (40 * hcap Ms fa)⟩] := by
        simp [oldBlocks, show hcap Ms fa ≠ 0 by omega]
      refine hk r' M' ⟨hX3.1, ⟨s25.trans h25, s26.trans h26, s27.trans h27⟩, ?_, hcnt, by rw [s21]; exact hX,
        by rw [s20]; exact hP', by rw [e]; exact hX3.2⟩
      unfold CurF; rw [s23]; exact hC'

set_option rv_sym.heap true in
/-- **A `Form`'s terms' buffer** (label 191), freed where its capacity is not zero, to label 162. -/
theorem formBuf (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    {k25 k26 k27 : Word} {B : Hole} {later fin : List Hole} {fa cnt : Nat} {r : Reg → Word} {M : MachineState}
    (hH : HB env top m0 Ms Ls ow k9 k18 k25 k26 k27 B later fin fa cnt r M)
    (hk : ∀ r' M', NF env top m0 Ms Ls ow k9 k18 k25 k26 k27 B later fin fa cnt r' M' →
      At p i Q ret top rest 324 r' M') :
    At p i Q ret top rest 382 r M := by
  obtain ⟨⟨h2, h8, h24, h9, h18, hfr, hF, hS, hcode⟩, ⟨h25, h26, h27⟩, hC, hcnt, h21, h20, hHS⟩ := hH
  have hC' := hC
  obtain ⟨hc23, hc26, hf8, hB, hBa, hBs, hok⟩ := hC
  obtain ⟨h, lv, hat, hn, hin, hd, hlo, hkp⟩ := id hHS
  have hBm : B ∈ oldBlocks (hcap Ms fa) (hptr Ms fa) 40 ++ (seqB (formB Ms) (fa + 24) 24 (cnt - 1) ++ later) :=
    List.mem_append_right _ (List.mem_append_right _ hB)
  have hBb := hs_block F.hae hHS hBm
  simp only [Hole.stop] at hBs
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stkD
  have hw := F.win
  have hal := F.al
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have hWs : WindowsH env top M := hw.after hcode
  have hw0 : inWindow (r .x21) 8 = true := VV.win8 h21 (by omega) (by omega)
  have hR := And.intro h2 (And.intro h8 h24)
  unfold spOf at hR
  unfold At
  rv_introT hR
  rv_symTH hp stop [324] with [hL] using [free_contract F.hae F.hdea h lv
    ⟨hptr Ms fa, alignSize (40 * hcap Ms fa)⟩]
  · exact hw0
  all_goals have hk0 : M.getMem (r .x21) = Ms.getMem (BitVec.ofNat 64 fa) := VV.rd hHS hBm h21 hBa (by omega)
  · -- no buffer: nothing freed
    have hz : hcap Ms fa = 0 := by
      show (Ms.getMem (BitVec.ofNat 64 fa)).toNat = 0; rw [← hk0, hc]; rfl
    rw [show oldBlocks (hcap Ms fa) (hptr Ms fa) 40 = [] by simp [oldBlocks, hz], List.nil_append] at hHS
    exact hk _ _ ⟨⟨rfl, rfl, rfl, h9, h18, hfr, hF, hS, hcode⟩, ⟨h25, h26, h27⟩, hC', hcnt, hHS⟩
  all_goals
    have hz : hcap Ms fa ≠ 0 := fun h => hc (by
      apply BitVec.eq_of_toNat_eq; rw [hk0]; exact h)
    rw [show oldBlocks (hcap Ms fa) (hptr Ms fa) 40 = [⟨hptr Ms fa, alignSize (40 * hcap Ms fa)⟩] by
      simp [oldBlocks, hz], List.singleton_append] at hn hin hd
    have hbl := (hin _ (List.mem_cons_self ..)).1
    have hbk := alloc_block_bd F.hae hat hbl
    simp only at hbk
    have hsz := le_alignSize (40 * hcap Ms fa)
    have h13 : alignSize (M.getMem (r .x21) <<< 5 + M.getMem (r .x21) <<< 3).toNat =
        alignSize (40 * hcap Ms fa) := by
      rw [VV.sh53 (by rw [hk0]; show hcap Ms fa < _; omega), hk0]; rfl
  · exact freePre_intro hat hbl rfl h20 rfl h13
  · obtain ⟨hSt, hHS', -⟩ := site_step F hfr hF hcode hat hn hin hd hlo hkp (hf := hret1_14) (hpost := hret1_16)
      (hS1 := hret1_15) (hc1 := hret1_17) (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2, spOf])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact h20)
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    exact hk _ _ ⟨hSt _ rfl rfl rfl h9 h18, ⟨h25, h26, h27⟩, hC', hcnt, hHS'⟩

/-- **The `Form`s' index** (label 162): to the next `Form` (label 164) or out (label 205). -/
theorem formNext (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    {k25 k26 k27 : Word} {B : Hole} {later fin : List Hole} {fa cnt : Nat} {r : Reg → Word} {M : MachineState}
    (hN : NF env top m0 Ms Ls ow k9 k18 k25 k26 k27 B later fin fa cnt r M)
    (hb : ∀ r' M', HF env top m0 Ms Ls ow k9 k18 k25 k26 k27 B later fin (fa + 24) (cnt - 1) r' M' →
      At p i Q ret top rest 328 r' M')
    (hx : ∀ r' M', X env top m0 Ms Ls ow k9 k18 later fin r' M' → RO k25 k26 k27 r' →
      At p i Q ret top rest 410 r' M') :
    At p i Q ret top rest 324 r M := by
  obtain ⟨⟨h2, h8, h24, h9, h18, hfr, hF, hS, hcode⟩, ⟨h25, h26, h27⟩, hC, hcnt, hHS⟩ := hN
  have hp := F.hp
  have hR := And.intro h2 (And.intro h8 h24)
  have he : True → (r .x23 + 1#64).toNat = (r .x23).toNat + 1 := fun _ => by
    obtain ⟨-, h26', -⟩ := hC
    have := k26.isLt
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hC' : True → CurF Ms k25 k26 B later fa cnt r := fun _ => hC
  have hcnt' : True → 0 < cnt := fun _ => hcnt
  have h26' : True → r .x26 = k26 := fun _ => h26
  clear hC hcnt
  unfold At
  rv_introT hR
  rv_symTH hp stop [328, 410]
  · -- the last `Form`: out
    obtain ⟨h23, hc26, hf8, hB, hBa, hBs, hok⟩ := hC' trivial
    have hcnt := hcnt' trivial
    have e := congrArg BitVec.toNat hc
    rw [he trivial, h26' trivial] at e
    clear hc
    have h1 : cnt - 1 = 0 := by omega
    rw [h1] at hHS
    simp only [seqB, List.nil_append] at hHS
    exact hx _ _ ⟨⟨rfl, rfl, rfl, h9, h18, hfr, hF, hS, hcode⟩, hHS⟩ ⟨h25, h26, h27⟩
  · -- the next `Form`
    obtain ⟨h23, hc26, hf8, hB, hBa, hBs, hok⟩ := hC' trivial
    have hcnt := hcnt' trivial
    have e := he trivial
    have hne : cnt ≠ 1 := fun h1 => hc (by rw [h26' trivial]; exact BitVec.eq_of_toNat_eq (by rw [e]; omega))
    clear hc
    simp only [Hole.stop] at hBs
    refine hb _ _ ⟨⟨rfl, rfl, rfl, h9, h18, hfr, hF, hS, hcode⟩, ⟨h25, h26, h27⟩, ⟨?_, ?_, by omega, hB, by omega,
      by simp only [Hole.stop]; omega, fun j hj => ?_⟩, by omega, hHS⟩
    · show k25.toNat + 24 * (r .x23 + 1#64).toNat = _; rw [e]; omega
    · show (r .x23 + 1#64).toNat + _ = k26.toNat; rw [e]; omega
    · have := hok (j + 1) (by omega)
      rwa [show fa + 24 * (j + 1) = fa + 24 + 24 * j by ring] at this

/-- **The `Form`s' loop**: from label 164 with `cnt` `Form`s left, every `Form` freed, out at label 205. -/
theorem formLoop (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    {k25 k26 k27 : Word} {B : Hole} {later fin : List Hole} :
    ∀ (cnt fa : Nat) (r : Reg → Word) (M : MachineState),
      HF env top m0 Ms Ls ow k9 k18 k25 k26 k27 B later fin fa cnt r M →
      (∀ r' M', X env top m0 Ms Ls ow k9 k18 later fin r' M' → RO k25 k26 k27 r' →
        At p i Q ret top rest 410 r' M') →
      At p i Q ret top rest 328 r M
  | 0, _, _, _, hH, _ => absurd hH.2.2.2.1 (by omega)
  | cnt + 1, fa, r, M, hH, hx =>
    formHead F hH fun r₁ M₁ hB => formBuf F hB fun r₂ M₂ hN => formNext F hN
      (fun r₃ M₃ hH₃ => formLoop F cnt (fa + 24) r₃ M₃ hH₃ hx) hx

set_option rv_sym.heap true in
/-- **The vector's buffer** (label 205), freed where its capacity `k27` is not zero, to label 217. -/
theorem bufO (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    {k25 k26 k27 : Word} {fin : List Hole} {r : Reg → Word} {M : MachineState}
    (hX : X env top m0 Ms Ls ow k9 k18 (oldBlocks k27.toNat k25.toNat 24) fin r M) (hRO : RO k25 k26 k27 r)
    (hk : ∀ r' M', X env top m0 Ms Ls ow k9 k18 [] fin r' M' → At p i Q ret top rest 434 r' M') :
    At p i Q ret top rest 410 r M := by
  obtain ⟨⟨h2, h8, h24, h9, h18, hfr, hF, hS, hcode⟩, hHS⟩ := hX
  obtain ⟨h25, h26, h27⟩ := hRO
  obtain ⟨h, lv, hat, hn, hin, hd, hlo, hkp⟩ := id hHS
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stkD
  have hw := F.win
  have hal := F.al
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env hw
  have hWs : WindowsH env top M := hw.after hcode
  have hR := And.intro h2 (And.intro h8 (And.intro h24 (And.intro h25 h27)))
  unfold spOf at hR
  unfold At
  rv_introT hR
  rv_symTH hp stop [434] with [hL] using [free_contract F.hae F.hdea h lv ⟨k25.toNat, alignSize (24 * k27.toNat)⟩]
  · -- no buffer: nothing freed
    have h0 : k27.toNat = 0 := by rw [hc]; rfl
    rw [show oldBlocks k27.toNat k25.toNat 24 = [] by simp [oldBlocks, h0]] at hHS
    exact hk _ _ ⟨⟨rfl, rfl, rfl, h9, h18, hfr, hF, hS, hcode⟩, hHS⟩
  all_goals
    have hz : k27.toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    rw [show oldBlocks k27.toNat k25.toNat 24 = [⟨k25.toNat, alignSize (24 * k27.toNat)⟩] by
      simp [oldBlocks, hz]] at hn hin hd
    have hbl := (hin _ (List.mem_cons_self ..)).1
    have hbk := alloc_block_bd F.hae hat hbl
    simp only at hbk
    have hsz := le_alignSize (24 * k27.toNat)
    have h13 : alignSize (k27 <<< 4 + k27 <<< 3).toNat = alignSize (24 * k27.toNat) := by
      rw [VV.sh43 (by omega)]
  · exact freePre_intro hat hbl rfl rfl rfl h13
  · obtain ⟨hSt, hHS', -⟩ := site_step F hfr hF hcode hat hn hin hd hlo hkp (hf := hret1_14) (hpost := hret1_16)
      (hS1 := hret1_15) (hc1 := hret1_17) (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x2, spOf])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x10])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x11])
      (by simp only [Tactic.rf_set_x1, Tactic.rf_get_x13]; exact h13)
    exact hk _ _ ⟨hSt _ rfl rfl rfl h9 h18, hHS'⟩

/-- **`operands` dropped** (labels 162 to 216), from `d1b`'s two exits (label 205 with no `Form`, label 164 with
the index zero): every `Form`'s blocks, then the vector's buffer, freed, to label 217 with nothing left to free. -/
theorem d2 (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    {q0 q1 : Nat} {g : LHeap} {B : List Hole} {pc : Nat} {r : Reg → Word} {M : MachineState}
    (hD : DS env top ret R0 m0 live τ operands obs q0 q1 Ms g Ls B)
    (hpc : pc = 410 ∧ BitVec.ofNat 64 operands.length = 0#64 ∨
      pc = 328 ∧ BitVec.ofNat 64 operands.length ≠ 0#64 ∧ r .x23 = 0#64)
    (hX : X env top m0 Ms Ls (own2 Ms R0 q0 q1) k9 k18 (formsB Ms (R0 .x13).toNat) (Ls.diff (own2 Ms R0 q0 q1)) r M)
    (h25 : r .x25 = m0.getMem (R0 .x13 + 8#64)) (h26 : r .x26 = BitVec.ofNat 64 operands.length)
    (h27 : r .x27 = m0.getMem (R0 .x13))
    (hk : ∀ r' M', X env top m0 Ms Ls (own2 Ms R0 q0 q1) k9 k18 [] (Ls.diff (own2 Ms R0 q0 q1)) r' M' →
      At p i Q ret top rest 434 r' M') :
    At p i Q ret top rest pc r M := by
  have hlt := F.len_lt
  obtain ⟨-, -, -, hH0, -⟩ := F.pre
  have hH : HdrH live own top (R0 .x13).toNat GenF.Layouts.Vec.byteSize := F.hsp ▸ hH0
  have hx13 : (R0 .x13).toNat + 24 ≤ 2 ^ 64 := by
    rcases hH.2 with ⟨-, h3⟩ | ⟨b, hb, -, -, h4⟩
    · simp only [GenF.Layouts.Vec.byteSize] at h3; omega
    · have hb2 := (F.live_bound hb).2.1
      simp only [GenF.Layouts.Vec.byteSize, Hole.stop] at hb2 h4
      obtain ⟨-, -, f3, -⟩ := Rv64mc.ProofF.Auto.allocFacts env F.win
      have := env.stackLimit.isLt
      omega
  have e8 : (R0 .x13 + 8#64).toNat = (R0 .x13).toNat + 8 := toNat_add_ofNat (by omega)
  have hk0 : Ms.getMem (R0 .x13) = m0.getMem (R0 .x13) :=
    F.keep_hdr hD.hc.frame hH (fun b hb _ => hb) le_rfl (by simp only [GenF.Layouts.Vec.byteSize]; omega)
  have hk8 : Ms.getMem (R0 .x13 + 8#64) = m0.getMem (R0 .x13 + 8#64) :=
    F.keep_hdr hD.hc.frame hH (fun b hb _ => hb) (by rw [e8]; omega)
      (by rw [e8]; simp only [GenF.Layouts.Vec.byteSize]; omega)
  have ec : hcap Ms (R0 .x13).toNat = (m0.getMem (R0 .x13)).toNat := by
    unfold hcap memNat; rw [DropBridge.ofNat_toNat, hk0]
  have ep : hptr Ms (R0 .x13).toNat = (m0.getMem (R0 .x13 + 8#64)).toNat := by
    unfold hptr memNat; rw [DropBridge.ofNat_add (DropBridge.ofNat_toNat _), hk8]
  obtain ⟨-, -, hlen', hle, -⟩ := DropBridge.vec_header (DropBridge.ofNat_toNat _) hD.ops
  have hok := DropBridge.formsOk_of (DropBridge.ofNat_toNat _) hD.ops
  have eB : formsB Ms (R0 .x13).toNat = seqB (formB Ms) (m0.getMem (R0 .x13 + 8#64)).toNat 24 operands.length ++
      oldBlocks (m0.getMem (R0 .x13)).toNat (m0.getMem (R0 .x13 + 8#64)).toNat 24 := by
    unfold formsB vecB; rw [hlen', ec, ep]
  obtain ⟨hSt, hHS⟩ := hX
  rw [eB] at hHS
  rcases hpc with ⟨rfl, hz⟩ | ⟨rfl, hz, h23⟩
  · have hl : operands.length = 0 := by
      have := congrArg BitVec.toNat hz
      simp only [BitVec.toNat_ofNat] at this
      omega
    rw [hl] at hHS
    simp only [seqB, List.nil_append] at hHS
    exact bufO F ⟨hSt, hHS⟩ ⟨h25, h26, h27⟩ hk
  · have hl : operands.length ≠ 0 := fun h => hz (by rw [h])
    rw [ec] at hle
    have eO : oldBlocks (m0.getMem (R0 .x13)).toNat (m0.getMem (R0 .x13 + 8#64)).toNat 24 =
        [⟨(m0.getMem (R0 .x13 + 8#64)).toNat, alignSize (24 * (m0.getMem (R0 .x13)).toNat)⟩] := by
      simp [oldBlocks, show (m0.getMem (R0 .x13)).toNat ≠ 0 by omega]
    rw [eO] at hHS
    have hBb := hs_block F.hae hHS (List.mem_append_right _ (List.mem_singleton_self _))
    simp only at hBb
    have hsz := le_alignSize (24 * (m0.getMem (R0 .x13)).toNat)
    refine formLoop F operands.length _ r M ⟨hSt, ⟨h25, h26, h27⟩, ⟨?_, ?_, hBb.2.2.2, List.mem_singleton_self _,
      le_rfl, by simp only [Hole.stop]; omega, fun j hj => ?_⟩, by omega, hHS⟩ fun r' M' hX' hRO => ?_
    · simp [h23]
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp [h23]
    · have := hok.2 j (by rw [hlen']; exact hj)
      rwa [ep] at this
    · refine bufO F ?_ hRO hk
      rw [eO]; exact hX'

/-- info: 'Rv64mc.ProofF.Layout.Flushes.Bytecode.d2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms d2

end Rv64mc.ProofF.Layout.Flushes.Bytecode
