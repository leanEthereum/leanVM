/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Closure3.Sums

  **The summands** (labels 76 to 115) where the limb's lanes differ: `col(a, 0)` into `sp + 0x18`, its header kept
  in `s11`, `s7`, `s8`; `prod(flag, a, 0)` into `sp + 0x18`, its header kept in `s10`, `[sp]`, `s9` (`at152`); where
  `b` is present, `prod(flag, b, 0)` into `sp + 0x18`, its header kept in `s5`, `[sp + 0x10]`, `[sp + 8]` (`at190`);
  an absent summand's capacity word `-1`; then the sum `Form::default()` at `sp + 0x18`, `s6 = -1`, `s1 = sp + 0x30`,
  `s4` the allocator (`at216`) and the three phases (`phase1`).

  ## Main definitions

  * `OptTag`

  ## Main results

  * `cap_ne`, `at216`, `at190`, `at152`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Closure3.Phase1

namespace Rv64mc.ProofF.Layout.Closure3

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout (InBlocks)
open Rv64mc.ProofF.Drop.VecVecForm (seqB usizeB formB hcap hptr hlen)
open Rv64mc.ProofF.Layout.StateDerived (Ent At blk_img)
open Rv64mc.GenF.Verifier.Layout.FlushesKeccak.Closure3 (Link tmpl)

variable {V : Ent} {L : Link} {nC nP nS nD : Nat} {A : Args}

/-- **A fresh `Form`'s capacity word is not `-1`**: a buffer that large would not fit the heap. -/
theorem cap_ne (hO : Ok V L nC nP nS nD A) {D : Nat} {B : List Hole} {r : Reg → Word} {M : MachineState}
    {g : LHeap} {lv : List Hole} (hB : Cut V D B r M g lv) {a : Word} {f : Form} {bs : List Hole}
    (hf : FormAtH M a f bs) (hbs : ∀ b ∈ bs, b ∈ B) : M.getMem a ≠ 0xffffffffffffffff#64 := by
  intro h
  have hrp := DropBridge.formB_perm (DropBridge.ofNat_toNat _) hf
  have ec : hcap M a.toNat = (M.getMem a).toNat := by
    rw [DropBridge.hcap_eq (DropBridge.ofNat_toNat _), show BitVec.ofNat 64 GenF.Layouts.Vec.cap = 0#64 from rfl,
      BitVec.add_zero]
  have hc0 : hcap M a.toNat ≠ 0 := by rw [ec, h]; decide
  have hm : (⟨hptr M a.toNat, alignSize (40 * hcap M a.toNat)⟩ : Hole) ∈ formB M a.toNat := by
    show _ ∈ seqB (usizeB M) (hptr M a.toNat) 40 (hlen M a.toNat) ++
      oldBlocks (hcap M a.toNat) (hptr M a.toNat) 40
    rw [oldBlocks, ite_eq_right_iff.2 (fun h => absurd h hc0)]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have hb := blk_img hO.hae hB.heap.1 (hB.heap.2.1.symm.subset (List.mem_append_left _ (hbs _ (hrp.subset hm))))
  have hsz := le_alignSize (40 * hcap M a.toNat)
  rw [ec, h] at hsz hb
  have : (0xffffffffffffffff#64).toNat = 0xffffffffffffffff := rfl
  simp only at hb
  omega

/-- **An `Option<usize>`'s tag and payload** in two registers: tag `0` for `none`; a tag not `0` and the payload for
`some`. -/
def OptTag (t v : Word) : Option Nat → Prop
  | none => t = 0#64
  | some y => t ≠ 0#64 ∧ v.toNat = y

set_option hygiene false in
/-- Two frame words apart by their numbers (with `slX_toNat`'s facts in scope as `eN`). -/
local macro "nevS" : tactic => `(tactic| (
  apply Tactic.ne_of_toNat; (try simp only [e0, e8, e16, e24, e32, e40]); omega))

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **The sum's start** (labels 108 to 115): `s1 = sp + 0x30`, `s6 = -1`, `Form::default()` at `sp + 0x18`, `s4`
the allocator, then `phase1`. -/
theorem at216 (hO : Ok V L nC nP nS nD A) {D : Nat} {T1 T2 T3 : List Hole} {os1 os2 os3 : Option Form}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hB : Cut V D (T1 ++ (T2 ++ T3)) r M g lv)
    (hH1 : SumH M (r .x27) (r .x23) (r .x24) os1 T1) (hH2 : SumH M (r .x26) (M.getMem (spX V)) (r .x25) os2 T2)
    (hH3 : SumH M (r .x21) (M.getMem (spX V + 16#64)) (M.getMem (spX V + 8#64)) os3 T3)
    (h8 : r .x8 = V.R0 .x10) (hD : D + charge3 ⟨[]⟩ 0 os1 os2 os3 ≤ PK A)
    (hv : stepF (stepF (stepF ⟨[]⟩ os1) os2) os3 = A.val) :
    At V 216 r M := by
  have hp := hO.hp
  have hL := hO.hL
  have hf0 := hO.fr
  have hR := And.intro hB.hsp h8
  unfold At
  rv_introT hR
  rv_symTH hp stop [232]
  all_goals try with_reducible first | exact slX_win hO (by omega) | exact slX_al hO (by omega) (by omega)
  all_goals try with_reducible
    exact hO.win.noCodeAt_of_code (by simp only [MachineState.code_setMem, hB.code]) (slX_win hO (by omega))
      (by decide)
  have e0 : (spX V).toNat = (spX V).toNat := rfl
  have e8 := slX_toNat hO (o := 8) (by omega)
  have e16 := slX_toNat hO (o := 16) (by omega)
  have e24 := slX_toNat hO (o := 24) (by omega)
  have e32 := slX_toNat hO (o := 32) (by omega)
  have e40 := slX_toNat hO (o := 40) (by omega)
  have gy : ∀ y : Word, ¬((spX V).toNat + 24 ≤ y.toNat ∧ y.toNat < (spX V).toNat + 48) →
      (((M.setMem (spX V + 24#64) 0#64).setMem (spX V + 32#64) 8#64).setMem (spX V + 40#64) 0#64).getMem y =
        M.getMem y := fun y hy => by
    simp (disch := nevS) only [MachineState.getMem_setMem_ne]
  have g24 : (((M.setMem (spX V + 24#64) 0#64).setMem (spX V + 32#64) 8#64).setMem (spX V + 40#64) 0#64).getMem
      (spX V + 24#64) = 0#64 := by
    simp (disch := nevS) only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
  have g40 : (((M.setMem (spX V + 24#64) 0#64).setMem (spX V + 32#64) 8#64).setMem (spX V + 40#64) 0#64).getMem
      (spX V + 24#64 + 16#64) = 0#64 := by
    rw [show spX V + 24#64 + 16#64 = spX V + 40#64 by rw [BitVec.add_assoc]; rfl]
    simp only [MachineState.getMem_setMem_eq]
  have hoff : ∀ {B : List Hole}, (∀ b ∈ B, b ∈ T1 ++ (T2 ++ T3)) → ∀ y, InBlocks B y →
      (((M.setMem (spX V + 24#64) 0#64).setMem (spX V + 32#64) 8#64).setMem (spX V + 40#64) 0#64).getMem y =
        M.getMem y :=
    fun hb y ⟨b, hb', hm⟩ => gy y fun ⟨h1, _⟩ => by have := cut_blk hO hB (hb b hb') hm; omega
  refine phase1 hO (T1 := T1) (T2 := T2) (T3 := T3) (S := [])
    ⟨(hB.store hO (fun a ha => gy a fun ⟨h1, h2⟩ => ha ⟨by omega, by omega⟩) (by simp) rfl).perm
      (List.Perm.of_eq (List.append_nil _).symm), FormAtH.nil g24 g40,
      by unfold memNat; rw [DropBridge.ofNat_toNat, g24]; rfl, rfl, rfl, hO.hA⟩
    (hH1.move rfl (fun _ => rfl) (fun _ => rfl) (hoff fun b hb => List.mem_append_left _ hb))
    (hH2.move rfl (fun _ => gy _ (by omega)) (fun _ => rfl)
      (hoff fun b hb => List.mem_append_right _ (List.mem_append_left _ hb)))
    (hH3.move rfl (fun _ => gy _ (by omega)) (fun _ => gy _ (by omega))
      (hoff fun b hb => List.mem_append_right _ (List.mem_append_right _ hb))) rfl hD hv

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **The third summand** (labels 95 to 106): `prod(flag, b, 0)` into `sp + 0x18`, its header kept in `s5`,
`[sp + 0x10]`, `[sp + 8]`, then `at216`. -/
theorem at190 (hO : Ok V L nC nP nS nD A) {D : Nat} {T1 T2 : List Hole} {os1 os2 : Option Form} {bv : Nat}
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hB : Cut V D (T1 ++ T2) r M g lv)
    (hH1 : SumH M (r .x27) (r .x23) (r .x24) os1 T1) (hH2 : SumH M (r .x26) (M.getMem (spX V)) (r .x25) os2 T2)
    (h8 : r .x8 = V.R0 .x10) (h9 : (r .x9).toNat = bv) (h19 : (r .x19).toNat = A.flag)
    (hD : D + prodP + charge3 ⟨[]⟩ 0 os1 os2 (some (prodRust A.flag bv 0)) ≤ PK A)
    (hv : stepF (stepF (stepF ⟨[]⟩ os1) os2) (some (prodRust A.flag bv 0)) = A.val) :
    At V 190 r M := by
  have hp := hO.hp
  have hL := hO.hL
  have hf0 := hO.fr
  have hR := And.intro hB.hsp h8
  unfold At
  rv_introT hR
  rv_symTH hp stop [201]
  refine prod_call hO (P := PK A) (by omega) hO.hstop (hB.regs rfl) (by body_at)
    (by exact callee_site hL.prod hL.s3 (Tactic.rf_get_x1 ..)) (o := 24) (by omega) (by omega) rfl
    fun r' M' g' lv' bc hC hF habi hK => ?_
  obtain ⟨-, a8, -, -, -, -, -, -, a23, a24, a25, a26, a27⟩ := habi
  have hF' : FormAtH M' (spX V + 24#64) (prodRust A.flag bv 0) bc := by
    rw [← h19, ← h9]; exact hF
  have k8 : r' .x8 = V.R0 .x10 := a8
  have hR' := And.intro hC.hsp k8
  show At V 202 r' M'
  unfold At
  rv_introT hR'
  rv_symTH hp stop [216]
  all_goals try with_reducible first | exact slX_win hO (by omega) | exact slX_al hO (by omega) (by omega)
  all_goals try with_reducible
    exact hO.win.noCodeAt_of_code (by simp only [MachineState.code_setMem, hC.code]) (slX_win hO (by omega))
      (by decide)
  have e0 : (spX V).toNat = (spX V).toNat := rfl
  have e8 := slX_toNat hO (o := 8) (by omega)
  have e16 := slX_toNat hO (o := 16) (by omega)
  have e24 := slX_toNat hO (o := 24) (by omega)
  have e32 := slX_toNat hO (o := 32) (by omega)
  have e40 := slX_toNat hO (o := 40) (by omega)
  have gy : ∀ y : Word, ¬((spX V).toNat + 8 ≤ y.toNat ∧ y.toNat < (spX V).toNat + 24) →
      ((M'.setMem (spX V + 16#64) (M'.getMem (spX V + 32#64))).setMem (spX V + 8#64)
        (M'.getMem (spX V + 40#64))).getMem y = M'.getMem y := fun y hy => by
    simp (disch := nevS) only [MachineState.getMem_setMem_ne]
  have g16 : ((M'.setMem (spX V + 16#64) (M'.getMem (spX V + 32#64))).setMem (spX V + 8#64)
      (M'.getMem (spX V + 40#64))).getMem (spX V + 16#64) = M'.getMem (spX V + 32#64) := by
    simp (disch := nevS) only [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_eq]
  have g8 : ((M'.setMem (spX V + 16#64) (M'.getMem (spX V + 32#64))).setMem (spX V + 8#64)
      (M'.getMem (spX V + 40#64))).getMem (spX V + 8#64) = M'.getMem (spX V + 40#64) := by
    simp only [MachineState.getMem_setMem_eq]
  have hoff : ∀ y b, b ∈ T1 ++ T2 ++ bc → b.Mem y.toNat →
      ((M'.setMem (spX V + 16#64) (M'.getMem (spX V + 32#64))).setMem (spX V + 8#64)
        (M'.getMem (spX V + 40#64))).getMem y = M'.getMem y :=
    fun y b hb hm => gy y fun ⟨h1, _⟩ => by have := cut_blk hO hC hb hm; omega
  have k0 : M'.getMem (spX V) = M.getMem (spX V) := by
    have := hK.1 0 (by omega) (by omega); rwa [BitVec.add_zero] at this
  refine at216 hO (T1 := T1) (T2 := T2) (T3 := bc) (os3 := some (prodRust A.flag bv 0))
    ((hC.store hO (fun a ha => gy a fun ⟨h1, h2⟩ => ha ⟨by omega, by omega⟩) (by simp) rfl).perm
      (List.Perm.of_eq (List.append_assoc _ _ _)))
    (hH1.move a27 (fun _ => a23) (fun _ => a24) fun y ⟨b, hb, hm⟩ =>
      (hoff y b (List.mem_append_left _ (List.mem_append_left _ hb)) hm).trans
        (hK.2 b (List.mem_append_left _ hb) y hm))
    (hH2.move a26 (fun _ => (gy _ (by omega)).trans k0) (fun _ => a25) fun y ⟨b, hb, hm⟩ =>
      (hoff y b (List.mem_append_left _ (List.mem_append_right _ hb)) hm).trans
        (hK.2 b (List.mem_append_right _ hb) y hm))
    ⟨cap_ne hO hC hF' fun b hb => List.mem_append_right _ hb, M', spX V + 24#64, hF', rfl,
      by rw [g16, BitVec.add_assoc]; rfl, by rw [g8, BitVec.add_assoc]; rfl,
      fun y ⟨b, hb, hm⟩ => hoff y b (List.mem_append_right _ hb) hm⟩ rfl hD hv

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **The first two summands** (labels 76 to 94) where `a` is present and differs from `b`: `col(a, 0)` and
`prod(flag, a, 0)` into `sp + 0x18`, their headers kept, then `at190` where `b` is present, else `at216`. -/
theorem at152 (hO : Ok V L nC nP nS nD A) {av : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (hB : Cut V 0 [] r M g lv) (h8 : r .x8 = V.R0 .x10) (ha : A.a = some av) (hab : A.a ≠ A.b)
    (h18 : (r .x18).toNat = av) (h19 : (r .x19).toNat = A.flag) (hbt : OptTag (r .x20) (r .x9) A.b) :
    At V 152 r M := by
  have hbud : (if A.a.isSome then colP + prodP else 0) + (if A.b.isSome then prodP else 0) +
      charge3 ⟨[]⟩ 0 (A.a.map (colRust · 0)) (A.a.map (prodRust A.flag · 0)) (A.b.map (prodRust A.flag · 0)) ≤
      PK A := budget hab
  have hval : stepF (stepF (stepF ⟨[]⟩ (A.a.map (colRust · 0))) (A.a.map (prodRust A.flag · 0)))
      (A.b.map (prodRust A.flag · 0)) = A.val := val_sum hab
  rw [ha] at hbud hval
  simp only [Option.map, Option.isSome, ↓reduceIte] at hbud hval
  have hp := hO.hp
  have hL := hO.hL
  have hf0 := hO.fr
  have hR := And.intro hB.hsp h8
  unfold At
  rv_introT hR
  rv_symTH hp stop [161]
  refine col_call hO (P := PK A) (by revert hbud; split <;> intro hbud <;> omega) hO.hstop (hB.regs rfl)
    (by body_at) (by exact callee_site hL.col hL.s1 (Tactic.rf_get_x1 ..)) (o := 24) (by omega) (by omega) rfl
    fun r1 M1 g1 lv1 bc1 hC1 hF1 habi1 hK1 => ?_
  obtain ⟨-, b8, b9, b18, b19, b20, -⟩ := habi1
  have hF1' : FormAtH M1 (spX V + 24#64) (colRust av 0) bc1 := by rw [← h18]; exact hF1
  have k8 : r1 .x8 = V.R0 .x10 := b8
  have hR1 := And.intro hC1.hsp k8
  show At V 162 r1 M1
  unfold At
  rv_introT hR1
  rv_symTH hp stop [179]
  all_goals try with_reducible first | exact slX_win hO (by omega) | exact slX_al hO (by omega) (by omega)
  refine prod_call hO (P := PK A) (by revert hbud; split <;> intro hbud <;> omega) hO.hstop (hC1.regs rfl)
    (by body_at) (by exact callee_site hL.prod hL.s2 (Tactic.rf_get_x1 ..)) (o := 24) (by omega) (by omega) rfl
    fun r2 M2 g2 lv2 bc2 hC2 hF2 habi2 hK2 => ?_
  obtain ⟨-, c8, c9, c18, c19, c20, -, -, c23, c24, -, -, c27⟩ := habi2
  have hF2' : FormAtH M2 (spX V + 24#64) (prodRust A.flag av 0) bc2 := by
    rw [← h18, ← h19]; exact (b19 ▸ b18 ▸ hF2 :)
  have k8' : r2 .x8 = V.R0 .x10 := c8
  have hR2 := And.intro hC2.hsp k8'
  show At V 180 r2 M2
  unfold At
  rv_introT hR2
  have w0 := slX_win hO (o := 0) (w := 8) (by omega)
  rw [BitVec.add_zero] at w0
  rv_symTH hp stop [216, 190]
  all_goals try with_reducible first | exact slX_win hO (by omega) | exact slX_al hO (by omega) (by omega)
  all_goals try with_reducible
    exact hO.win.noCodeAt_of_code hC2.code w0 (by decide)
  all_goals
    have e32 := slX_toNat hO (o := 32) (by omega)
    have gy : ∀ y : Word, ¬((spX V).toNat ≤ y.toNat ∧ y.toNat < (spX V).toNat + 8) →
        (M2.setMem (spX V) (M2.getMem (spX V + 32#64))).getMem y = M2.getMem y := fun y hy =>
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
    have g0 : (M2.setMem (spX V) (M2.getMem (spX V + 32#64))).getMem (spX V) = M2.getMem (spX V + 32#64) :=
      MachineState.getMem_setMem_eq ..
    have hoff : ∀ y b, b ∈ [] ++ bc1 ++ bc2 → b.Mem y.toNat →
        (M2.setMem (spX V) (M2.getMem (spX V + 32#64))).getMem y = M2.getMem y :=
      fun y b hb hm => gy y fun ⟨h1, _⟩ => by have := cut_blk hO hC2 hb hm; omega
    have hC3 := hC2.store hO (fun a ha => gy a fun ⟨h1, h2⟩ => ha ⟨by omega, by omega⟩) (by simp) (r' := r2)
      hC2.hsp
    have hS1 : SumH (M2.setMem (spX V) (M2.getMem (spX V + 32#64))) (r2 .x27) (r2 .x23) (r2 .x24)
        (some (colRust av 0)) bc1 :=
      ⟨fun h => cap_ne hO hC1 hF1' (fun b hb => List.mem_append_right _ hb) (c27.symm.trans h), M1,
        spX V + 24#64, hF1', c27.symm, by rw [BitVec.add_assoc]; exact c23.symm,
        by rw [BitVec.add_assoc]; exact c24.symm, fun y ⟨b, hb, hm⟩ =>
          (hoff y b (List.mem_append_left _ hb) hm).trans (hK2.2 b hb y hm)⟩
    have hS2 : SumH (M2.setMem (spX V) (M2.getMem (spX V + 32#64))) (M2.getMem (spX V + 24#64))
        ((M2.setMem (spX V) (M2.getMem (spX V + 32#64))).getMem (spX V)) (M2.getMem (spX V + 40#64))
        (some (prodRust A.flag av 0)) bc2 :=
      ⟨cap_ne hO hC2 hF2' (fun b hb => List.mem_append_right _ hb), M2, spX V + 24#64, hF2', rfl,
        by rw [g0, BitVec.add_assoc]; rfl, by rw [BitVec.add_assoc]; rfl,
        fun y ⟨b, hb, hm⟩ => hoff y b (List.mem_append_right _ hb) hm⟩
  · -- `b` absent
    have hbn : A.b = none := by
      cases h : A.b with
      | none => rfl
      | some y => rw [h] at hbt; exact absurd ((c20.trans b20).symm.trans hc) hbt.1
    rw [hbn] at hbud hval
    simp only [Bool.false_eq_true, ↓reduceIte] at hbud hval
    exact at216 hO (D := 0 + colP + prodP) (T1 := bc1) (T2 := bc2) (T3 := []) (os3 := none)
      ((hC3.regs rfl).perm (List.Perm.of_eq (congrArg (bc1 ++ ·) (List.append_nil bc2).symm))) hS1 hS2
      ⟨rfl, rfl⟩ rfl (by omega) hval
  · -- `b` present
    cases h : A.b with
    | none => rw [h] at hbt; exact absurd ((c20.trans b20).trans hbt) hc
    | some bv =>
      rw [h] at hbt hbud hval
      simp only [↓reduceIte] at hbud hval
      exact at190 hO (D := 0 + colP + prodP) (T1 := bc1) (T2 := bc2) (bv := bv) (hC3.regs rfl) hS1 hS2 rfl
        ((congrArg BitVec.toNat (c9.trans b9)).trans hbt.2) ((congrArg BitVec.toNat (c19.trans b19)).trans h19)
        (by omega) hval

end Rv64mc.ProofF.Layout.Closure3

/--
info: 'Rv64mc.ProofF.Layout.Closure3.at216' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Closure3.at216

/--
info: 'Rv64mc.ProofF.Layout.Closure3.at190' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Closure3.at190

/--
info: 'Rv64mc.ProofF.Layout.Closure3.at152' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Closure3.at152
