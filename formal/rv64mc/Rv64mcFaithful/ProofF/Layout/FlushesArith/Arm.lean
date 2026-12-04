/-
  Rv64mcFaithful.ProofF.Layout.FlushesArith.Arm

  **What the multiplying arm's parts share** (M2 to M5; M1 states its own copies): each builds a product inline (its
  monomial in a block of 16 bytes, its one-term buffer in a block of 40 bytes, both through the inlined
  `GlobalAlloc::alloc`), stores its header `(1, buf, 1)` at `sp + 0x108` and the sum's header at `sp + 0xf0`, adds
  the product to the sum (`add_scaled`) and drops it.

  ## Main definitions

  * `L0`: lane 0's sum, its capacity in the frame, while lane 1 is built

  ## Main results

  * `L0.keep`, `addRust_len_le`
  * `finG`: after the terms' block's run, `Base` with both blocks, what the run keeps, the product's `Form`
  * `tailG`: `add_scaled` of the product into the sum, then its drop, from the drop's runs
-/

import Rv64mcFaithful.ProofF.Layout.FlushesArith.CallC
import Rv64mcFaithful.ProofF.Layout.Tables.T13b
import Rv64mcFaithful.ProofF.Layout.Tables.T23

namespace Rv64mc.ProofF.Layout.FlushesArith

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl asP FormRegH)
open Rv64mc.GenF.Verifier.Layout.FlushesArith (Link tmpl)

variable {V : Ent} {L : Link} {need : Nat}

/-- **Lane 0's sum while lane 1 is built** (`C580` on): its capacity at `sp + 0x10`, its pointer and length `p`,
`l`. -/
def L0 (V : Ent) (M : MachineState) (p l : Word) (bs : List Hole) : Prop :=
  FormRegH M (M.getMem (sl V.sp 0x10)) p l (formSumRust (mLane 0)) bs

/-- **`L0` is kept** by the slot `sp + 0x10` and the words of its blocks. -/
theorem L0.keep {M M' : MachineState} {p l : Word} {bs : List Hole} (h : L0 V M p l bs)
    (h10 : M'.getMem (sl V.sp 0x10) = M.getMem (sl V.sp 0x10))
    (hk : ∀ b ∈ bs, ∀ a : Word, b.Mem a.toNat → M'.getMem a = M.getMem a) : L0 V M' p l bs := by
  unfold L0 at h ⊢
  rw [h10]
  exact Tables.T22.formRegH_keep h hk

/-- **One term added to a `Form`**: at most one more term. -/
theorem addRust_len_le {f g : Form} {t : List Nat × LeanVM.Parameters.E} (hg : g.terms = [t]) :
    (addRust f g).terms.length ≤ f.terms.length + 1 := by
  simp only [addRust, addScaledRust, hg, List.foldl_cons, List.foldl_nil, addTermRust]
  split
  · split
    · simp
    · simp only [List.length_insertIdx]; split <;> omega
  · simp only [List.length_insertIdx]; split <;> omega

/-- **After the run of the terms' block** (allocated with its result at `sp + 0x120`, then the term and frame words
`[w0, w1)` stored): `Base` with the monomial's and the terms' blocks, `KpG` of the two windows for the blocks in use
before, the product `prod(x, y, e)` at `sp + 0x108`. -/
theorem finG (hO : Ok V L need) {D : Nat} {B : List Hole} {q1 : Word} {r r1 : Reg → Word} {M : MachineState}
    {g : LHeap} {lv : List Hole} {x y e : Nat} (hxy : x ≤ y) (hy : y < 2 ^ 64)
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize 16) (B ++ [⟨q1.toNat, alignSize 16⟩]) r M g lv)
    (hm0 : M.getMem q1 = BitVec.ofNat 64 x) (hm8 : M.getMem (q1 + 8#64) = BitVec.ofNat 64 y)
    {m1 M' : MachineState} {q : Nat} {g' : LHeap} {v : Word} {w0 w1 lo : Nat} (hlo : lo ≤ w0) (hw : w1 ≤ 0x120)
    (hl : lo ≤ 0x120)
    (hf1 : FrameW (fun a => StepW V.env lv V.sp a ∨ a = sl V.sp 0x120 ∨ a = sl V.sp 0x120 + 8 ∨
      a = sl V.sp 0x120 + 16) M m1)
    (hD : Auto.AllocNew V.env g lv (V.τ + (D + alignSize 16)) 40 8 q g' (m1.setMem 2684362760#64 v))
    (hf2 : FrameW (fun a => (q ≤ a.toNat ∧ a.toNat < q + alignSize 40) ∨ FW V w0 w1 a ∨
      (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat)) (m1.setMem 2684362760#64 v) M')
    (hst : V.env.Static M') (hcd : M'.code = M.code) {Q : Word} (hQ : Q.toNat = q)
    (t0 : M'.getMem Q = 2#64) (t8 : M'.getMem (Q + 8#64) = q1) (t16 : M'.getMem (Q + 16#64) = 2#64)
    (t24 : M'.getMem (Q + 24#64) = (limbs (gpowRust (BitVec.ofNat 64 e))).1)
    (t32 : M'.getMem (Q + 32#64) = (limbs (gpowRust (BitVec.ofNat 64 e))).2)
    (s24 : M'.getMem (sl V.sp 0x108) = 1#64) (s32 : M'.getMem (sl V.sp 0x110) = Q)
    (s40 : M'.getMem (sl V.sp 0x118) = 1#64) (h2 : r1 .x2 = V.sp) (h9 : r1 .x9 = V.R0 .x10) :
    Base V.env V.sp V.R0 V.m0 V.live V.τ (D + alignSize 16 + alignSize 40)
      (B ++ [⟨q1.toNat, alignSize 16⟩] ++ [⟨Q.toNat, alignSize 40⟩]) r1 M' g' (⟨Q.toNat, alignSize 40⟩ :: lv) ∧
      KpG V lv (fun o' => (0x120 ≤ o' ∧ o' < 0x120 + 24) ∨ (w0 ≤ o' ∧ o' < w1)) M M' ∧
      FormAtH M' (sl V.sp 0x108) (prodRust x y e) [⟨Q.toNat, alignSize 40⟩, ⟨q1.toNat, alignSize 16⟩] := by
  subst hQ
  obtain ⟨hB', hK⟩ := fa_allocG hO (lo := lo) (hi := 0x138) (o := 0x120) (w0 := w0) (w1 := w1)
    (by decide) hl (by decide) hlo (by omega) hB hf1 hD hf2 hst hcd h2 h9
  refine ⟨hB', hK, ?_⟩
  have a40 : alignSize 40 = 40 := by decide
  have hbl1 : (⟨q1.toNat, alignSize 16⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
  obtain ⟨b1, b2, -, -⟩ := fa_blk_bd hO hB.heap.1 hbl1
  simp only at b1 b2
  have a16 : alignSize 16 = 16 := by decide
  obtain ⟨c1, c2, -, -⟩ := fa_blk_bd hO hB'.heap.1 (b := ⟨Q.toNat, alignSize 40⟩)
    (hB'.heap.2.1.symm.subset (by simp))
  have c2' : Q.toNat + alignSize 40 ≤ 0x78000000 := c2
  have hm0' : M'.getMem q1 = BitVec.ofNat 64 x :=
    (hK.2 _ hbl1 q1 (by simp only [Hole.Mem, Hole.stop]; omega)).trans hm0
  have hm8' : M'.getMem (q1 + 8#64) = BitVec.ofNat 64 y :=
    (hK.2 _ hbl1 _ (by rw [toNat_add_ofNat (by omega)]; simp only [Hole.Mem, Hole.stop]; omega)).trans hm8
  rw [a40]
  show FormAtH _ _ ⟨[([min x y, max x y], gpowRust (BitVec.ofNat 64 e))]⟩ _
  rw [Nat.min_eq_left hxy, Nat.max_eq_right hxy]
  refine formAtH_single (q2 := Q) (q1 := q1) rfl rfl rfl (by simp) (by simp; omega) (by omega) s24
    (by rw [show sl V.sp 0x108 + 8#64 = sl V.sp 0x110 from addN _ _ _]; exact s32)
    (by rw [show sl V.sp 0x108 + 16#64 = sl V.sp 0x118 from addN _ _ _]; exact s40) (by simpa using t0) t8
    (by simpa using t16) t24 t32 fun j hj => ?_
  rcases (show j = 0 ∨ j = 1 by simp at hj; omega) with rfl | rfl
  · refine ⟨by simp; omega, ?_⟩
    rw [show q1 + BitVec.ofNat 64 (8 * 0) = q1 from BitVec.add_zero q1]; exact hm0'
  · refine ⟨by simp; omega, ?_⟩
    simp only [Nat.mul_one, List.getElem_cons_succ, List.getElem_cons_zero]; exact hm8'

/-- **`add_scaled(&mut sp[0xf0], &sp[0x108], ONE)`, then the drop of `sp + 0x108`**, from the drop's runs: the
continuation gets the drop's end state over the sum's blocks `bufs`, what `add_scaled` kept, the sum and its
capacity. -/
theorem tailG (hO : Ok V L need) {D c P : Nat} (hP : D + c ≤ P) (hS : Stops V P) {f g : Form}
    {t : List Nat × LeanVM.Parameters.E} (ht : g.terms = [t]) {X gb bA : List Hole} {r : Reg → Word}
    {M : MachineState} {gh : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (X ++ gb ++ bA) r M gh lv) (hA : Alc r)
    (hF : FormAtH M (sl V.sp 0xf0) f bA) (hG : FormAtH M (sl V.sp 0x108) g gb)
    (hcN : ∀ cap, memNat M (sl V.sp 0xf0).toNat = cap → addScaledP f g cap ≤ c)
    {Pa Pb : (Reg → Word) → MachineState → Prop} {rp rc re : Reg} {a b cc e : Nat}
    (hR : Runs V 0x108 Pa Pb rp rc re a b cc e) (h10 : r .x10 = sl V.sp 0xf0) (h11 : r .x11 = sl V.sp 0x108)
    (h12 : r .x12 = 1#64) (h13 : r .x13 = 0#64) {pc : Nat} {rv : Word} {tgt : Target Reg}
    (hi : (tmpl L).body[pc]? = some (.Lcall rv tgt)) (hc : rvIsa.callee V.p r tgt = some L.addScaled.idx)
    (hpc : pc + 1 = a) (hPa : ∀ r' M', AbiRegs V.sp r r' → Pa r' M')
    (k : ∀ M1 r2 M2 g2 lv2 bufs, SD V (D + c) M1 Pb (X ++ bufs) r2 M2 g2 lv2 → KpO V (X ++ gb) 0xf0 24 M M1 →
      FormAtH M1 (sl V.sp 0xf0) (addRust f g) bufs →
      memNat M1 (sl V.sp 0xf0).toNat = capTo (memNat M (sl V.sp 0xf0).toNat) (addRust f g).terms.length →
      At V e r2 M2) : At V pc r M := by
  subst hpc
  refine fa_addScaled_callN hO hP hS hB hi hc (o := 0xf0) (o2 := 0x108) (by decide) (by decide) (by decide)
    (by decide) h10 h11 h12 h13 hF hG (fun b hb => List.mem_append_right _ hb) hcN
    fun r1 M1 g1 lv1 bufs hB1 hF1 habi hK1 hcap => ?_
  exact drop hO hR hB1 ⟨habi.2.2.2.2.2.2.2.1.trans hA.1, habi.2.1.trans hA.2⟩ (hPa r1 M1 habi)
    (hK1.form (by decide) (.inr (by decide)) hG fun b hb => List.mem_append_right _ hb) ht
    fun r2 M2 g2 lv2 hD => k M1 r2 M2 g2 lv2 bufs hD hK1 hF1 hcap

end Rv64mc.ProofF.Layout.FlushesArith

/-- info: 'Rv64mc.ProofF.Layout.FlushesArith.finG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FlushesArith.finG

/-- info: 'Rv64mc.ProofF.Layout.FlushesArith.tailG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FlushesArith.tailG
