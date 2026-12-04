/-
  Rv64mcFaithful.ProofF.Layout.FlushesArith.Drop

  **The drop of a one-term `Form` at a frame slot of `flushes_arith`**, from three executor runs of its site
  (`Tables/T19.lean`'s `drop`, at `flushes_arith`'s frame, with the slot and the loop's registers parameters): the
  terms' loop entered, the term's monomial freed where its capacity is not zero, the terms' buffer freed. Every
  part of the arms drops one such `Form` (the product or the other operand) after its `add_scaled`.

  ## Main definitions

  * `SD`, `DJ`: a drop's states, the kept registers a predicate of the site
  * `Runs`: a drop's three executor runs, from its entry, its term's body and its back-edge

  ## Main results

  * `drop`: a drop of a one-term `Form` at `sp + o`, from its runs
-/

import Rv64mcFaithful.ProofF.Layout.FlushesArith.Call
import Rv64mcFaithful.ProofF.Layout.Tables.T27

namespace Rv64mc.ProofF.Layout.FlushesArith

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl)
open Rv64mc.GenF.Verifier.Layout.FlushesArith (Link tmpl)

/-- **A drop's state**: the blocks `B`, the allocator's registers, the site's registers `Pr` (against the drop's entry
memory `Ms`), the words kept against `Ms`. -/
def SD (V : Ent) (D : Nat) (Ms : MachineState) (Pr : (Reg → Word) → MachineState → Prop) (B : List Hole)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv ∧ Alc r ∧ Pr r Ms ∧ Kp V lv Ms M

/-- **A drop's terms' loop**: the terms' buffer `ptr` in `rp`, the cursor `rc` at its one term plus 8, the end in
`re`. -/
def DJ (V : Ent) (D : Nat) (Ms : MachineState) (Pr : (Reg → Word) → MachineState → Prop) (B : List Hole)
    (rp rc re : Reg) (ptr : Word) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  SD V D Ms Pr B r M g lv ∧ r rp = ptr ∧ (r rc).toNat = ptr.toNat + 8 ∧ (r re).toNat = ptr.toNat + 48

/-- **The drop of the one-term `Form` at `sp + o` as three executor runs**: from the entry `a` into the terms' loop
at `b` (the site's registers from `Pa` to `Pb`), from `b` past the term's monomial to the back-edge `c`, from `c`
past the terms' buffer to `e`. -/
structure Runs (V : Ent) (o : Nat) (Pa Pb : (Reg → Word) → MachineState → Prop) (rp rc re : Reg) (a b c e : Nat) :
    Prop where
  d0 : ∀ {D : Nat} {Ms : MachineState} {B : List Hole} {ptr : Word},
    ptr.toNat + 48 < 2 ^ 64 → Ms.getMem (sl V.sp (o + 8)) = ptr → Ms.getMem (sl V.sp (o + 16)) = 1#64 →
    ∀ {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}, SD V D Ms Pa B r M g lv →
    (∀ r M g lv, DJ V D Ms Pb B rp rc re ptr r M g lv → At V b r M) → At V a r M
  d1 : ∀ {D : Nat} {Ms : MachineState} {P Q mb : List Hole} {ptr tp : Word} {tc : Nat},
    0x20000000 ≤ ptr.toNat → ptr.toNat + 16 ≤ 0x78000000 → ptr.toNat % 8 = 0 → tp.toNat + 8 * tc < 2 ^ 64 →
    BufH tp (8 * tc) mb → ∀ {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole},
    DJ V D Ms Pb (P ++ mb ++ Q) rp rc re ptr r M g lv → M.getMem ptr = BitVec.ofNat 64 tc →
    M.getMem (ptr + 8#64) = tp → (∀ r M g lv, DJ V D Ms Pb (P ++ Q) rp rc re ptr r M g lv → At V c r M) →
    At V b r M
  d2 : ∀ {D : Nat} {Ms : MachineState} {X bn : List Hole} {ptr : Word} {cap : Nat},
    1 ≤ cap → ptr.toNat + 40 * cap < 2 ^ 64 → Ms.getMem (sl V.sp o) = BitVec.ofNat 64 cap →
    ∀ {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole},
    DJ V D Ms Pb (X ++ ⟨ptr.toNat, alignSize (40 * cap)⟩ :: bn) rp rc re ptr r M g lv →
    (∀ r M g lv, SD V D Ms Pb (X ++ bn) r M g lv → At V e r M) → At V c r M

variable {V : Ent} {L : Link} {need : Nat}

/-- **`Base` at other registers** with `sp` and `sret` in `s1`, the memory unchanged. -/
theorem base_regs (hO : Ok V L need) {D : Nat} {B : List Hole} {r r' : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv) (h2 : r' .x2 = V.sp)
    (h9 : r' .x9 = V.R0 .x10) : Base V.env V.sp V.R0 V.m0 V.live V.τ D B r' M g lv :=
  fa_base_keep hO hB (FrameW.refl _ _) (lo := 0) (hi := 0) (by decide) rfl h2 h9

/-- **A `Form` moved between frame slots** by stores into a window of the frame: its three header words at the new
slot equal the old ones, its blocks (in use) untouched. -/
theorem fa_form_move (hO : Ok V L need) {M M' : MachineState} {g : LHeap} {lv : List Hole}
    (hA : AllocAt V.env.alloc M g lv) {lo hi : Nat} (hf : FrameW (FW V lo hi) M M') {a a' : Nat} {f : Form}
    {bs : List Hole} (hF : FormAtH M (sl V.sp a) f bs) (hbs : ∀ b ∈ bs, b ∈ lv)
    (h0 : M'.getMem (sl V.sp a') = M.getMem (sl V.sp a))
    (h8 : M'.getMem (sl V.sp (a' + 8)) = M.getMem (sl V.sp (a + 8)))
    (h16 : M'.getMem (sl V.sp (a' + 16)) = M.getMem (sl V.sp (a + 16))) : FormAtH M' (sl V.sp a') f bs := by
  refine formAtH_move hF h0 (by rw [addN, addN]; exact h8) (by rw [addN, addN]; exact h16)
    fun y ⟨b, hb, hm⟩ => hf y (Frame.fw_blk hO.ctx hA (hbs b hb) y ?_)
  simp only [Hole.Mem, Hole.stop] at hm; omega

/-- **A drop of the one-term `Form` at `sp + o`**, its blocks `bs` between `X` and `Y`: `Base` without them, the
allocator's registers, the site's, the frame and the other blocks' words kept. -/
theorem drop (hO : Ok V L need) {o : Nat} {Pa Pb : (Reg → Word) → MachineState → Prop} {rp rc re : Reg}
    {a b c e : Nat} (hR : Runs V o Pa Pb rp rc re a b c e) {D : Nat} {X Y bs : List Hole} {r : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (X ++ bs ++ Y) r M g lv) (hA : Alc r)
    (hP : Pa r M) {f : Form} {t : List Nat × LeanVM.Parameters.E} (hF : FormAtH M (sl V.sp o) f bs)
    (ht : f.terms = [t]) (k : ∀ r' M' g' lv', SD V D M Pb (X ++ Y) r' M' g' lv' → At V e r' M') : At V a r M := by
  obtain ⟨cap, ptr, tc, tp, mb, hc0, hp8, hl1, hc1, hcap, hw, rfl, hm0, hm8, htw, hmb⟩ :=
    Tables.T27.one_termG hF ht
  rw [show sl V.sp o + 8#64 = sl V.sp (o + 8) from addN _ _ _] at hp8
  rw [show sl V.sp o + 16#64 = sl V.sp (o + 16) from addN _ _ _] at hl1
  have hbl : (⟨ptr.toNat, alignSize (40 * cap)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
  obtain ⟨p1', p2', -, p4'⟩ := fa_blk_bd hO hB.heap.1 hbl
  simp only at p1' p2' p4'
  have hal := le_alignSize (40 * cap)
  refine hR.d0 (by omega) hp8 hl1 ⟨hB, hA, hP, Kp.refl _ _⟩ fun r1 M1 g1 lv1 hJ => ?_
  have hm : ∀ {lv' : List Hole} {M' : MachineState}, Kp V lv' M M' →
      (⟨ptr.toNat, alignSize (40 * cap)⟩ : Hole) ∈ lv' → ∀ o, o < 40 →
      M'.getMem (ptr + BitVec.ofNat 64 o) = M.getMem (ptr + BitVec.ofNat 64 o) := fun hK hh o ho =>
    hK.2 _ hh _ (by
      have := toNat_add_ofNat (a := ptr) (k := o) (by omega)
      simp only [Hole.Mem, Hole.stop, this]; omega)
  refine hR.d1 (P := X ++ [⟨ptr.toNat, alignSize (40 * cap)⟩]) (Q := Y) p1' (by omega) p4' htw hmb
    (by simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hJ)
    (by rw [← hm0]; simpa using hm hJ.1.2.2.2 (hJ.1.1.heap.2.1.symm.subset (by simp)) 0 (by decide))
    (by rw [← hm8]; exact hm hJ.1.2.2.2 (hJ.1.1.heap.2.1.symm.subset (by simp)) 8 (by decide))
    fun r2 M2 g2 lv2 hJ2 => ?_
  exact hR.d2 (X := X) hc1 hw hc0
    (by simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hJ2) k

end Rv64mc.ProofF.Layout.FlushesArith

/-- info: 'Rv64mc.ProofF.Layout.FlushesArith.drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FlushesArith.drop
