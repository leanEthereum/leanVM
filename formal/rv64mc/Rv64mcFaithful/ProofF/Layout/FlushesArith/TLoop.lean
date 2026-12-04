/-
  Rv64mcFaithful.ProofF.Layout.FlushesArith.TLoop

  **The drops of `result`'s two `Form`s** (labels 803 to 879 of `flushes_arith`), over the tail's state `TB`: each
  `Form` by its terms' loop (each monomial's buffer freed where its capacity is not zero, `Tables/T9b.lean`'s loop at
  `flushes_arith`'s registers) and then its terms' buffer; the epilogue, to the return `CR`.

  ## Main definitions

  * `LJ`, `LN`, `LX`: a terms' loop's head, back-edge and exit, the loop's registers parameters
  * `LY`: the first `Form` dropped

  ## Main results

  * `loop_gen`, `term0`, `next0`, `term1`, `next1`, `partB`, `partB2`, `partC`
-/

import Rv64mcFaithful.ProofF.Layout.FlushesArith.TBase

namespace Rv64mc.ProofF.Layout.FlushesArith

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl)
open Rv64mc.GenF.Verifier.Layout.FlushesArith (Link tmpl)

namespace T

/-- **A terms' loop's head**: `j` of the `n` terms done, the cursor `rc` at term `j` plus 8, the end in `re`, the
buffer in `rp`; the blocks left: the later terms' monomials', the terms' buffer, `Y`. -/
def LJ (V : Ent) (D : Nat) (bF Y : List Hole) (Ms : MachineState) (rp rc re : Reg) (ptr : Word) (buf : List Hole)
    (ebs : List (List Hole)) (n j : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  TB V D bF ((ebs.drop j).flatten ++ buf ++ Y) Ms r M g lv ∧ r rp = ptr ∧
    (r rc).toNat = ptr.toNat + 40 * j + 8 ∧ (r re).toNat = ptr.toNat + 40 * n + 8 ∧ j < n

/-- **After term `j`** (the back-edge): its monomial freed, the cursor still at it. -/
def LN (V : Ent) (D : Nat) (bF Y : List Hole) (Ms : MachineState) (rp rc re : Reg) (ptr : Word) (buf : List Hole)
    (ebs : List (List Hole)) (n j : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  TB V D bF ((ebs.drop (j + 1)).flatten ++ buf ++ Y) Ms r M g lv ∧ r rp = ptr ∧
    (r rc).toNat = ptr.toNat + 40 * j + 8 ∧ (r re).toNat = ptr.toNat + 40 * n + 8 ∧ j < n

/-- **A terms' loop's exit**: every monomial freed. -/
def LX (V : Ent) (D : Nat) (bF Y : List Hole) (Ms : MachineState) (rp : Reg) (ptr : Word) (buf : List Hole)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  TB V D bF (buf ++ Y) Ms r M g lv ∧ r rp = ptr

variable {V : Ent} {L : Link} {need : Nat}

/-- **A terms' loop** from its head with `m` terms left, by the term's and the back-edge's steps. -/
theorem loop_gen {D : Nat} {bF Y : List Hole} {Ms : MachineState} {rp rc re : Reg} {ptr : Word}
    {buf : List Hole} {ebs : List (List Hole)} {n hd bk ex : Nat}
    (hterm : ∀ j r M g lv, LJ V D bF Y Ms rp rc re ptr buf ebs n j r M g lv →
      (∀ r M g lv, LN V D bF Y Ms rp rc re ptr buf ebs n j r M g lv → At V bk r M) → At V hd r M)
    (hnext : ∀ j r M g lv, LN V D bF Y Ms rp rc re ptr buf ebs n j r M g lv →
      (∀ r M g lv, LJ V D bF Y Ms rp rc re ptr buf ebs n (j + 1) r M g lv → At V hd r M) →
      (∀ r M g lv, LX V D bF Y Ms rp ptr buf r M g lv → At V ex r M) → At V bk r M)
    (kX : ∀ r M g lv, LX V D bF Y Ms rp ptr buf r M g lv → At V ex r M) :
    ∀ m j r M g lv, j + m = n → LJ V D bF Y Ms rp rc re ptr buf ebs n j r M g lv → At V hd r M
  | 0, _, _, _, _, _, hm, hJ => absurd hJ.2.2.2.2 (by omega)
  | m + 1, j, r, M, g, lv, hm, hJ => hterm j r M g lv hJ fun r M g lv hN =>
    hnext j r M g lv hN (fun r M g lv hJ' => loop_gen hterm hnext kX m (j + 1) r M g lv (by omega) hJ') kX

/-- **The terms' facts a step reads**: term `j`'s header words in the terms' buffer, the buffer's block. -/
theorem term_rd (hO : Ok V L need) {D : Nat} {bF Y : List Hole} {Ms : MachineState} {ptr : Word}
    {cap : Nat} {buf : List Hole} (hcap0 : 0 < cap) (hw : ptr.toNat + 40 * cap < 2 ^ 64)
    (hbuf : BufH ptr (40 * cap) buf) {X : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (hT : TB V D bF (X ++ buf ++ Y) Ms r M g lv) {rc : Reg} {j : Nat} (hj : j < cap)
    (h20 : (r rc).toNat = ptr.toNat + 40 * j + 8) :
    r rc + 0xfffffffffffffff8#64 = ptr + BitVec.ofNat 64 (40 * j) ∧ r rc = ptr + BitVec.ofNat 64 (40 * j + 8) ∧
      0x20000000 ≤ ptr.toNat ∧ ptr.toNat + 40 * cap ≤ 0x78000000 ∧ ptr.toNat % 8 = 0 ∧
      M.getMem (ptr + BitVec.ofNat 64 (40 * j)) = Ms.getMem (ptr + BitVec.ofNat 64 (40 * j)) ∧
      M.getMem (ptr + BitVec.ofNat 64 (40 * j + 8)) = Ms.getMem (ptr + BitVec.ofNat 64 (40 * j + 8)) := by
  obtain ⟨⟨Mm, hB, -, -⟩, -, -, hK⟩ := hT
  rcases hbuf with ⟨h0, -⟩ | ⟨-, bb, rfl, hba, hbs⟩
  · omega
  have hbl : bb ∈ lv := hB.heap.2.1.symm.subset (by simp)
  obtain ⟨b1, b2, -, b4⟩ := fa_blk_bd hO hB.heap.1 hbl
  have hal := le_alignSize (40 * cap)
  obtain ⟨ba, bsz⟩ := bb
  simp only at hba hbs b1 b2 b4 hbl
  subst hba hbs
  have t0 : (ptr + BitVec.ofNat 64 (40 * j)).toNat = ptr.toNat + 40 * j := toNat_add_ofNat (by omega)
  have t8 : (ptr + BitVec.ofNat 64 (40 * j + 8)).toNat = ptr.toNat + 40 * j + 8 := toNat_add_ofNat (by omega)
  refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq (by rw [t8, h20]), by omega, by omega, by omega,
    hK.2 _ hbl _ (by simp only [Hole.Mem, Hole.stop]; omega),
    hK.2 _ hbl _ (by simp only [Hole.Mem, Hole.stop]; omega)⟩
  rw [t0, BitVec.toNat_add, h20]; simp only [BitVec.toNat_ofNat]; omega

/-- Static after the `used` update. -/
theorem static_used (hO : Ok V L need) {m1 : MachineState} (hS : V.env.Static m1) (v : Word) :
    V.env.Static (m1.setMem 2684362760#64 v) := by
  have hlay := V.env.layout
  have hok := V.env.alloc_ok
  unfold AllocEnv.Ok at hok
  rw [hO.fx.hae] at hlay hok; simp only [AllocEnv.image] at hlay hok
  refine V.env.static_setMem hS ?_
  show 2684362760 < _ ∨ _ ≤ 2684362760; omega

-- one executor run of 12 instructions with a call to `deallocate`
set_option rv_sym.heap true in
/-- **Labels 805 to 816**: term `j` of the first `Form`, its monomial freed where its capacity is not zero. -/
theorem term0 (hO : Ok V L need) {D : Nat} {bF Y : List Hole} {Ms : MachineState} {ptr : Word} {cap : Nat}
    {buf : List Hole} {ts : List (List Nat × LeanVM.Parameters.E)} {ebs : List (List Hole)}
    (hcap : ts.length ≤ cap) (hw : ptr.toNat + 40 * cap < 2 ^ 64) (hbuf : BufH ptr (40 * cap) buf)
    (hlen : ebs.length = ts.length)
    (hT : ∀ k (h : k < ts.length) (h' : k < ebs.length), TermAtH Ms (ptr + BitVec.ofNat 64 (40 * k)) ts[k] ebs[k])
    {j : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hJ : LJ V D bF Y Ms .x19 .x9 .x18 ptr buf ebs ts.length j r M g lv)
    (kN : ∀ r M g lv, LN V D bF Y Ms .x19 .x9 .x18 ptr buf ebs ts.length j r M g lv → At V 1606 r M) :
    At V 1610 r M := by
  obtain ⟨hTB, h21, h20, h22, hj⟩ := hJ
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  obtain ⟨⟨Mm, hB, -, hcm⟩, -, hAlc, -⟩ := id hTB
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  obtain ⟨tc, tp, h0c, h8p, htc, htw, htb⟩ := pvec_buf (hT j hj (by omega)).1
  simp only [GenF.Layouts.VecUsizeE.f0, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, addN, Nat.add_zero] at h0c h8p
  have hsplit := drop_split (ebs := ebs) (j := j) (by omega)
  obtain ⟨he0, he8, hp1, hp2, hp3, hm0, hm8⟩ := term_rd hO (X := (ebs.drop j).flatten) (by omega) hw hbuf hTB
    (by omega) h20
  rw [← hm0] at h0c
  rw [← hm8] at h8p
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨tp.toNat, alignSize (8 * tc)⟩
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after (hB.code.trans hcm)).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [1610, 1634] with [hL, hnD] using [hFree]
  · -- no buffer: nothing freed
    rw [he0, h0c] at hc
    obtain rfl : tc = 0 := by have := congrArg BitVec.toNat hc; rw [BitVec.toNat_ofNat] at this; simp at this; omega
    rw [htb.zero, List.nil_append] at hsplit
    rw [hsplit] at hTB
    exact kN _ _ _ _ ⟨tb_regs hTB rfl ⟨rfl, rfl⟩, h21, h20, h22, hj⟩
  · exact hB.static
  all_goals
    have htc0 : tc ≠ 0 := fun e => hc (by rw [he0, h0c, e])
    obtain ⟨-, bt, hbt, hbta, hbts⟩ := (htb.resolve_left fun h => htc0 (by
      have := h.1; simp only [usizeBytes, GenF.Layouts.RawVecInner.ptr] at this; omega))
    obtain ⟨ba, bsz⟩ := bt
    simp only at hbta hbts
    subst hbta hbts
    rw [hbt] at hsplit
    have hbl : (⟨tp.toNat, alignSize (8 * tc)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by rw [hsplit]; simp)
    have h11 : (M.getMem (r .x9)).toNat = tp.toNat := by rw [he8, h8p]
    have hsh : (M.getMem (r .x9 + 0xfffffffffffffff8#64) <<< 3).toNat = 8 * tc := by
      rw [he0, h0c, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
      simp only [usizeBytes, GenF.Layouts.RawVecInner.ptr] at htw; omega
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact h11
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]
  · rw [hsplit, List.singleton_append] at hTB
    obtain ⟨g', hT2⟩ := tb_free hO hTB (b := ⟨tp.toNat, alignSize (8 * tc)⟩) (by simp)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact h11)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]) hret1_14 hret1_16 hret1_15
      hret1_17
    simp only [List.cons_append, List.erase_cons_head] at hT2
    exact kN _ _ _ _ ⟨hT2 _ rfl ⟨rfl, rfl⟩, h21, h20, h22, hj⟩

set_option rv_sym.heap true in
/-- **Labels 803, 804**: the back-edge of the first `Form`'s terms' loop. -/
theorem next0 {D : Nat} {bF Y : List Hole} {Ms : MachineState} {ptr : Word}
    {buf : List Hole} {ebs : List (List Hole)} {n : Nat} (hO : Ok V L need) (hlen : ebs.length = n)
    (_hw : ptr.toNat + 40 * n < 2 ^ 64) {j : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hN : LN V D bF Y Ms .x19 .x9 .x18 ptr buf ebs n j r M g lv)
    (kJ : ∀ r M g lv, LJ V D bF Y Ms .x19 .x9 .x18 ptr buf ebs n (j + 1) r M g lv → At V 1610 r M)
    (kX : ∀ r M g lv, LX V D bF Y Ms .x19 ptr buf r M g lv → At V 1634 r M) : At V 1606 r M := by
  obtain ⟨hTB, h21, h20, h22, hj⟩ := hN
  have hp := hO.fx.hp
  have h2 := hTB.1.choose_spec.1.hsp
  have hAlc := hTB.2.2.1
  have he : (r .x9 + 40#64).toNat = ptr.toNat + 40 * (j + 1) + 8 := by
    rw [BitVec.toNat_add, h20]; simp only [BitVec.toNat_ofNat]; omega
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [1610, 1634]
  · have e := congrArg BitVec.toNat hc
    rw [he, h22] at e
    have hd : ebs.drop (j + 1) = [] := List.drop_eq_nil_of_le (by omega)
    rw [hd, List.flatten_nil, List.nil_append] at hTB
    exact kX _ _ _ _ ⟨tb_regs hTB rfl ⟨rfl, rfl⟩, h21⟩
  · have hne : j + 1 ≠ n := fun e => hc (BitVec.eq_of_toNat_eq (by rw [he, h22, e]))
    exact kJ _ _ _ _ ⟨tb_regs hTB rfl ⟨rfl, rfl⟩, h21, he, h22, by omega⟩

-- one executor run of 12 instructions with a call to `deallocate`
set_option rv_sym.heap true in
/-- **Labels 841 to 852**: term `j` of the second `Form`, its monomial freed where its capacity is not zero. -/
theorem term1 (hO : Ok V L need) {D : Nat} {bF Y : List Hole} {Ms : MachineState} {ptr : Word} {cap : Nat}
    {buf : List Hole} {ts : List (List Nat × LeanVM.Parameters.E)} {ebs : List (List Hole)}
    (hcap : ts.length ≤ cap) (hw : ptr.toNat + 40 * cap < 2 ^ 64) (hbuf : BufH ptr (40 * cap) buf)
    (hlen : ebs.length = ts.length)
    (hT : ∀ k (h : k < ts.length) (h' : k < ebs.length), TermAtH Ms (ptr + BitVec.ofNat 64 (40 * k)) ts[k] ebs[k])
    {j : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hJ : LJ V D bF Y Ms .x9 .x18 .x19 ptr buf ebs ts.length j r M g lv)
    (kN : ∀ r M g lv, LN V D bF Y Ms .x9 .x18 .x19 ptr buf ebs ts.length j r M g lv → At V 1678 r M) :
    At V 1682 r M := by
  obtain ⟨hTB, h21, h20, h22, hj⟩ := hJ
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  obtain ⟨⟨Mm, hB, -, hcm⟩, -, hAlc, -⟩ := id hTB
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  obtain ⟨tc, tp, h0c, h8p, htc, htw, htb⟩ := pvec_buf (hT j hj (by omega)).1
  simp only [GenF.Layouts.VecUsizeE.f0, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, addN, Nat.add_zero] at h0c h8p
  have hsplit := drop_split (ebs := ebs) (j := j) (by omega)
  obtain ⟨he0, he8, hp1, hp2, hp3, hm0, hm8⟩ := term_rd hO (X := (ebs.drop j).flatten) (by omega) hw hbuf hTB
    (by omega) h20
  rw [← hm0] at h0c
  rw [← hm8] at h8p
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨tp.toNat, alignSize (8 * tc)⟩
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after (hB.code.trans hcm)).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [1682, 1706] with [hL, hnD] using [hFree]
  · -- no buffer: nothing freed
    rw [he0, h0c] at hc
    obtain rfl : tc = 0 := by have := congrArg BitVec.toNat hc; rw [BitVec.toNat_ofNat] at this; simp at this; omega
    rw [htb.zero, List.nil_append] at hsplit
    rw [hsplit] at hTB
    exact kN _ _ _ _ ⟨tb_regs hTB rfl ⟨rfl, rfl⟩, h21, h20, h22, hj⟩
  · exact hB.static
  all_goals
    have htc0 : tc ≠ 0 := fun e => hc (by rw [he0, h0c, e])
    obtain ⟨-, bt, hbt, hbta, hbts⟩ := (htb.resolve_left fun h => htc0 (by
      have := h.1; simp only [usizeBytes, GenF.Layouts.RawVecInner.ptr] at this; omega))
    obtain ⟨ba, bsz⟩ := bt
    simp only at hbta hbts
    subst hbta hbts
    rw [hbt] at hsplit
    have hbl : (⟨tp.toNat, alignSize (8 * tc)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by rw [hsplit]; simp)
    have h11 : (M.getMem (r .x18)).toNat = tp.toNat := by rw [he8, h8p]
    have hsh : (M.getMem (r .x18 + 0xfffffffffffffff8#64) <<< 3).toNat = 8 * tc := by
      rw [he0, h0c, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
      simp only [usizeBytes, GenF.Layouts.RawVecInner.ptr] at htw; omega
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact h11
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]
  · rw [hsplit, List.singleton_append] at hTB
    obtain ⟨g', hT2⟩ := tb_free hO hTB (b := ⟨tp.toNat, alignSize (8 * tc)⟩) (by simp)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact h11)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]) hret1_14 hret1_16 hret1_15
      hret1_17
    simp only [List.cons_append, List.erase_cons_head] at hT2
    exact kN _ _ _ _ ⟨hT2 _ rfl ⟨rfl, rfl⟩, h21, h20, h22, hj⟩

set_option rv_sym.heap true in
/-- **Labels 839, 840**: the back-edge of the second `Form`'s terms' loop. -/
theorem next1 {D : Nat} {bF Y : List Hole} {Ms : MachineState} {ptr : Word}
    {buf : List Hole} {ebs : List (List Hole)} {n : Nat} (hO : Ok V L need) (hlen : ebs.length = n)
    (_hw : ptr.toNat + 40 * n < 2 ^ 64) {j : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hN : LN V D bF Y Ms .x9 .x18 .x19 ptr buf ebs n j r M g lv)
    (kJ : ∀ r M g lv, LJ V D bF Y Ms .x9 .x18 .x19 ptr buf ebs n (j + 1) r M g lv → At V 1682 r M)
    (kX : ∀ r M g lv, LX V D bF Y Ms .x9 ptr buf r M g lv → At V 1706 r M) : At V 1678 r M := by
  obtain ⟨hTB, h21, h20, h22, hj⟩ := hN
  have hp := hO.fx.hp
  have h2 := hTB.1.choose_spec.1.hsp
  have hAlc := hTB.2.2.1
  have he : (r .x18 + 40#64).toNat = ptr.toNat + 40 * (j + 1) + 8 := by
    rw [BitVec.toNat_add, h20]; simp only [BitVec.toNat_ofNat]; omega
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [1682, 1706]
  · have e := congrArg BitVec.toNat hc
    rw [he, h22] at e
    have hd : ebs.drop (j + 1) = [] := List.drop_eq_nil_of_le (by omega)
    rw [hd, List.flatten_nil, List.nil_append] at hTB
    exact kX _ _ _ _ ⟨tb_regs hTB rfl ⟨rfl, rfl⟩, h21⟩
  · have hne : j + 1 ≠ n := fun e => hc (BitVec.eq_of_toNat_eq (by rw [he, h22, e]))
    exact kJ _ _ _ _ ⟨tb_regs hTB rfl ⟨rfl, rfl⟩, h21, he, h22, by omega⟩


/-- **A terms' loop entered**, from a `Form`'s blocks, its buffer then its terms' monomials. -/
theorem ent (hO : Ok V L need) {D : Nat} {bF Y : List Hole} {Ms : MachineState} {ptr : Word} {cap n : Nat}
    {buf : List Hole} {ebs : List (List Hole)} (hn : n ≤ cap) (hw : ptr.toNat + 40 * cap < 2 ^ 64)
    (hbuf : BufH ptr (40 * cap) buf) {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hT : TB V D bF (buf ++ ebs.flatten ++ Y) Ms R M g lv) (hpos : n ≠ 0) {rp rc re : Reg} {p w : Word}
    (hp : p = ptr) (hwv : w = BitVec.ofNat 64 n) (hx : R rp = p) (hc : R rc = p + 8#64)
    (he : R re = R rc + (w <<< 5 + w <<< 3)) : LJ V D bF Y Ms rp rc re ptr buf ebs n 0 R M g lv := by
  have hbb := buf_blk hbuf (by decide) (by omega)
  subst hbb hp hwv
  have hbl : (⟨p.toNat, alignSize (40 * cap)⟩ : Hole) ∈ lv := hT.1.choose_spec.1.heap.2.1.symm.subset (by simp)
  obtain ⟨-, b2, -, -⟩ := fa_blk_bd hO hT.1.choose_spec.1.heap.1 hbl
  simp only at b2
  have hal := le_alignSize (40 * cap)
  have t20 : (R rc).toNat = p.toNat + 8 := by
    rw [hc, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  refine ⟨tb_perm hT ?_, hx, by omega, ?_, by omega⟩
  · simpa only [List.drop_zero, List.append_assoc] using
      (List.perm_append_comm (l₁ := [_]) (l₂ := ebs.flatten)).append_right Y
  rw [he, BitVec.toNat_add, t20, Drop.VecVecForm.sh53 (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
  omega

/-- **A `Form` without terms**: its loop skipped. -/
theorem entx {D : Nat} {bF Y : List Hole} {Ms : MachineState} {ptr : Word} {buf : List Hole}
    {ebs : List (List Hole)} (hlen : ebs.length = 0) {R : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (hT : TB V D bF (buf ++ ebs.flatten ++ Y) Ms R M g lv) {rp : Reg} (hx : R rp = ptr) :
    LX V D bF Y Ms rp ptr buf R M g lv := by
  rw [List.length_eq_zero_iff] at hlen
  subst hlen
  exact ⟨by simpa using hT, hx⟩

-- one executor run of 13 instructions with a call to `deallocate`
set_option rv_sym.heap true in
/-- **Labels 817 to 829**: the first `Form`'s terms' buffer freed. -/
theorem partB (hO : Ok V L need) {D : Nat} {bF Y : List Hole} {Ms : MachineState} {ptr0 : Word} {cap0 : Nat}
    {buf0 : List Hole} (hc0 : Ms.getMem (sl V.sp 0xf0) = BitVec.ofNat 64 cap0) (hcap0 : cap0 < 2 ^ 64)
    (hw0 : ptr0.toNat + 40 * cap0 < 2 ^ 64) (hbuf0 : BufH ptr0 (40 * cap0) buf0)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hX : LX V D bF Y Ms .x19 ptr0 buf0 r M g lv)
    (kY : ∀ r M g lv, TB V D bF Y Ms r M g lv → At V 1660 r M) : At V 1634 r M := by
  obtain ⟨hTB, h21⟩ := hX
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  obtain ⟨⟨Mm, hB, -, hcm⟩, -, hAlc, hK⟩ := id hTB
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨ptr0.toNat, alignSize (40 * cap0)⟩
  have hm0 : M.getMem (V.sp + 240#64) = BitVec.ofNat 64 cap0 := (hK.1 _ (by decide)).trans hc0
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after (hB.code.trans hcm)).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [1660] with [hL, hnD] using [hFree]
  · obtain rfl : cap0 = 0 := (ofNat_eq hcap0 (by decide)).1 (hm0.symm.trans hc)
    rw [show buf0 = [] from BufH.zero (by simpa using hbuf0), List.nil_append] at hTB
    exact kY _ _ _ _ (tb_regs hTB rfl ⟨rfl, rfl⟩)
  · exact hB.static
  all_goals
    have hc0' : cap0 ≠ 0 := fun e => hc (by rw [hm0, e])
    have hbb := buf_blk hbuf0 (by decide) hc0'
    subst hbb
    have hbl : (⟨ptr0.toNat, alignSize (40 * cap0)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
    obtain ⟨-, b2, -, -⟩ := fa_blk_bd hO hat hbl
    simp only at b2
    have hal := le_alignSize (40 * cap0)
    have hsh : (M.getMem (V.sp + 240#64) <<< 5 + M.getMem (V.sp + 240#64) <<< 3).toNat = 40 * cap0 := by
      rw [hm0, Drop.VecVecForm.sh53 (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h21]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]
  · obtain ⟨g', hT2⟩ := tb_free hO hTB (b := ⟨ptr0.toNat, alignSize (40 * cap0)⟩) (by simp)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h21])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]) hret1_14 hret1_16 hret1_15
      hret1_17
    simp only [List.singleton_append, List.erase_cons_head] at hT2
    exact kY _ _ _ _ (hT2 _ rfl ⟨rfl, rfl⟩)

set_option rv_sym.heap true in
/-- **Labels 830 to 838**: the second `Form`'s terms' loop entered, or skipped. -/
theorem partB2 (hO : Ok V L need) {D : Nat} {bF : List Hole} {Ms : MachineState}
    {ptr1 : Word} {cap1 n1 : Nat} {buf1 : List Hole} {ebs1 : List (List Hole)}
    (h1p : Ms.getMem (sl V.sp 0x110) = ptr1) (h1l : Ms.getMem (sl V.sp 0x118) = BitVec.ofNat 64 n1)
    (hn1 : n1 ≤ cap1) (hw1 : ptr1.toNat + 40 * cap1 < 2 ^ 64) (hbuf1 : BufH ptr1 (40 * cap1) buf1)
    (hlen1 : ebs1.length = n1) {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hY : TB V D bF (buf1 ++ ebs1.flatten ++ []) Ms r M g lv)
    (kJ : ∀ r M g lv, LJ V D bF [] Ms .x9 .x18 .x19 ptr1 buf1 ebs1 n1 0 r M g lv → At V 1682 r M)
    (kX : ∀ r M g lv, LX V D bF [] Ms .x9 ptr1 buf1 r M g lv → At V 1706 r M) : At V 1660 r M := by
  have hp := hO.fx.hp
  obtain ⟨⟨Mm, hB, -, hcm⟩, -, hAlc, hK⟩ := id hY
  have h2 := hB.hsp
  have e1 : M.getMem (V.sp + 272#64) = ptr1 := (hK.1 0x110 (by decide)).trans h1p
  have e2 : M.getMem (V.sp + 280#64) = BitVec.ofNat 64 n1 := (hK.1 0x118 (by decide)).trans h1l
  have hfr := hO.fr
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after (hB.code.trans hcm)).callee (by omega)
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [1682, 1706]
  · obtain rfl : n1 = 0 := (ofNat_eq (by omega) (by decide)).1 (e2.symm.trans hc)
    exact kX _ _ _ _ (entx hlen1 (tb_regs hY rfl ⟨rfl, rfl⟩) e1)
  · exact kJ _ _ _ _ (ent hO hn1 hw1 hbuf1 (tb_regs hY rfl ⟨rfl, rfl⟩) (fun e => hc (by rw [e2, e])) e1 e2 rfl rfl
      rfl)

/-- **The return's facts from the tail's state without blocks left**. -/
theorem cr_of {D : Nat} {bF : List Hole} {Ms : MachineState} {r : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (hT : TB V D bF [] Ms r M g lv) :
    Saved V.sp V.R0 M ∧ HeapAt V.env V.live V.τ D bF M g lv ∧
      FlushesAtH M (V.R0 .x10) (flushesArithRust V.op V.mul) bF ∧ FrameW (OutW V) V.m0 M ∧ V.env.Static M ∧
      M.code = V.m0.code := by
  obtain ⟨⟨Mm, hB, hFm, hcm⟩, hF, -, -⟩ := hT
  exact ⟨hB.km, by simpa using hB.heap, hF, FrameW.trans hFm hB.frame fun a h => .inl h, hB.static,
    hB.code.trans hcm⟩

-- one executor run of 27 instructions with a call to `deallocate`
set_option rv_sym.heap true in
/-- **Labels 853 to 879**: the second `Form`'s terms' buffer freed, the saves and `sp` restored, to the return. -/
theorem partC (hO : Ok V L need) {D : Nat} {bF : List Hole} {Ms : MachineState}
    {ptr1 : Word} {cap1 : Nat} {buf1 : List Hole} (hc1 : Ms.getMem (sl V.sp 0x108) = BitVec.ofNat 64 cap1)
    (hcap1 : cap1 < 2 ^ 64) (hbuf1 : BufH ptr1 (40 * cap1) buf1)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hX : LX V D bF [] Ms .x9 ptr1 buf1 r M g lv) (k : From V (V.on CR D) 1760) : At V 1706 r M := by
  obtain ⟨hTB, h21⟩ := hX
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  obtain ⟨⟨Mm, hB, -, hcm⟩, -, hAlc, hK⟩ := id hTB
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨ptr1.toNat, alignSize (40 * cap1)⟩
  have hm0 : M.getMem (V.sp + 264#64) = BitVec.ofNat 64 cap1 := (hK.1 _ (by decide)).trans hc1
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after (hB.code.trans hcm)).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [1760] with [hL, hnD] using [hFree]
  · obtain rfl : cap1 = 0 := (ofNat_eq hcap1 (by decide)).1 (hm0.symm.trans hc)
    rw [show buf1 = [] from BufH.zero (by simpa using hbuf1), List.nil_append] at hTB
    obtain ⟨⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩, hH, hF, hW, hS, hcd⟩ := cr_of hTB
    refine k _ _ _ _ ⟨bF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hH, hF, hW, hS, hcd⟩
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x1]; exact s1
    · rw [Tactic.rf_get_x8]; exact s2
    · rw [Tactic.rf_get_x9]; exact s3
    · rw [Tactic.rf_get_x18]; exact s4
    · rw [Tactic.rf_get_x19]; exact s5
    · rw [Tactic.rf_get_x20]; exact s6
    · rw [Tactic.rf_get_x21]; exact s7
    · rw [Tactic.rf_get_x22]; exact s8
    · rw [Tactic.rf_get_x23]; exact s9
    · rw [Tactic.rf_get_x24]; exact s10
    · rw [Tactic.rf_get_x25]; exact s11
    · rw [Tactic.rf_get_x26]; exact s12
    · rw [Tactic.rf_get_x27]; exact s13
  · exact hB.static
  all_goals
    have hc0' : cap1 ≠ 0 := fun e => hc (by rw [hm0, e])
    have hbb := buf_blk hbuf1 (by decide) hc0'
    subst hbb
    have hbl : (⟨ptr1.toNat, alignSize (40 * cap1)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
    obtain ⟨-, b2, -, -⟩ := fa_blk_bd hO hat hbl
    simp only at b2
    have hal := le_alignSize (40 * cap1)
    have hsh : (M.getMem (V.sp + 264#64) <<< 5 + M.getMem (V.sp + 264#64) <<< 3).toNat = 40 * cap1 := by
      rw [hm0, Drop.VecVecForm.sh53 (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h21]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]
  · obtain ⟨g', hT2⟩ := tb_free hO hTB (b := ⟨ptr1.toNat, alignSize (40 * cap1)⟩) (by simp)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h21])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]) hret1_14 hret1_16 hret1_15
      hret1_17
    simp only [List.append_nil, List.erase_cons_head] at hT2
    have hss := V.env.stat_le_stack
    rw [hO.fx.hae] at hss; simp only [AllocEnv.image] at hss
    have hne : ∀ o, o < 0x1a0 → (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)).getMem (sl V.sp o) =
        m1.getMem (sl V.sp o) := fun o ho => MachineState.getMem_setMem_ne fun he => by
      have := congrArg BitVec.toNat he; rw [fa_sl_toNat hO ho, BitVec.toNat_ofNat] at this; omega
    have hT3 := hT2 (fun x => if x = .x22 then 0xa0002008#64 else if x = .x8 then 0xa0002010#64 else V.sp)
        (by simp) ⟨by simp, by simp⟩
    have hne' : ∀ o, o < 0x1a0 → m1.getMem (V.sp + BitVec.ofNat 64 o) =
        (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)).getMem (V.sp + BitVec.ofNat 64 o) :=
      fun o ho => (hne o ho).symm
    generalize m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11) = M2 at hT3 hne' ⊢
    obtain ⟨⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩, hH, hF, hW, hS, hcd⟩ := cr_of hT3
    have t2 : m1.getMem (V.sp + 400#64) = V.R0 .x8 := (hne' 400 (by decide)).trans s2
    have t4 : m1.getMem (V.sp + 384#64) = V.R0 .x18 := (hne' 384 (by decide)).trans s4
    have t6 : m1.getMem (V.sp + 368#64) = V.R0 .x20 := (hne' 368 (by decide)).trans s6
    have t8 : m1.getMem (V.sp + 352#64) = V.R0 .x22 := (hne' 352 (by decide)).trans s8
    have t10 : m1.getMem (V.sp + 336#64) = V.R0 .x24 := (hne' 336 (by decide)).trans s10
    have t12 : m1.getMem (V.sp + 320#64) = V.R0 .x26 := (hne' 320 (by decide)).trans s12
    refine k _ _ g' _ ⟨bF, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hH, hF, hW, hS, hcd⟩
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x1]; exact s1
    · rw [Tactic.rf_get_x8]; exact t2
    · rw [Tactic.rf_get_x9]; exact s3
    · rw [Tactic.rf_get_x18]; exact t4
    · rw [Tactic.rf_get_x19]; exact s5
    · rw [Tactic.rf_get_x20]; exact t6
    · rw [Tactic.rf_get_x21]; exact s7
    · rw [Tactic.rf_get_x22]; exact t8
    · rw [Tactic.rf_get_x23]; exact s9
    · rw [Tactic.rf_get_x24]; exact t10
    · rw [Tactic.rf_get_x25]; exact s11
    · rw [Tactic.rf_get_x26]; exact t12
    · rw [Tactic.rf_get_x27]; exact s13

end T

end Rv64mc.ProofF.Layout.FlushesArith

/-- info: 'Rv64mc.ProofF.Layout.FlushesArith.T.loop_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FlushesArith.T.loop_gen

/-- info: 'Rv64mc.ProofF.Layout.FlushesArith.T.term0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FlushesArith.T.term0

/-- info: 'Rv64mc.ProofF.Layout.FlushesArith.T.next0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FlushesArith.T.next0

/-- info: 'Rv64mc.ProofF.Layout.FlushesArith.T.term1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FlushesArith.T.term1

/-- info: 'Rv64mc.ProofF.Layout.FlushesArith.T.next1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FlushesArith.T.next1

/-- info: 'Rv64mc.ProofF.Layout.FlushesArith.T.ent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FlushesArith.T.ent

/-- info: 'Rv64mc.ProofF.Layout.FlushesArith.T.partB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FlushesArith.T.partB

/-- info: 'Rv64mc.ProofF.Layout.FlushesArith.T.partB2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FlushesArith.T.partB2

/-- info: 'Rv64mc.ProofF.Layout.FlushesArith.T.partC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FlushesArith.T.partC
