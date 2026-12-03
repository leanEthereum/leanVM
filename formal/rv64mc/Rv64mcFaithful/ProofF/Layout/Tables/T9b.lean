/-
  Rv64mcFaithful.ProofF.Layout.Tables.T9b

  **T9b of `tables`** (`GT9b`, labels 1093 to 1165): the cell's `values: [Form; 2]` dropped, each `Form` by its
  terms' loop (each monomial's buffer freed where its capacity is not zero) and then its terms' buffer, to the
  cell's end (label 366).

  ## Main definitions

  * `LJ`, `LX`: a terms' loop's head and exit

  ## Main results

  * `gT9b`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.Free
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Tables (Link)

/-- **A terms' loop's head**: `j` of the `n` terms done, the cursor `s4` at term `j` plus 8, the end in `s6`, the
buffer in `s5`; the blocks left: the `Flushes`', the later terms' monomials', the terms' buffer, `rest`. -/
def LJ (V : Ent) (D c : Nat) (Ms : MachineState) (bF rest : List Hole) (ptr : Word) (buf : List Hole)
    (ebs : List (List Hole)) (n j : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ (ebs.drop j).flatten ++ buf ++ rest) r M g lv ∧
    LoopRegs V.sp r ∧ r .x19 = BitVec.ofNat 64 c ∧ r .x21 = ptr ∧ (r .x20).toNat = ptr.toNat + 40 * j + 8 ∧
    (r .x22).toNat = ptr.toNat + 40 * n + 8 ∧ j < n ∧ Kp V lv Ms M

/-- **A terms' loop's exit**: every monomial freed. -/
def LX (V : Ent) (D c : Nat) (Ms : MachineState) (bF rest : List Hole) (ptr : Word) (buf : List Hole)
    (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ buf ++ rest) r M g lv ∧ LoopRegs V.sp r ∧
    r .x19 = BitVec.ofNat 64 c ∧ r .x21 = ptr ∧ Kp V lv Ms M

variable {V : Ent} {L : Link} {need : Nat}

/-- A block in use lies in the heap, 8-aligned, at least a header. -/
theorem blk_bd (hO : Ok V L need) {M : MachineState} {g : LHeap} {lv : List Hole}
    (hA : AllocAt V.env.alloc M g lv) {b : Hole} (hb : b ∈ lv) :
    0x20000000 ≤ b.addr ∧ b.addr + b.size ≤ 0x78000000 ∧ 16 ≤ b.size ∧ b.addr % 8 = 0 := by
  have hk := hA.1.2.2.1.block b hb
  have hbot := hA.1.1
  have htp := hA.1.2.1
  rw [hO.fx.hae] at hbot htp
  simp only [AllocEnv.image, Hole.stop, minSize] at hbot htp hk
  omega

theorem erase_mid {bF R : List Hole} {b : Hole} : ((bF ++ b :: R).erase b).Perm (bF ++ R) := by
  have := (List.perm_middle (a := b) (l₁ := bF) (l₂ := R)).erase b
  rwa [List.erase_cons_head] at this

/-- **A plain vector's blocks are its buffer's.** -/
theorem pvec_buf {α : Type} {sz : Nat} {E : MachineState → Word → α → Prop} {M : MachineState} {a : Word}
    {xs : List α} {bs : List Hole} (h : PVecAtH sz E M a xs bs) :
    ∃ (cap : Nat) (ptr : Word), M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 cap ∧
      M.getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = ptr ∧ cap < 2 ^ 64 ∧ ptr.toNat + sz * cap < 2 ^ 64 ∧
      BufH ptr (sz * cap) bs := by
  obtain ⟨cap, ptr, buf, ebs, h0, h8, -, -, hlt, hw, hb, hlen, he, rfl⟩ := h
  have : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun x hx => by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
    exact (he k (by omega) hk).2
  rw [this, List.append_nil]
  exact ⟨cap, ptr, h0, h8, hlt, hw, hb⟩

/-- **After term `j`** (the back-edge): its monomial freed, the cursor still at it. -/
def LN (V : Ent) (D c : Nat) (Ms : MachineState) (bF rest : List Hole) (ptr : Word) (buf : List Hole)
    (ebs : List (List Hole)) (n j : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ (ebs.drop (j + 1)).flatten ++ buf ++ rest) r M g lv ∧
    LoopRegs V.sp r ∧ r .x19 = BitVec.ofNat 64 c ∧ r .x21 = ptr ∧ (r .x20).toNat = ptr.toNat + 40 * j + 8 ∧
    (r .x22).toNat = ptr.toNat + 40 * n + 8 ∧ j < n ∧ Kp V lv Ms M

theorem drop_split {ebs : List (List Hole)} {j : Nat} (hj : j < ebs.length) :
    (ebs.drop j).flatten = ebs[j] ++ (ebs.drop (j + 1)).flatten := by
  rw [List.drop_eq_getElem_cons hj, List.flatten_cons]

/-- **The terms' facts a step reads**: term `j`'s header words in the terms' buffer, the buffer's block. -/
theorem term_rd (hO : Ok V L need) {D : Nat} {Ms : MachineState} {bF rest : List Hole} {ptr : Word}
    {cap : Nat} {buf : List Hole} (hcap0 : 0 < cap) (hw : ptr.toNat + 40 * cap < 2 ^ 64)
    (hbuf : BufH ptr (40 * cap) buf) {B : List Hole} {r : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ B ++ buf ++ rest) r M g lv)
    (hK : Kp V lv Ms M) {j : Nat} (hj : j < cap) (h20 : (r .x20).toNat = ptr.toNat + 40 * j + 8) :
    r .x20 + 0xfffffffffffffff8#64 = ptr + BitVec.ofNat 64 (40 * j) ∧ r .x20 = ptr + BitVec.ofNat 64 (40 * j + 8) ∧
      0x20000000 ≤ ptr.toNat ∧ ptr.toNat + 40 * cap ≤ 0x78000000 ∧ ptr.toNat % 8 = 0 ∧
      M.getMem (ptr + BitVec.ofNat 64 (40 * j)) = Ms.getMem (ptr + BitVec.ofNat 64 (40 * j)) ∧
      M.getMem (ptr + BitVec.ofNat 64 (40 * j + 8)) = Ms.getMem (ptr + BitVec.ofNat 64 (40 * j + 8)) := by
  rcases hbuf with ⟨h0, -⟩ | ⟨-, bb, rfl, hba, hbs⟩
  · omega
  have hbl : bb ∈ lv := hB.heap.2.1.symm.subset (by simp)
  obtain ⟨b1, b2, -, b4⟩ := blk_bd hO hB.heap.1 hbl
  have hal := le_alignSize' (40 * cap)
  obtain ⟨ba, bsz⟩ := bb
  simp only at hba hbs b1 b2 b4 hbl
  subst hba hbs
  have t0 : (ptr + BitVec.ofNat 64 (40 * j)).toNat = ptr.toNat + 40 * j := toNat_add_ofNat (by omega)
  have t8 : (ptr + BitVec.ofNat 64 (40 * j + 8)).toNat = ptr.toNat + 40 * j + 8 := toNat_add_ofNat (by omega)
  refine ⟨BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq (by rw [t8, h20]), by omega, by omega, by omega,
    hK.2 _ hbl _ (by simp only [Hole.Mem, Hole.stop]; omega),
    hK.2 _ hbl _ (by simp only [Hole.Mem, Hole.stop]; omega)⟩
  rw [t0, BitVec.toNat_add, h20]; simp only [BitVec.toNat_ofNat]; omega

set_option maxHeartbeats 1000000 in
-- one executor run of 14 instructions with a call to `deallocate`
set_option rv_sym.heap true in
theorem term0 (hO : Ok V L need) {D c : Nat} {Ms : MachineState} {bF rest : List Hole} {ptr : Word} {cap : Nat}
    {buf : List Hole} {ts : List (List Nat × LeanVM.Parameters.E)} {ebs : List (List Hole)}
    (hcap : ts.length ≤ cap) (hw : ptr.toNat + 40 * cap < 2 ^ 64) (hbuf : BufH ptr (40 * cap) buf)
    (hlen : ebs.length = ts.length)
    (hT : ∀ k (h : k < ts.length) (h' : k < ebs.length), TermAtH Ms (ptr + BitVec.ofNat 64 (40 * k)) ts[k] ebs[k])
    {j : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hJ : LJ V D c Ms bF rest ptr buf ebs ts.length j r M g lv)
    (kN : ∀ r M g lv, LN V D c Ms bF rest ptr buf ebs ts.length j r M g lv → At V 2204 r M) : At V 2208 r M := by
  obtain ⟨hB, hLR, h19, h21, h20, h22, hj, hK⟩ := hJ
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  obtain ⟨tc, tp, h0c, h8p, htc, htw, htb⟩ := pvec_buf (hT j hj (by omega)).1
  simp only [GenF.Layouts.VecUsizeE.f0, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, addN, Nat.add_zero] at h0c h8p
  obtain ⟨he0, he8, hp1, hp2, hp3, hm0, hm8⟩ := term_rd hO (by omega) hw hbuf hB hK (by omega) h20
  rw [← hm0] at h0c
  rw [← hm8] at h8p
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨tp.toNat, alignSize (8 * tc)⟩
  have hR := And.intro h2 (And.intro hLR.1.1 hLR.1.2)
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  have hsplit := drop_split (ebs := ebs) (j := j) (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [2208, 2232] with [hL, hnD] using [hFree]
  · -- no buffer: nothing freed
    rw [he0, h0c] at hc
    obtain rfl : tc = 0 := by have := congrArg BitVec.toNat hc; rw [BitVec.toNat_ofNat] at this; simp at this; omega
    rw [htb.zero, List.nil_append] at hsplit
    rw [hsplit] at hB
    exact kN _ _ _ _ ⟨{ hB with hsp := rfl }, ⟨⟨rfl, rfl⟩, hLR.2⟩, h19, h21, h20, h22, hj, hK⟩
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
    have h11 : (M.getMem (r .x20)).toNat = tp.toNat := by rw [he8, h8p]
    have hsh : (M.getMem (r .x20 + 0xfffffffffffffff8#64) <<< 3).toNat = 8 * tc := by
      rw [he0, h0c, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
      simp only [usizeBytes, GenF.Layouts.RawVecInner.ptr] at htw; omega
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact h11
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]
  · obtain ⟨l', hd, -, -, hA4, hF4⟩ := dealloc_site (offs_of_image hO.fx.hae) hat hbl
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact h11)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh])
      hret1_14 hret1_16 (a := 2684362760#64) (by rw [hO.fx.hae]; rfl) rfl
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hF4
    have hS2 : V.env.Static (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) := by
      have hlay := V.env.layout
      have hok := V.env.alloc_ok
      unfold AllocEnv.Ok at hok
      rw [hO.fx.hae] at hlay hok; simp only [AllocEnv.image] at hlay hok
      refine V.env.static_setMem hret1_15 ?_
      show 2684362760 < _ ∨ _ ≤ 2684362760; omega
    have hb : (⟨tp.toNat, alignSize (8 * tc)⟩ : Hole) ∈ bF ++ (ebs.drop j).flatten ++ buf ++ rest := by
      rw [hsplit]; simp
    have hB2 := base_free hO hB hb hd hA4 hF4 hS2 (by rw [MachineState.code_setMem, hret1_17])
      (r' := fun _ => V.sp) rfl
    rw [hsplit, show bF ++ ([(⟨tp.toNat, alignSize (8 * tc)⟩ : Hole)] ++ (ebs.drop (j + 1)).flatten) ++ buf ++
      rest = bF ++ ⟨tp.toNat, alignSize (8 * tc)⟩ :: ((ebs.drop (j + 1)).flatten ++ buf ++ rest) by simp] at hB2
    have hB3 := base_perm hB2 erase_mid
    exact kN _ _ _ _ ⟨{ base_perm hB3 (by simp only [List.append_assoc]; rfl) with hsp := rfl },
      ⟨⟨rfl, rfl⟩, hLR.2⟩,
      h19, h21, h20, h22, hj, hK.step hO hat (fun c hc => List.mem_of_mem_erase hc) hF4⟩

set_option rv_sym.heap true in
theorem next0 (hO : Ok V L need) {D c : Nat} {Ms : MachineState} {bF rest : List Hole} {ptr : Word}
    {buf : List Hole} {ebs : List (List Hole)} {n : Nat} (hlen : ebs.length = n) (_hw : ptr.toNat + 40 * n < 2 ^ 64)
    {j : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hN : LN V D c Ms bF rest ptr buf ebs n j r M g lv)
    (kJ : ∀ r M g lv, LJ V D c Ms bF rest ptr buf ebs n (j + 1) r M g lv → At V 2208 r M)
    (kX : ∀ r M g lv, LX V D c Ms bF rest ptr buf r M g lv → At V 2232 r M) : At V 2204 r M := by
  obtain ⟨hB, hLR, h19, h21, h20, h22, hj, hK⟩ := hN
  have hp := hO.fx.hp
  have h2 := hB.hsp
  have he : (r .x20 + 40#64).toNat = ptr.toNat + 40 * (j + 1) + 8 := by
    rw [BitVec.toNat_add, h20]; simp only [BitVec.toNat_ofNat]; omega
  have hR := And.intro h2 (And.intro hLR.1.1 hLR.1.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [2208, 2232]
  · have e := congrArg BitVec.toNat hc
    rw [he, h22] at e
    have hd : ebs.drop (j + 1) = [] := List.drop_eq_nil_of_le (by omega)
    rw [hd, List.flatten_nil, List.append_nil] at hB
    exact kX _ _ _ _ ⟨{ hB with hsp := rfl }, ⟨⟨rfl, rfl⟩, hLR.2⟩, h19, h21, hK⟩
  · have hne : j + 1 ≠ n := fun e => hc (BitVec.eq_of_toNat_eq (by rw [he, h22, e]))
    exact kJ _ _ _ _ ⟨{ hB with hsp := rfl }, ⟨⟨rfl, rfl⟩, hLR.2⟩, h19, h21, he, h22, by omega, hK⟩

set_option maxHeartbeats 1000000 in
-- one executor run of 14 instructions with a call to `deallocate`
set_option rv_sym.heap true in
theorem term1 (hO : Ok V L need) {D c : Nat} {Ms : MachineState} {bF rest : List Hole} {ptr : Word} {cap : Nat}
    {buf : List Hole} {ts : List (List Nat × LeanVM.Parameters.E)} {ebs : List (List Hole)}
    (hcap : ts.length ≤ cap) (hw : ptr.toNat + 40 * cap < 2 ^ 64) (hbuf : BufH ptr (40 * cap) buf)
    (hlen : ebs.length = ts.length)
    (hT : ∀ k (h : k < ts.length) (h' : k < ebs.length), TermAtH Ms (ptr + BitVec.ofNat 64 (40 * k)) ts[k] ebs[k])
    {j : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hJ : LJ V D c Ms bF rest ptr buf ebs ts.length j r M g lv)
    (kN : ∀ r M g lv, LN V D c Ms bF rest ptr buf ebs ts.length j r M g lv → At V 2276 r M) : At V 2280 r M := by
  obtain ⟨hB, hLR, h19, h21, h20, h22, hj, hK⟩ := hJ
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  obtain ⟨tc, tp, h0c, h8p, htc, htw, htb⟩ := pvec_buf (hT j hj (by omega)).1
  simp only [GenF.Layouts.VecUsizeE.f0, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, addN, Nat.add_zero] at h0c h8p
  obtain ⟨he0, he8, hp1, hp2, hp3, hm0, hm8⟩ := term_rd hO (by omega) hw hbuf hB hK (by omega) h20
  rw [← hm0] at h0c
  rw [← hm8] at h8p
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨tp.toNat, alignSize (8 * tc)⟩
  have hR := And.intro h2 (And.intro hLR.1.1 hLR.1.2)
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  have hsplit := drop_split (ebs := ebs) (j := j) (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [2280, 2304] with [hL, hnD] using [hFree]
  · -- no buffer: nothing freed
    rw [he0, h0c] at hc
    obtain rfl : tc = 0 := by have := congrArg BitVec.toNat hc; rw [BitVec.toNat_ofNat] at this; simp at this; omega
    rw [htb.zero, List.nil_append] at hsplit
    rw [hsplit] at hB
    exact kN _ _ _ _ ⟨{ hB with hsp := rfl }, ⟨⟨rfl, rfl⟩, hLR.2⟩, h19, h21, h20, h22, hj, hK⟩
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
    have h11 : (M.getMem (r .x20)).toNat = tp.toNat := by rw [he8, h8p]
    have hsh : (M.getMem (r .x20 + 0xfffffffffffffff8#64) <<< 3).toNat = 8 * tc := by
      rw [he0, h0c, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
      simp only [usizeBytes, GenF.Layouts.RawVecInner.ptr] at htw; omega
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact h11
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]
  · obtain ⟨l', hd, -, -, hA4, hF4⟩ := dealloc_site (offs_of_image hO.fx.hae) hat hbl
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact h11)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh])
      hret1_14 hret1_16 (a := 2684362760#64) (by rw [hO.fx.hae]; rfl) rfl
    simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf] at hF4
    have hS2 : V.env.Static (m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11)) := by
      have hlay := V.env.layout
      have hok := V.env.alloc_ok
      unfold AllocEnv.Ok at hok
      rw [hO.fx.hae] at hlay hok; simp only [AllocEnv.image] at hlay hok
      refine V.env.static_setMem hret1_15 ?_
      show 2684362760 < _ ∨ _ ≤ 2684362760; omega
    have hb : (⟨tp.toNat, alignSize (8 * tc)⟩ : Hole) ∈ bF ++ (ebs.drop j).flatten ++ buf ++ rest := by
      rw [hsplit]; simp
    have hB2 := base_free hO hB hb hd hA4 hF4 hS2 (by rw [MachineState.code_setMem, hret1_17])
      (r' := fun _ => V.sp) rfl
    rw [hsplit, show bF ++ ([(⟨tp.toNat, alignSize (8 * tc)⟩ : Hole)] ++ (ebs.drop (j + 1)).flatten) ++ buf ++
      rest = bF ++ ⟨tp.toNat, alignSize (8 * tc)⟩ :: ((ebs.drop (j + 1)).flatten ++ buf ++ rest) by simp] at hB2
    have hB3 := base_perm hB2 erase_mid
    exact kN _ _ _ _ ⟨{ base_perm hB3 (by simp only [List.append_assoc]; rfl) with hsp := rfl },
      ⟨⟨rfl, rfl⟩, hLR.2⟩,
      h19, h21, h20, h22, hj, hK.step hO hat (fun c hc => List.mem_of_mem_erase hc) hF4⟩

set_option rv_sym.heap true in
theorem next1 (hO : Ok V L need) {D c : Nat} {Ms : MachineState} {bF rest : List Hole} {ptr : Word}
    {buf : List Hole} {ebs : List (List Hole)} {n : Nat} (hlen : ebs.length = n) (_hw : ptr.toNat + 40 * n < 2 ^ 64)
    {j : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hN : LN V D c Ms bF rest ptr buf ebs n j r M g lv)
    (kJ : ∀ r M g lv, LJ V D c Ms bF rest ptr buf ebs n (j + 1) r M g lv → At V 2280 r M)
    (kX : ∀ r M g lv, LX V D c Ms bF rest ptr buf r M g lv → At V 2304 r M) : At V 2276 r M := by
  obtain ⟨hB, hLR, h19, h21, h20, h22, hj, hK⟩ := hN
  have hp := hO.fx.hp
  have h2 := hB.hsp
  have he : (r .x20 + 40#64).toNat = ptr.toNat + 40 * (j + 1) + 8 := by
    rw [BitVec.toNat_add, h20]; simp only [BitVec.toNat_ofNat]; omega
  have hR := And.intro h2 (And.intro hLR.1.1 hLR.1.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [2280, 2304]
  · have e := congrArg BitVec.toNat hc
    rw [he, h22] at e
    have hd : ebs.drop (j + 1) = [] := List.drop_eq_nil_of_le (by omega)
    rw [hd, List.flatten_nil, List.append_nil] at hB
    exact kX _ _ _ _ ⟨{ hB with hsp := rfl }, ⟨⟨rfl, rfl⟩, hLR.2⟩, h19, h21, hK⟩
  · have hne : j + 1 ≠ n := fun e => hc (BitVec.eq_of_toNat_eq (by rw [he, h22, e]))
    exact kJ _ _ _ _ ⟨{ hB with hsp := rfl }, ⟨⟨rfl, rfl⟩, hLR.2⟩, h19, h21, he, h22, by omega, hK⟩

/-- **A terms' loop** from its head with `m` terms left, by the term's and the back-edge's steps. -/
theorem loop_gen {D c : Nat} {Ms : MachineState} {bF rest : List Hole} {ptr : Word} {buf : List Hole}
    {ebs : List (List Hole)} {n hd bk ex : Nat}
    (hterm : ∀ j r M g lv, LJ V D c Ms bF rest ptr buf ebs n j r M g lv →
      (∀ r M g lv, LN V D c Ms bF rest ptr buf ebs n j r M g lv → At V bk r M) → At V hd r M)
    (hnext : ∀ j r M g lv, LN V D c Ms bF rest ptr buf ebs n j r M g lv →
      (∀ r M g lv, LJ V D c Ms bF rest ptr buf ebs n (j + 1) r M g lv → At V hd r M) →
      (∀ r M g lv, LX V D c Ms bF rest ptr buf r M g lv → At V ex r M) → At V bk r M)
    (kX : ∀ r M g lv, LX V D c Ms bF rest ptr buf r M g lv → At V ex r M) :
    ∀ m j r M g lv, j + m = n → LJ V D c Ms bF rest ptr buf ebs n j r M g lv → At V hd r M
  | 0, _, _, _, _, _, hm, hJ => absurd hJ.2.2.2.2.2.2.1 (by omega)
  | m + 1, j, r, M, g, lv, hm, hJ => hterm j r M g lv hJ fun r M g lv hN =>
    hnext j r M g lv hN (fun r M g lv hJ' => loop_gen hterm hnext kX m (j + 1) r M g lv (by omega) hJ') kX

theorem buf_blk {ptr : Word} {sz cap : Nat} {buf : List Hole} (h : BufH ptr (sz * cap) buf) (hs : 0 < sz)
    (hc : cap ≠ 0) : buf = [⟨ptr.toNat, alignSize (sz * cap)⟩] := by
  rcases h with ⟨h0, -⟩ | ⟨-, ⟨ba, bs⟩, rfl, hba, hbs⟩
  · exact absurd h0 (Nat.mul_ne_zero (by omega) hc)
  · simp only at hba hbs; subst hba hbs; rfl

/-- **The second value's terms' loop entered**, from the first value's blocks freed. -/
theorem ent1 (hO : Ok V L need) {D c : Nat} {Ms : MachineState} {bF b1 : List Hole} {ptr1 : Word}
    {cap1 n1 : Nat} {buf1 : List Hole} {ebs1 : List (List Hole)}
    (hn1 : n1 ≤ cap1) (hw1 : ptr1.toNat + 40 * cap1 < 2 ^ 64) (hbuf1 : BufH ptr1 (40 * cap1) buf1)
    (hb1 : b1 = buf1 ++ ebs1.flatten) {rest : List Hole} {R : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ b1 ++ rest) R M g lv) (hK : Kp V lv Ms M)
    (hpos : n1 ≠ 0)
    (hLR : LoopRegs V.sp R) (h19 : R .x19 = BitVec.ofNat 64 c) {p w : Word} (hp : p = ptr1)
    (hw : w = BitVec.ofNat 64 n1) (hx21 : R .x21 = p) (hx20 : R .x20 = p + 8#64)
    (hx22 : R .x22 = R .x20 + (w <<< 5 + w <<< 3)) : LJ V D c Ms bF rest ptr1 buf1 ebs1 n1 0 R M g lv := by
  have hbb := buf_blk hbuf1 (by decide) (by omega)
  subst hb1 hbb hp hw
  have hbl : (⟨p.toNat, alignSize (40 * cap1)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
  obtain ⟨-, b2, -, -⟩ := blk_bd hO hB.heap.1 hbl
  simp only at b2
  have hal := le_alignSize' (40 * cap1)
  have t20 : (R .x20).toNat = p.toNat + 8 := by
    rw [hx20, BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  refine ⟨base_perm hB (by simpa only [List.drop_zero, List.append_assoc] using
    ((List.perm_append_comm (l₁ := [_]) (l₂ := ebs1.flatten)).append_right rest).append_left bF), hLR, h19, hx21,
    by omega, ?_, by omega, hK⟩
  rw [hx22, BitVec.toNat_add, t20, Drop.VecVecForm.sh53 (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
  omega

/-- **The second value without terms**: its loop skipped. -/
theorem ent1x {D c : Nat} {Ms : MachineState} {bF b1 : List Hole} {ptr1 : Word} {buf1 : List Hole}
    {ebs1 : List (List Hole)} (hlen1 : ebs1.length = 0) (hb1 : b1 = buf1 ++ ebs1.flatten) {rest : List Hole}
    {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ b1 ++ rest) R M g lv) (hK : Kp V lv Ms M)
    (hLR : LoopRegs V.sp R) (h19 : R .x19 = BitVec.ofNat 64 c) (hx21 : R .x21 = ptr1) :
    LX V D c Ms bF rest ptr1 buf1 R M g lv := by
  rw [List.length_eq_zero_iff] at hlen1
  subst hlen1 hb1
  exact ⟨by simpa using hB, hLR, h19, hx21, hK⟩

/-- **The first value dropped** (label 1129). -/
def LY (V : Ent) (D c : Nat) (Ms : MachineState) (bF b1 : List Hole) (r : Reg → Word) (M : MachineState) (g : LHeap)
    (lv : List Hole) : Prop :=
  Base V.env V.sp V.R0 V.m0 V.live V.τ D (bF ++ b1) r M g lv ∧ LoopRegs V.sp r ∧ r .x19 = BitVec.ofNat 64 c ∧
    Kp V lv Ms M

set_option maxHeartbeats 1000000 in
-- one executor run of 13 instructions with a call to `deallocate`
set_option rv_sym.heap true in
/-- **Labels 1116 to 1128**: the first value's terms' buffer freed. -/
theorem partB (hO : Ok V L need) {D c : Nat} {Ms : MachineState} {bF b1 : List Hole} {ptr0 : Word} {cap0 : Nat}
    {buf0 : List Hole} (hc0 : Ms.getMem (sl V.sp 0x508) = BitVec.ofNat 64 cap0) (hcap0 : cap0 < 2 ^ 64)
    (hw0 : ptr0.toNat + 40 * cap0 < 2 ^ 64) (hbuf0 : BufH ptr0 (40 * cap0) buf0)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hX : LX V D c Ms bF b1 ptr0 buf0 r M g lv)
    (kY : ∀ r M g lv, LY V D c Ms bF b1 r M g lv → At V 2258 r M) : At V 2232 r M := by
  obtain ⟨hB, hLR, h19, h21, hK⟩ := hX
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨ptr0.toNat, alignSize (40 * cap0)⟩
  have hm0 : M.getMem (V.sp + 1288#64) = BitVec.ofNat 64 cap0 := (hK.1 _ (by decide)).trans hc0
  have hR := And.intro h2 (And.intro hLR.1.1 hLR.1.2)
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [2258] with [hL, hnD] using [hFree]
  · obtain rfl : cap0 = 0 := (ofNat_eq hcap0 (by decide)).1 (hm0.symm.trans hc)
    rw [show buf0 = [] from BufH.zero (by simpa using hbuf0), List.append_nil] at hB
    exact kY _ _ _ _ ⟨{ hB with hsp := rfl }, ⟨⟨rfl, rfl⟩, hLR.2⟩, h19, hK⟩
  · exact hB.static
  all_goals
    have hc0' : cap0 ≠ 0 := fun e => hc (by rw [hm0, e])
    have hbb := buf_blk hbuf0 (by decide) hc0'
    subst hbb
    have hbl : (⟨ptr0.toNat, alignSize (40 * cap0)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
    obtain ⟨-, b2, -, -⟩ := blk_bd hO hat hbl
    simp only at b2
    have hal := le_alignSize' (40 * cap0)
    have hsh : (M.getMem (V.sp + 1288#64) <<< 5 + M.getMem (V.sp + 1288#64) <<< 3).toNat = 40 * cap0 := by
      rw [hm0, Drop.VecVecForm.sh53 (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h21]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]
  · obtain ⟨g', hB2, hK2⟩ := free_post hO hB (b := ⟨ptr0.toNat, alignSize (40 * cap0)⟩) (by simp) hK
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h21])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]) hret1_14 hret1_16 hret1_15
      hret1_17
    rw [show bF ++ [(⟨ptr0.toNat, alignSize (40 * cap0)⟩ : Hole)] ++ b1 =
      bF ++ ⟨ptr0.toNat, alignSize (40 * cap0)⟩ :: b1 by simp] at hB2
    exact kY _ _ _ _ ⟨{ base_perm hB2 erase_mid with hsp := rfl }, ⟨⟨rfl, rfl⟩, hLR.2⟩, h19, hK2⟩

set_option rv_sym.heap true in
/-- **Labels 1129 to 1137**: the second value's terms' loop entered, or skipped. -/
theorem partB2 (hO : Ok V L need) {D c : Nat} {Ms : MachineState} {bF b1 : List Hole}
    {ptr1 : Word} {cap1 n1 : Nat} {buf1 : List Hole} {ebs1 : List (List Hole)}
    (h1p : Ms.getMem (sl V.sp 0x528) = ptr1) (h1l : Ms.getMem (sl V.sp 0x530) = BitVec.ofNat 64 n1)
    (hn1 : n1 ≤ cap1) (hw1 : ptr1.toNat + 40 * cap1 < 2 ^ 64) (hbuf1 : BufH ptr1 (40 * cap1) buf1)
    (hlen1 : ebs1.length = n1) (hb1 : b1 = buf1 ++ ebs1.flatten)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hY : LY V D c Ms bF b1 r M g lv)
    (kJ : ∀ r M g lv, LJ V D c Ms bF [] ptr1 buf1 ebs1 n1 0 r M g lv → At V 2280 r M)
    (kX : ∀ r M g lv, LX V D c Ms bF [] ptr1 buf1 r M g lv → At V 2304 r M) : At V 2258 r M := by
  obtain ⟨hB, hLR, h19, hK⟩ := hY
  have hp := hO.fx.hp
  have h2 := hB.hsp
  have e1 : M.getMem (V.sp + 1320#64) = ptr1 := (hK.1 0x528 (by decide)).trans h1p
  have e2 : M.getMem (V.sp + 1328#64) = BitVec.ofNat 64 n1 := (hK.1 0x530 (by decide)).trans h1l
  have hfr := hO.fr
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  have hR := And.intro h2 (And.intro hLR.1.1 hLR.1.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [2280, 2304]
  · obtain rfl : n1 = 0 := (ofNat_eq (by omega) (by decide)).1 (e2.symm.trans hc)
    apply kX
    exact (ent1x hlen1 hb1 (base_perm { hB with hsp := rfl } (by simp)) hK ⟨⟨rfl, rfl⟩, hLR.2⟩ h19 e1)
  · apply kJ
    exact (ent1 hO hn1 hw1 hbuf1 hb1 (base_perm { hB with hsp := rfl } (by simp)) hK
      (fun e => hc (by rw [e2, e])) ⟨⟨rfl, rfl⟩, hLR.2⟩ h19 e1 e2 rfl rfl rfl)

/-- **The cell's end from the blocks left and the words kept**. -/
theorem hd_of (_hO : Ok V L need) {D s c : Nat} {Ms : MachineState} {bF : List Hole} (hs : s < 2)
    (hc : c < keccakCellsRust) (hF : FlushesAtH Ms (sl V.sp 0x4c0) (kfCell s (c + 1)) bF)
    (hSS : SideSlots V.sp Ms s) (hLT : LaneTabs V.sp Ms) (hST : ∀ t, s < t → t < 2 → SideTup V.sp Ms t)
    {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hB : Base V.env V.sp V.R0 V.m0 V.live V.τ D bF R M g lv) (hK : Kp V lv Ms M) (hLR : LoopRegs V.sp R)
    (h19 : R .x19 = BitVec.ofNat 64 c) : V.on HD D s c R M g lv :=
  ⟨hs, hc, bF, hB, hLR, h19, hK.flushes (by decide) hF fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb), hK.sideSlots hSS, hK.laneTabs hLT,
    fun t h1 h2 => hK.sideTup h2 (hST t h1 h2)⟩

set_option maxHeartbeats 1000000 in
-- one executor run of 14 instructions with a call to `deallocate`
set_option rv_sym.heap true in
/-- **Labels 1152 to 1165**: the second value's terms' buffer freed, to the cell's end. -/
theorem partC (hO : Ok V L need) {D s c : Nat} {Ms : MachineState} {bF : List Hole} (hs : s < 2)
    (hcc : c < keccakCellsRust) (hF : FlushesAtH Ms (sl V.sp 0x4c0) (kfCell s (c + 1)) bF)
    (hSS : SideSlots V.sp Ms s) (hLT : LaneTabs V.sp Ms) (hST : ∀ t, s < t → t < 2 → SideTup V.sp Ms t)
    {ptr1 : Word} {cap1 : Nat} {buf1 : List Hole} (hc1 : Ms.getMem (sl V.sp 0x520) = BitVec.ofNat 64 cap1)
    (hcap1 : cap1 < 2 ^ 64) (hbuf1 : BufH ptr1 (40 * cap1) buf1)
    {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hX : LX V D c Ms bF [] ptr1 buf1 r M g lv) (k : From V (V.on HD D s c) 732) : At V 2304 r M := by
  obtain ⟨hB, hLR, h19, h21, hK⟩ := hX
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hat := hB.heap.1
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hO.fx.hae hD g lv ⟨ptr1.toNat, alignSize (40 * cap1)⟩
  have hm0 : M.getMem (V.sp + 1312#64) = BitVec.ofNat 64 cap1 := (hK.1 _ (by decide)).trans hc1
  have hR := And.intro h2 (And.intro hLR.1.1 hLR.1.2)
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  unfold At
  rv_introT hR
  rv_symTH hp stop [732] with [hL, hnD] using [hFree]
  · obtain rfl : cap1 = 0 := (ofNat_eq hcap1 (by decide)).1 (hm0.symm.trans hc)
    rw [show buf1 = [] from BufH.zero (by simpa using hbuf1), List.append_nil, List.append_nil] at hB
    exact k _ _ _ _ (hd_of hO hs hcc hF hSS hLT hST { hB with hsp := rfl } hK ⟨⟨rfl, rfl⟩, hLR.2⟩ h19)
  · exact hB.static
  all_goals
    have hc0' : cap1 ≠ 0 := fun e => hc (by rw [hm0, e])
    have hbb := buf_blk hbuf1 (by decide) hc0'
    subst hbb
    have hbl : (⟨ptr1.toNat, alignSize (40 * cap1)⟩ : Hole) ∈ lv := hB.heap.2.1.symm.subset (by simp)
    obtain ⟨-, b2, -, -⟩ := blk_bd hO hat hbl
    simp only at b2
    have hal := le_alignSize' (40 * cap1)
    have hsh : (M.getMem (V.sp + 1312#64) <<< 5 + M.getMem (V.sp + 1312#64) <<< 3).toNat = 40 * cap1 := by
      rw [hm0, Drop.VecVecForm.sh53 (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]; omega
  · refine Shared.freePre_intro hat hbl ?_ ?_ ?_ ?_
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h21]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]
  · obtain ⟨g', hB2, hK2⟩ := free_post hO hB (b := ⟨ptr1.toNat, alignSize (40 * cap1)⟩) (by simp) hK
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hO.fx.hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [h21])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hsh]) hret1_14 hret1_16 hret1_15
      hret1_17
    rw [show bF ++ [(⟨ptr1.toNat, alignSize (40 * cap1)⟩ : Hole)] ++ [] =
      bF ++ ⟨ptr1.toNat, alignSize (40 * cap1)⟩ :: [] by simp] at hB2
    have hB3 := base_perm hB2 erase_mid
    rw [List.append_nil] at hB3
    generalize m1.setMem 2684362760#64 (m1.getMem 2684362760#64 - r1 .x11) = M2 at hB3 hK2 ⊢
    exact k _ _ _ _ (hd_of hO hs hcc hF hSS hLT hST { hB3 with hsp := rfl } hK2 ⟨⟨rfl, rfl⟩, hLR.2⟩ h19)

set_option maxHeartbeats 1000000 in
-- one executor run of 9 instructions, then the two loops and the frees as lemmas
set_option rv_sym.heap true in
theorem gT9b : GT9b := by
  intro V L need hO D s c k r M g lv hC
  obtain ⟨bv, ⟨hs, hcc, bF, hB, hAlc, h18, h19, hF, hSS, hLT, hST⟩, hLR, b0, b1, hf0, hf1, rfl⟩ := hC
  obtain ⟨cap0, ptr0, buf0, ebs0, h0c, h0p, h0l, hn0, hcap0, hw0, hbuf0, hlen0, hT0, rfl⟩ := hf0
  obtain ⟨cap1, ptr1, buf1, ebs1, h1c, h1p, h1l, hn1, hcap1, hw1, hbuf1, hlen1, hT1, rfl⟩ := hf1
  simp only [GenF.Layouts.Form.terms, GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, GenF.Layouts.Vec.len, addN,
    Nat.add_zero, Nat.reduceAdd] at h0c h0p h0l h1c h1p h1l
  simp only [GenF.Layouts.VecUsizeE.byteSize] at hw0 hbuf0 hT0 hw1 hbuf1 hT1
  generalize ((kLimbs s c).getD 0 {}).terms = ts0 at h0l hn0 hlen0 hT0
  generalize ((kLimbs s c).getD 1 {}).terms = ts1 at h1l hn1 hlen1 hT1
  have kC : ∀ r' M' g' lv', LX V D c M bF [] ptr1 buf1 r' M' g' lv' → At V 2304 r' M' :=
    fun r' M' g' lv' hX => partC hO hs hcc hF hSS hLT hST h1c hcap1 hbuf1 hX k
  have kL1 : ∀ r' M' g' lv', LJ V D c M bF [] ptr1 buf1 ebs1 ts1.length 0 r' M' g' lv' → At V 2280 r' M' :=
    fun r' M' g' lv' hJ => loop_gen (bk := 2276)
      (fun j r M g lv hJ kN => term1 hO hn1 hw1 hbuf1 hlen1 hT1 hJ kN)
      (fun j r M g lv hN kJ kX => next1 (n := ts1.length) hO hlen1 (by omega) hN kJ kX) kC ts1.length 0 r' M' g' lv'
      (by omega) hJ
  have kB : ∀ r' M' g' lv', LX V D c M bF (buf1 ++ ebs1.flatten) ptr0 buf0 r' M' g' lv' → At V 2232 r' M' :=
    fun r' M' g' lv' hX => partB hO h0c hcap0 hw0 hbuf0 hX fun r' M' g' lv' hY =>
      partB2 hO h1p h1l hn1 hw1 hbuf1 hlen1 rfl hY kL1 kC
  have kL0 : ∀ r' M' g' lv', LJ V D c M bF (buf1 ++ ebs1.flatten) ptr0 buf0 ebs0 ts0.length 0 r' M' g' lv' →
      At V 2208 r' M' :=
    fun r' M' g' lv' hJ => loop_gen (bk := 2204)
      (fun j r M g lv hJ kN => term0 hO hn0 hw0 hbuf0 hlen0 hT0 hJ kN)
      (fun j r M g lv hN kJ kX => next0 (n := ts0.length) hO hlen0 (by omega) hN kJ kX) kB ts0.length 0 r' M' g' lv'
      (by omega) hJ
  have hp := hO.fx.hp
  have hfr := hO.fr
  have h2 := hB.hsp
  have e1 : M.getMem (V.sp + 1296#64) = ptr0 := h0p
  have e2 : M.getMem (V.sp + 1304#64) = BitVec.ofNat 64 ts0.length := h0l
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  have hR := And.intro h2 (And.intro hAlc.1 hAlc.2)
  unfold At
  rv_introT hR
  rv_symTH hp stop [2208, 2232]
  · have hz : ts0.length = 0 := (ofNat_eq (by omega) (by decide)).1 (e2.symm.trans hc)
    apply kB
    exact ent1x (rest := buf1 ++ ebs1.flatten) (hlen0.trans hz) rfl
      (base_perm { hB with hsp := rfl } (by simp)) (Kp.refl _ _) ⟨⟨rfl, rfl⟩, hLR.2⟩ h19 e1
  · apply kL0
    exact ent1 (rest := buf1 ++ ebs1.flatten) hO hn0 hw0 hbuf0 rfl
      (base_perm { hB with hsp := rfl } (by simp)) (Kp.refl _ _)
      (fun e => hc (by rw [e2, e])) ⟨⟨rfl, rfl⟩, hLR.2⟩ h19 e1 e2 rfl rfl rfl

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.gT9b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.gT9b
